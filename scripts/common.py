"""Shared file and accounting utilities; no mathematical proof decisions here."""
from contextlib import contextmanager
from pathlib import Path
import hashlib,json,re,subprocess
ROOT=Path(__file__).resolve().parents[1]

def require(ok,message):
    if not ok: raise ValueError(message)

def manifest(): return json.loads((ROOT/'manifests/artifacts.json').read_text())

@contextmanager
def open_input(path):
    path=Path(path)
    if path.exists():
        with path.open('rb') as f: yield f
    else:
        compressed=Path(str(path)+'.zst')
        require(compressed.exists(),f'Missing input: {path}')
        p=subprocess.Popen(['zstd','-q','-d','-c','--',str(compressed.resolve())],stdout=subprocess.PIPE)
        try: yield p.stdout
        finally:
            p.stdout.close()
            rc=p.wait()
        require(rc==0,f'Decompression failed: {compressed}')

def digest_stream(f):
    h=hashlib.sha256();size=0
    for block in iter(lambda:f.read(4*1024*1024),b''):h.update(block);size+=len(block)
    return h.hexdigest(),size

def digest(path):
    with open_input(path) as f:return digest_stream(f)

def verify_inputs(root,paths=None):
    for item in manifest()['files']:
        if paths is not None and item['path'] not in paths:continue
        got,size=digest(Path(root)/item['path'])
        require(got==item['sha256'] and size==item['bytes'],f'Input checksum mismatch: {item["path"]}')

def verify_repository():
    for line in (ROOT/'manifests/SHA256SUMS.repository').read_text().splitlines():
        expected,rel=line.split('  ',1)
        require(digest(ROOT/rel)[0]==expected,f'Repository checksum mismatch: {rel}')

ORDER_RE=r'orderS (\d+) part (\d+)/(\d+): structures=(\d+) checked=(\d+) failed=(\d+) missing=(\d+) ok=(true|false)'
def order_summary(text):
    matches=re.findall('^'+ORDER_RE+'$',text,re.M)
    require(len(matches)==1,'Expected exactly one orderS summary')
    r=matches[0]
    return dict(zip(['n','part','parts','total','checked','failed','missing','ok'],[int(x) for x in r[:7]]+[r[7]=='true']))

def check_order(text,n,part,parts,total,checked,exit_code=None):
    r=order_summary(text);missing=total-checked
    require(r==dict(n=n,part=part,parts=parts,total=total,checked=checked,failed=0,missing=missing,ok=missing==0),f'Unexpected orderS result: {r}')
    exits=re.findall(r'^exit (\d+)$',text,re.M)
    require(len(exits)<=1,'Multiple exit records')
    if exits:require(int(exits[0])==(0 if missing==0 else 1),'Unexpected saved exit code')
    if exit_code is not None:require(exit_code==(0 if missing==0 else 1),'Unexpected actual exit code')
    return r

def parts_count(total,p,parts):return (total+parts-1-p)//parts

def certificate_blocks(path):
    """Strict small supplementary-certificate reader (not the permissive primary parser)."""
    result=[];block=None
    with open_input(path) as f:
        for line in f:
            ws=line.split()
            if not ws:continue
            if ws[0]==b'S':
                require(block is None,'Nested supplementary block')
                require(int(ws[1])==len(ws)-2,'Incorrect supplementary base count')
                block=dict(key=b' '.join(ws[2:]),cubes=0,hash=hashlib.sha256())
            require(block is not None,'Record outside supplementary block')
            block['hash'].update(line)
            if ws[0]==b'K':
                literals=list(map(int,ws[1:]));require(all(literals),'Zero cube literal')
                require(not any(-v in literals for v in literals),'Contradictory cube')
                block['cubes']+=1
            if ws==[b'E']:
                block['sha256']=block.pop('hash').hexdigest();result.append(block);block=None
            require(ws!=[b'U'],'Unresolved supplementary block')
    require(block is None,'Unterminated supplementary block')
    return result
