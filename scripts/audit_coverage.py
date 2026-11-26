#!/usr/bin/env python3
"""Reconcile retained logs with exact certificate identities. Never starts a solver.

This is an audit of historical accounting, not a fresh mathematical certificate check.
"""
from pathlib import Path
from collections import Counter
import argparse,gc,hashlib,json,re,sys
from common import ROOT,require,open_input,manifest,verify_inputs,verify_repository,check_order,parts_count,certificate_blocks

COUNTS=[0,0,1,0,1,1,2,1,5,4,9,10,25,31,78,119,310,650,1905,5423,19620,76192,347189,1748733]

def universe(root,n):
    keys=[];lookup={};fh=hashlib.sha256()
    with open_input(root/f'orders/{n}/final{n}.txt') as f:
        for row in f:
            fh.update(row);ws=row.split();require(int(ws[0])==len(ws)-1,'Invalid final row')
            key=b' '.join(ws[1:]);require(key not in lookup,f'Duplicate final structure at order {n}')
            lookup[key]=len(keys);keys.append(key)
    require(len(keys)==COUNTS[n-1],f'Wrong final count at order {n}')
    counts=Counter();previous=-1;generated=0;gh=hashlib.sha256();masks={};header=[]
    with open_input(root/f'orders/{n}/e{n}.levels') as f:
        for row in f:
            ws=row.split();require(ws and ws[0]==b'L','Invalid level row');k=int(ws[1]);ts=ws[2:]
            require(k>=previous and len(ts)==k,'Unsorted/invalid levels');previous=k;counts[k]+=1
            if k==0:header.append(ts)
            mask=0
            for t in ts:
                if t not in masks:
                    vs=tuple(map(int,t.split(b',')))
                    require(len(vs)==3 and 0<=vs[0]<vs[1]<vs[2]<n,'Invalid triple')
                    masks[t]=sum(1<<v for v in vs)
                mask|=masks[t]
            if mask==(1<<n)-1:
                key=b' '.join(ts)
                require(generated<len(keys) and keys[generated]==key,f'Level/final identity mismatch at order {n}, index {generated}')
                gh.update(str(k).encode()+b' '+key+b'\n');generated+=1
    require(header==[[]] and set(counts)==set(range(max(counts)+1)),'Invalid enumeration header/level sequence')
    require(generated==len(keys) and gh.digest()==fh.digest(),'Final list differs from level projection')
    return keys,lookup,counts

def enumeration_logs(n,counts,N):
    if n<24:
        text=(ROOT/f'logs/order{n}/enum.out').read_text()
        require(text.strip()==f'enumCheck=true levels={len(counts)} final={N}',f'Enumeration log mismatch: {n}')
        return [dict(file=f'logs/order{n}/enum.out',accepted=True)]
    result=[]
    for p in range(2):
        want=sum(parts_count(c,p,2) for c in counts.values())
        text=(ROOT/f'logs/order24/enumS{p}.out').read_text()
        expected=f'enumS part {p}/2: enumCheck=true levels={len(counts)} checked={want} failed=0 final={N if p==0 else 0} sorted=true\nexit 0\n'
        require(text==expected,'Enumeration partition mismatch')
        result.append(dict(part=p,checked=want,accepted=True))
    return result

def scan_certificate(path,lookup,parts,allowed_parts,captures=None):
    """Mirror orderS S/E selection, including historical malformed/unresolved records.
    Mathematical acceptance is supplied ONLY by the matching logs, not by an E token.
    """
    seen=bytearray(len(lookup));by_part=[0]*parts;key=b'';active=None;capture=None;h=None
    captured={};unresolved=[];unknown=0;glued=0;duplicates=0;used=set();cube_count=0
    with open_input(path) as f:
        for line in f:
            ws=line.rstrip().split(b' ');ws=[w for w in ws if w]
            if not ws:continue
            if ws[0]==b'S':
                key=b' '.join(ws[2:]);active=lookup.get(key)
                if active is None:unknown+=1
                capture=key if captures and key in captures else None
                h=hashlib.sha256() if capture is not None else None
            if b'S ' in line.rstrip()[1:]:glued+=1
            if h is not None:h.update(line)
            if ws[0]==b'O' and len(ws)>=2:used.add(int(ws[1]))
            if ws[0]==b'K':cube_count+=1
            if ws==[b'U']:unresolved.append(active)
            if ws==[b'E']:
                if active is not None and active%parts in allowed_parts:
                    if seen[active]:duplicates+=1
                    else:seen[active]=1;by_part[active%parts]+=1
                if capture is not None:captured[capture]=h.hexdigest()
                capture=None;h=None
    require(all(0<=i<1105 for i in used),'Primary certificate references outside base library')
    return seen,by_part,captured,dict(unresolved_indices=unresolved,unknown_headers=unknown,glued_lines=glued,duplicate_E=duplicates,cube_rows=cube_count)

def order_audit(root,n):
    keys,lookup,counts=universe(root,n);N=len(keys);en=enumeration_logs(n,counts,N)
    result=dict(order=n,final_structures=N,enumeration_rows=sum(counts.values()),level_counts=dict(counts),enumeration_logs=en)
    if n<=22:
        suffix='s' if n in [20,22] else ''
        cert=f'c{n}{suffix}.cert';seen,parts,_,meta=scan_certificate(root/f'orders/{n}/{cert}',lookup,1,{0})
        require(all(seen),f'Uncovered certificate identities at order {n}')
        log=ROOT/f'logs/order{n}/ordL.p0.out'
        check_order(log.read_text(),n,0,1,N,N)
        aggregate=(ROOT/('logs/orderS_22.log' if n==22 else 'logs/orderS_1_21.log')).read_text()
        require(f'order {n} ({cert}): orderS {n} part 0/1: structures={N} checked={N} failed=0 missing=0 ok=true' in aggregate,'Aggregate log mismatch')
        result.update(certificates=[cert],recorded_accepted=N,remaining=0,primary_metadata=meta)
    elif n==23:
        a,pa,_,ma=scan_certificate(root/'orders/23/c23k.cert',lookup,3,{0})
        b,pb,_,mb=scan_certificate(root/'orders/23/c23s.cert',lookup,3,{1,2})
        for p in range(3):
            checked=pa[p]+pb[p];want=parts_count(N,p,3)
            require(checked==want,'Order 23 certificate partition incomplete')
            log=ROOT/f'logs/order23/{"ordK" if p==0 else "ordL"}.p{p}.out'
            check_order(log.read_text(),n,p,3,want,checked)
        require(all(x+y==1 for x,y in zip(a,b)),'Order 23 coverage not an exact partition')
        result.update(certificates=['c23k.cert (part 0/3)','c23s.cert (parts 1/3, 2/3)'],recorded_accepted=N,remaining=0,primary_metadata=[ma,mb])
    else:
        hard={};inventory=[]
        for path in sorted((ROOT/'data/order24/hard').glob('*.cert')):
            for block in certificate_blocks(path):
                require(block['key'] in lookup,'Supplementary identity outside final universe')
                require(block['key'] not in hard,'Duplicate supplementary identity')
                hard[block['key']]=block
                inventory.append(dict(file=path.name,index=lookup[block['key']],cubes=block['cubes'],sha256=block['sha256']))
        seen,counts_by_part,captured,meta=scan_certificate(root/'orders/24/c24all.cert',lookup,35,set(range(35)),hard)
        missing=[i for i,b in enumerate(seen) if not b]
        require(missing==[0,1,818341,1724404],f'Unexpected primary gaps: {missing}')
        primary=[]
        for p in range(35):
            row=check_order((ROOT/f'logs/order24/ordS{p}.out').read_text(),24,p,35,parts_count(N,p,35),counts_by_part[p]);primary.append(row)
        for item in inventory:
            if item['index'] not in missing:require(captured.get(keys[item['index']])==item['sha256'],'Supplementary/embedded certificate bytes differ')
        supplements=[]
        for name,logs in [('q1.cert',['ordS1_q1.out']),('l34.cert',['ordS6_fix.out','ordS24_fix.out'])]:
            blocks=certificate_blocks(ROOT/'data/order24/hard'/name)
            for logname in logs:
                text=(ROOT/'logs/order24'/logname).read_text();p=int(re.search(r'part (\d+)/35',text).group(1))
                ids=[lookup[b['key']] for b in blocks if lookup[b['key']]%35==p]
                require(len(ids)==1,'Supplement does not select exactly one identity')
                idx=ids[0];check_order(text,24,p,35,parts_count(N,p,35),1)
                require(idx in missing and not seen[idx],'Duplicate or unnecessary supplement');seen[idx]=1
                supplements.append(dict(index=idx,certificate=name,logs=[logname]))
        s8=certificate_blocks(ROOT/'data/order24/hard/s8.cert');require(len(s8)==1,'s8 block count')
        idx=lookup[s8[0]['key']];K=s8[0]['cubes'];require(idx==0 and K==38380 and not seen[idx],'s8 identity/count mismatch')
        cubes=[]
        for k in range(12):
            name=f'ordS0_s8_k{k}.out';text=(ROOT/'logs/order24'/name).read_text()
            require(re.findall(r'^cube part (\d+)/(\d+):',text,re.M)==[(str(k),'12')],'Cube partition mismatch')
            check_order(text,24,0,35,parts_count(N,0,35),1)
            cubes.append(dict(part=k,cubes=parts_count(K,k,12),coverage_proof=k==0))
        require(sum(p['cubes'] for p in cubes)==K,'Incomplete cube coverage');seen[idx]=1
        supplements.append(dict(index=0,certificate='s8.cert',logs=[f'ordS0_s8_k{k}.out' for k in range(12)]))
        require(all(seen),'Remaining order 24 gaps')
        require(len(inventory)==67 and sum(b['cubes'] for b in inventory)==45870,'Unexpected hard certificate inventory')
        result.update(certificates=['c24all.cert'],primary_accepted=sum(counts_by_part),primary_gaps=[dict(index=i,bases=keys[i].decode()) for i in missing],primary_parts=primary,supplements=supplements,s8_cube_parts=cubes,hard_certificates=inventory,primary_metadata=meta,recorded_accepted=sum(seen),remaining=0)
    return result

def library_audit(root):
    base=(ROOT/'data/obstructions/libstar.txt').read_bytes().splitlines();ext=(ROOT/'data/obstructions/libstarstar.txt').read_bytes().splitlines()
    require(len(base)==1105 and len(ext)==1107 and ext[:1105]==base,'Library extension mismatch')
    rows=re.findall(r'^(\d+) library=(\d+) certified=(\d+) failed=(\d+)\s+maxrss=\d+MB$',(ROOT/'logs/libstar_obsS.log').read_text(),re.M)
    require(len(rows)==1105 and {int(r[0]) for r in rows}==set(range(1105)),'Missing/duplicate library logs')
    require(all(r[1:]==('1','1','0') for r in rows),'Failed base library entry')
    ids=[];active=None
    with open_input(root/'obstructions/libstar.cert') as f:
        for row in f:
            if row.startswith(b'H '):
                require(active is None,'Unclosed obstruction certificate');active=int(row.split()[1])
            elif row.strip()==b'Z':
                require(active is not None,'Extra obstruction terminator');ids.append(active);active=None
    require(active is None and len(ids)==1105 and set(ids)==set(range(1105)),'Obstruction certificate IDs incomplete/duplicate')
    for idx in [1105,1106]:
        text=(ROOT/f'logs/order24/obs{idx}.log').read_text()
        require(f'entry #{idx} of libstarstar.txt: '+ext[idx].decode() in text,'Extension graph/log mismatch')
        require(text.count('library=1 certified=1 failed=0')==1,'Extension entry not accepted')
        cert=(ROOT/f'data/obstructions/certs/{idx}.cert').read_text().splitlines()
        require(cert[0].startswith('H 0 ') and sum(x.startswith('H ') for x in cert)==1 and cert[-1]=='Z','Extension certificate is not one complete singleton block')
    return dict(base_entries=1105,extension_entries=2,recorded_accepted=1107)

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--artifacts',type=Path,default=ROOT/'artifacts');ap.add_argument('--out',type=Path,default=ROOT/'verification/coverage.json');args=ap.parse_args()
    verify_repository();print('Checking all decoded input hashes...',flush=True);verify_inputs(args.artifacts)
    result=dict(format=1,scope='Historical log and exact-identity accounting; no SAT solving, LRAT replay or enumeration proof recheck',library=library_audit(args.artifacts),orders=[])
    for n in range(1,25):
        row=order_audit(args.artifacts,n);result['orders'].append(row)
        print(f'Order {n}: {row["recorded_accepted"]:,} exact identities accounted for',flush=True);gc.collect()
    result['total_recorded_accepted']=sum(r['recorded_accepted'] for r in result['orders']);result['accounting_consistent']=True
    result['limitations']=['Retained logs are reports of historical checker execution, not proof terms.','Historical logs do not bind every input and executable by a per-run hash; current hashes bind this release.','The original individual LRAT traces were deleted and were not replayed by this audit.']
    args.out.parent.mkdir(parents=True,exist_ok=True);args.out.write_text(json.dumps(result,indent=2)+'\n')
    print(f'PASS: {result["total_recorded_accepted"]:,} structures; report: {args.out}')
if __name__=='__main__':
    try:main()
    except (ValueError,OSError,KeyError) as e:print(f'FAIL: {e}',file=sys.stderr);sys.exit(1)
