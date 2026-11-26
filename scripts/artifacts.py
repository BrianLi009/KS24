#!/usr/bin/env python3
"""Download, hash and optionally unpack the versioned certificate inputs."""
from pathlib import Path
import argparse,hashlib,os,shutil,subprocess,sys,tarfile,urllib.request
from contextlib import nullcontext
from common import ROOT,require,manifest,digest,verify_inputs,verify_repository

def unpack(asset,cache,dest,records,write=True):
    process=subprocess.Popen(['zstd','-q','-d','-c','--',str(cache/asset['name'])],stdout=subprocess.PIPE)
    found=set()
    def save(name,source):
        require(name in asset['members'] and name not in found,f'Unexpected/duplicate archive member: {name}')
        record=records[name];rel=Path(name)
        require(not rel.is_absolute() and '..' not in rel.parts,'Unsafe archive path')
        target=dest/rel
        if write:target.parent.mkdir(parents=True,exist_ok=True)
        require(target.resolve().is_relative_to(dest.resolve()),'Extraction path escapes destination')
        temp=target.with_name(target.name+'.partial');h=hashlib.sha256();size=0
        require(not temp.is_symlink(),'Refusing symlink temporary file')
        with (temp.open('wb') if write else nullcontext(None)) as f:
            for block in iter(lambda:source.read(4*1024*1024),b''):
                h.update(block);size+=len(block)
                if f is not None:f.write(block)
        require(size==record['bytes'] and h.hexdigest()==record['sha256'],f'Decoded checksum mismatch: {name}')
        if write:temp.replace(target)
        found.add(name)
    try:
        if asset['kind']=='tar.zst':
            with tarfile.open(fileobj=process.stdout,mode='r|') as archive:
                for item in archive:
                    require(item.isfile(),f'Non-regular archive member: {item.name}')
                    require(item.name in records and item.size==records[item.name]['bytes'],'Unexpected archive size')
                    save(item.name,archive.extractfile(item))
            # tarfile may stop at the end marker before the zstd stream is drained.
            for _ in iter(lambda:process.stdout.read(4*1024*1024),b''):pass
        else:save(asset['members'][0],process.stdout)
    finally:
        process.stdout.close();rc=process.wait()
    require(rc==0,'Archive decompression failed')
    require(found==set(asset['members']),'Archive member set incomplete')

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--cache',type=Path,default=ROOT/'artifacts/downloads')
    ap.add_argument('--dest',type=Path,default=ROOT/'artifacts')
    ap.add_argument('--extract',action='store_true',help='Unpack after verifying downloads (about 11 GB decoded)')
    ap.add_argument('--check-only',action='store_true',help='Verify already downloaded assets; no network')
    ap.add_argument('--check-contents',action='store_true',help='Stream-verify decoded hashes without writing extracted inputs')
    ap.add_argument('--verify-inputs',action='store_true',help='Verify decoded files only; no network')
    args=ap.parse_args();verify_repository();m=manifest()
    if args.verify_inputs:verify_inputs(args.dest);print('All decoded inputs match.');return
    args.cache.mkdir(parents=True,exist_ok=True);args.dest.mkdir(parents=True,exist_ok=True)
    if args.extract:
        needed=sum(i['bytes'] for i in m['files'])+sum(a['bytes'] for a in m['assets'] if not (args.cache/a['name']).exists())
        require(shutil.disk_usage(args.dest).free>needed,'Insufficient free space: allow at least 13 GB for downloads and extraction')
    for a in m['assets']:
        path=args.cache/a['name']
        if not path.exists():
            require(not args.check_only,f'Missing asset: {path}')
            temp=path.with_name(path.name+'.partial');require(not temp.is_symlink(),'Unsafe download path')
            print('Downloading '+a['name'],flush=True)
            with urllib.request.urlopen(a['url'],timeout=120) as response,temp.open('wb') as f:shutil.copyfileobj(response,f,4*1024*1024)
            require(digest(temp)==(a['sha256'],a['bytes']),'Downloaded asset checksum mismatch');temp.replace(path)
        require(digest(path)==(a['sha256'],a['bytes']),f'Asset checksum mismatch: {a["name"]}')
        print('Verified '+a['name'],flush=True)
        if args.extract or args.check_contents:unpack(a,args.cache,args.dest,{r['path']:r for r in m['files']},write=args.extract)
    print('All certificate-input release assets verified.'+(' Decoded input hashes verified.' if args.extract or args.check_contents else ''))
if __name__=='__main__':
    try:main()
    except (ValueError,OSError,tarfile.TarError) as e:print(f'FAIL: {e}',file=sys.stderr);sys.exit(1)
