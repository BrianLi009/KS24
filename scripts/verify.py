#!/usr/bin/env python3
"""Plan or execute certificate rechecks. This does not rerun graph enumeration/search.

--execute regenerates SAT/LRAT proofs and can be expensive. Without it, only the
job plan is printed. Saved historical logs are never substituted for fresh results.
"""
from pathlib import Path
import argparse,hashlib,json,os,re,shlex,shutil,subprocess,sys,time
from common import ROOT,require,manifest,digest,verify_inputs,verify_repository,check_order,parts_count

def make_plan():
    coverage=json.loads((ROOT/'audit/coverage.json').read_text());jobs=[]
    jobs.append(dict(id='library-base',phase='library',kind='obs',library='data/obstructions/libstar.txt',certificate='obstructions/libstar.cert',expected=1105,inputs=['obstructions/libstar.cert']))
    for i in [1105,1106]:jobs.append(dict(id=f'library-{i}',phase='library',kind='extension',entry=i,expected=1,inputs=[]))
    for row in coverage['orders']:
        n=row['order'];parts=2 if n==24 else 1;levels=f'orders/{n}/e{n}.levels'
        for p in range(parts):
            checked=sum(parts_count(c,p,parts) for c in row['level_counts'].values())
            jobs.append(dict(id=f'enum{n:02d}-{p}',phase='enum',kind='enum',n=n,part=p,parts=parts,levels=levels,witnesses=f'orders/{n}/e{n}.wits',level_count=len(row['level_counts']),checked=checked,final=row['final_structures'] if p==0 else 0,inputs=[levels,f'orders/{n}/e{n}.wits',f'orders/{n}/final{n}.txt']))
        def orderjob(label,cert,p,parts,checked,extended=False,cube=None):
            inputs=[levels]+([cert] if cert.startswith('orders/') else [])
            job=dict(id=label,phase='orders',kind='order',n=n,part=p,parts=parts,levels=levels,certificate=cert,library='data/obstructions/'+('libstarstar.txt' if extended else 'libstar.txt'),total=parts_count(row['final_structures'],p,parts),checked=checked,inputs=inputs)
            if cube is not None:job['cube']=cube
            jobs.append(job)
        if n<=22:
            suffix='s' if n in [20,22] else '';orderjob(f'order{n:02d}',f'orders/{n}/c{n}{suffix}.cert',0,1,row['final_structures'])
        elif n==23:
            for p in range(3):orderjob(f'order23-{p}',f'orders/23/c23{"k" if p==0 else "s"}.cert',p,3,parts_count(row['final_structures'],p,3))
        else:
            for p in range(35):orderjob(f'order24-primary-{p:02d}','orders/24/c24all.cert',p,35,row['primary_parts'][p]['checked'])
            orderjob('order24-q1','data/order24/hard/q1.cert',1,35,1)
            for p in [6,24]:orderjob(f'order24-l34-{p:02d}','data/order24/hard/l34.cert',p,35,1,True)
            for k in range(12):orderjob(f'order24-s8-{k:02d}','data/order24/hard/s8.cert',0,35,1,False,[k,12])
    require(len(jobs)==103 and len({j['id'] for j in jobs})==103,'Incomplete/duplicate verification plan')
    return jobs

def parse_orders(text):
    if '-' in text:
        lo,hi=map(int,text.split('-'));require(1<=lo<=hi<=24,'Orders must lie in 1–24');return set(range(lo,hi+1))
    result={int(x) for x in text.split(',')};require(result and result<=set(range(1,25)),'Invalid order selection');return result

def run_job(job,args,identity):
    directory=args.out/job['id'];directory.mkdir(parents=True,exist_ok=False)
    def path(rel):return str((ROOT/rel if rel.startswith('data/') else args.artifacts/rel).resolve())
    kind=job['kind'];command=[str(args.checker)];env=os.environ.copy()
    env.pop('SKY_KPART',None);env.pop('SKY_KPARTS',None)
    if kind in ['obs','extension']:
        if kind=='obs':lib=path(job['library']);cert=path(job['certificate'])
        else:
            graph=(ROOT/'data/obstructions/libstarstar.txt').read_text().splitlines()[job['entry']]
            lib=str((directory/'singleton.txt').resolve());Path(lib).write_text(graph+'\n');cert=str(ROOT/f'data/obstructions/certs/{job["entry"]}.cert')
        command+=['obsS',lib,cert]
    elif kind=='enum':
        command+=['enumS',str(job['n']),path(job['levels']),path(job['witnesses']),str((directory/'final.txt').resolve()),str(job['part']),str(job['parts'])]
    else:
        command+=['orderS',str(job['n']),path(job['library']),path(job['levels']),path(job['certificate']),str(args.cadical),str(directory.resolve()),str(job['part']),str(job['parts'])]
        if 'cube' in job:env.update(SKY_KPART=str(job['cube'][0]),SKY_KPARTS=str(job['cube'][1]))
    metadata=dict(job=job,command=command,executables=identity,cube_environment={k:env[k] for k in ['SKY_KPART','SKY_KPARTS'] if k in env},started_utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),input_manifest_sha256=digest(ROOT/'manifests/artifacts.json')[0],repository_manifest_sha256=digest(ROOT/'manifests/SHA256SUMS.repository')[0],accepted=False)
    record=directory/'result.json';record.write_text(json.dumps(metadata,indent=2)+'\n')
    print('Running '+job['id'],flush=True)
    with (directory/'stdout.log').open('w') as stdout,(directory/'stderr.log').open('w') as stderr:
        proc=subprocess.run(command,env=env,stdout=stdout,stderr=stderr)
    text=(directory/'stdout.log').read_text();metadata['exit_code']=proc.returncode
    try:
        if kind in ['obs','extension']:
            require(proc.returncode==0 and text.strip()==f'library={job["expected"]} certified={job["expected"]} failed=0','Obstruction verification failed')
        elif kind=='enum':
            expected=f'enumS part {job["part"]}/{job["parts"]}: enumCheck=true levels={job["level_count"]} checked={job["checked"]} failed=0 final={job["final"]} sorted=true'
            require(proc.returncode==0 and text.strip()==expected,'Enumeration verification failed')
            if job['part']==0:
                require(digest(directory/'final.txt')==digest(args.artifacts/f'orders/{job["n"]}/final{job["n"]}.txt'),'Fresh final identities differ')
        else:
            check_order(text,job['n'],job['part'],job['parts'],job['total'],job['checked'],proc.returncode)
            cube=re.findall(r'^cube part (\d+)/(\d+):',text,re.M)
            require(cube==([tuple(map(str,job['cube']))] if 'cube' in job else []),'Cube environment mismatch')
        metadata['accepted']=True
    finally:
        metadata['finished_utc']=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime());record.write_text(json.dumps(metadata,indent=2)+'\n')
    print('Accepted '+job['id'],flush=True)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--artifacts',type=Path,default=ROOT/'artifacts');ap.add_argument('--out',type=Path,default=ROOT/'verification/recheck')
    ap.add_argument('--checker',type=Path,default=ROOT/'lean/.lake/build/bin/skycheck');ap.add_argument('--cadical',default='cadical')
    ap.add_argument('--orders',default='1-24');ap.add_argument('--phase',choices=['all','library','enum','orders'],default='all');ap.add_argument('--only',help='Run exactly one listed job ID');ap.add_argument('--execute',action='store_true')
    args=ap.parse_args();orders=parse_orders(args.orders);plan=make_plan()
    selected=[j for j in plan if (args.phase=='all' or j['phase']==args.phase) and ('n' not in j or j['n'] in orders) and (args.only is None or j['id']==args.only)]
    require(selected,'No matching verification jobs')
    if not args.execute:
        print(json.dumps(selected,indent=2));print(f'{len(selected)} jobs. Add --execute to perform certificate verification.',file=sys.stderr);return
    verify_repository();args.checker=args.checker.resolve();require(args.checker.is_file(),'Build lean/skycheck first')
    solver=shutil.which(str(args.cadical));require(solver is not None,'CaDiCaL executable not found');args.cadical=Path(solver).resolve()
    paths={p for j in selected for p in j['inputs']}
    print('Verifying selected input hashes...',flush=True);verify_inputs(args.artifacts,paths)
    for p in paths:require((args.artifacts/p).is_file(),f'Extract inputs first: {p}')
    identity={name:dict(path=str(p),sha256=digest(p)[0]) for name,p in [('checker',args.checker),('cadical',args.cadical)]}
    for j in selected:require(not (args.out/j['id']).exists(),f'Existing job directory: {j["id"]}. Choose a new --out path to preserve prior records.')
    for j in selected:run_job(j,args,identity)
    print(f'Accepted {len(selected)} / {len(plan)} jobs in the complete plan.')
    if len(selected)==len(plan):print('All required fresh verification jobs accepted.')
    else:print('Partial recheck only; this does not establish acceptance of the complete package.')
if __name__=='__main__':
    try:main()
    except (ValueError,OSError) as e:print(f'FAIL: {e}',file=sys.stderr);sys.exit(1)
