"""Offline checker. Run inspect, then build. See README.md for arguments."""
import argparse, concurrent.futures, graphlib, hashlib, json, os, subprocess, sys, time
from pathlib import Path

base=Path(__file__).resolve().parent
out=base/'build'
src=base/'vendor'/'openai-math'/'lean'
pin='5045d0056413266e57c625dcd7c365b10e377c52'
mpin='d13f23b723b8a846827a245b89c10fc7d3f11612'
def check(test,subject):
    if not test: raise RuntimeError(str(subject))
def report_axioms(text,target):
    import re
    head = "'" + target + "' depends on axioms:"
    hits = re.findall(r"(?m)^" + re.escape(head) + r"\s*\[([^\[\]]*)\][ \t]*$",text)
    check(text.count(head)==1 and len(hits)==1,'incomplete or duplicate axiom report for '+target)
    names = sorted(x.strip() for x in hits[0].split(','))
    check(names==sorted(['propext','Classical.choice','Quot.sound']),'unexpected axioms for '+target)
    return names
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def valid(p):
    if not p.is_file():return False
    with p.open('rb') as f:h=f.read(80)
    return h[:5]==b'olean' and h[7:40].rstrip(b'\0')==b'4.34.1' and h[40:80]==pin.encode()
def git_revision(repo):
    return subprocess.check_output([str(git),'-C',str(repo),'rev-parse','HEAD'],timeout=20).strip().decode()
def obj(k):
    return out/(k.replace('.','/')+'.olean')
def marker(k):
    return obj(k).with_suffix('.ok.json')
def source(k):
    f=base/rows[k]['path']
    check(f.resolve().is_relative_to(base) and f.is_file() and sha(f)==rows[k]['sha256'],k)
    return f

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('mode',choices=['inspect','build'])
for flag in ('lean','git','mathlib'):parser.add_argument('--'+flag,required=True,type=Path)
parser.add_argument('--workers',type=int,default=4)
args=parser.parse_args()
lean,git,mathlib=(p.resolve(strict=True) for p in (args.lean,args.git,args.mathlib))
check(lean.is_file() and git.is_file() and mathlib.is_dir() and 1<=args.workers<=16,'arguments')
os.environ.update(GIT_NO_LAZY_FETCH='1',GIT_TERMINAL_PROMPT='0',GCM_INTERACTIVE='Never')
data=json.loads((base/'sources.json').read_text('utf8'))
rows=data['modules']
check(data['mathlib']==mpin and data['compiler']==pin and len(rows)==692,'pins')
check((base/'lean-toolchain').read_text('utf8').strip()=='leanprover/lean4:v4.34.1','toolchain')
ver=subprocess.check_output([str(lean),'--version'],timeout=20).decode()
check('4.34.1' in ver and pin in ver,'Lean version')
check(git_revision(mathlib)==mpin,'Mathlib revision')
repos=[mathlib]
for pkg in data['packages']:
    repo=mathlib/'.lake'/'packages'/pkg['name']
    check(git_revision(repo)==pkg['rev'],repo)
    if pkg['name']!='Cli': repos.append(repo)
libs=[p/'.lake'/'build'/'lib'/'lean' for p in repos]
check(all(p.is_dir() for p in libs),'Mathlib cache')
deps={k:{i for i in row['imports'] if i in rows} for k,row in rows.items()}
order=list(graphlib.TopologicalSorter(deps).static_order())
depth={k:1 for k in order}
for k in reversed(order):
    for d in deps[k]:depth[d]=max(depth[d],depth[k]+1)
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[out,*libs])),LEAN_NUM_THREADS='1')
env['PATH']=str(lean.parent)+os.pathsep+env['PATH']
env['LEAN_SRC_PATH']=os.pathsep.join(map(str,[base,src,*repos]))
runid=hashlib.sha256((base/'sources.json').read_bytes()+str(libs).encode()+ver.encode()).hexdigest()
stamp=out/'environment.sha256'
def inspect():
    count=0
    for p in libs:
        n=0
        for f in p.rglob('*.olean'):
            check(valid(f),f)
            n+=1
        check(n>0,p)
        count+=n
    for k,v in rows.items():
        source(k)
        for a in v['imports']:
            if a in rows:continue
            check(a.split('.')[0] in ['Lean','Mathlib','Init','Std'],a)
            root=libs[0] if a.startswith('Mathlib') else lean.parent.parent/'lib'/'lean'
            check(valid(root/(a.replace('.','/')+'.olean')),a)
    out.mkdir(exist_ok=True)
    stamp.write_text(runid,encoding='utf8')
    print('Verified',len(rows),'modules and',count,'cached objects.',flush=True)

def ready(k):
    if not marker(k).is_file():return False
    m=json.loads(marker(k).read_text('utf8'))
    return m.get('run')==runid and m.get('rc')==0 and valid(obj(k)) and m.get('sha256')==sha(obj(k))
def job(k):
    check(all(ready(d) for d in deps[k]),'missing provider for '+k)
    f=source(k)
    folder=src if k.startswith('OAI.') else base
    dest=obj(k)
    dest.parent.mkdir(exist_ok=True,parents=True)
    log=dest.with_suffix('.log')
    cmd=[str(lean),'-j1','-R',str(folder)]
    if folder==src:cmd+=['-DautoImplicit=false']
    cmd+=['-o',str(dest),str(f)]
    with log.open('wb') as w:
        p=subprocess.run(cmd,stdout=w,stderr=subprocess.STDOUT,cwd=folder,env=env,timeout=1800)
    if p.returncode or not valid(dest):
        raise RuntimeError(f'{k} failed. Read {log}')
    if k in ('CoreAudit','RatioAudit'):
        text=log.read_text('utf8')
        for target in rows[k]['targets']:
            print(target,report_axioms(text,target),flush=True)
    marker(k).write_text(json.dumps(dict(run=runid,rc=0,sha256=sha(dest))),encoding='utf8')
def build():
    check(stamp.is_file() and stamp.read_text('utf8')==runid,'Run inspect first')
    done=set()
    for k in order:
        source(k)
        if deps[k]<=done and ready(k):done.add(k)
    waiting=set(order)-done
    print('Reusing',len(done),'of',len(rows),'modules.',flush=True)
    jobs={}
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
        while waiting or jobs:
            for k in sorted((j for j in waiting if deps[j]<=done),key=lambda i:(-depth[i],i)):
                if len(jobs)>=args.workers:break
                jobs[pool.submit(job,k)]=k
                waiting.remove(k)
            check(jobs,'missing predecessor')
            for future in concurrent.futures.wait(jobs,return_when=concurrent.futures.FIRST_COMPLETED)[0]:
                future.result()
                done.add(jobs.pop(future))
                if len(done)%20==0:print(len(done),'of',len(rows),flush=True)
    check(done==set(rows),'incomplete')
    print('All proofs and axiom checks passed.')
if args.mode=='inspect':inspect()
else:build()
