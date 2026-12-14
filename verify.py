"""Offline replay of the two independent cases and the full prime-powers proof."""
import argparse, concurrent.futures, graphlib, hashlib, json, os, re, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PIN = '5045d0056413266e57c625dcd7c365b10e377c52'
MATH = 'd13f23b723b8a846827a245b89c10fc7d3f11612'
PROBLEM = 'ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture'
PARENT = 'OMAReductions/R_' + PROBLEM.replace('.', '_') + '_R2'
NAMES = ['RationalLogarithms.independent_triple', 'RationalLogarithms.independent_quadruple',
         'RationalLogarithms.dependent_triple', PROBLEM]
HASHES = {"OMAReductions/R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R2.lean":"23713dd8b02e8f5fed3ba8063d3bef01748573c30cb7c337ad1379f229f13ee2","reductions/ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture.R2.lean":"c26bf6bdf79949ca942b9954b7420f51c408c4a020b894720e4d5cc2ab971b0e","proofs/ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture.R2.H1.lean":"bd98cecb67e6ec558be1cab017f047932a679748be10053bb10f25de8413bc88","proofs/ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture.R2.H2.lean":"9e0a9e7799681f39667c78c1c623eb879982b3cdf1d0988f915be794d005581c","AlaogluLogs.lean":"c10ada17d6904ded22bde651681783de9e8c70c28b5883ee7bf03fa67e7d25e4"}

HASHES['AlaogluRatios.lean'] = 'b3eb8b7aab0a0ea78f9ed4d1d402baa2309c2d8ea9a7fe790d3abb4ba98e311f'
RATIO_NAMES = NAMES + ['OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R2.distinctGains',
                       'verified_arithmetic',
                       'ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture']

def require(ok, message):
    if not ok:
        raise RuntimeError(str(message))

def pinned(path, digest):
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == digest, path)
    return raw

def header(path):
    with path.open('rb') as f:
        b = f.read(80)
    require(b[7:13] == b'4.34.1' and b[40:80] == PIN.encode(), path)

def audit(output, names):
    messages = [json.loads(line) for line in output.splitlines() if line.strip()]
    require(not any(m['severity']=='error' for m in messages), 'Lean error')
    reports = [m['data'] for m in messages if m['severity']=='information' and
               'depends on axioms' in m.get('data','')]
    require(len(reports)==len(names), reports)
    for name in names:
        want = "'" + name + "' depends on axioms: [propext, Classical.choice, Quot.sound]"
        require(sum(' '.join(x.split()) == want for x in reports)==1, name)
    return reports

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lean', required=True, type=Path)
    ap.add_argument('--git', required=True, type=Path)
    ap.add_argument('--mathlib', required=True, type=Path)
    ap.add_argument('--workers', type=int, default=2)
    ap.add_argument('--inspect', action='store_true')
    ap.add_argument('--with-ratios', action='store_true', help='also check the two-sided prime-ratio theorem')
    ap.add_argument('--reuse', type=Path, help='use a trusted prebuilt OAI cache instead of building')
    a = ap.parse_args()
    require(1 <= a.workers <= 8, 'workers must be 1 through 8')
    for exe in [a.lean, a.git]:
        require(exe.is_absolute() and exe.is_file(), exe)
    require(a.mathlib.is_absolute() and a.mathlib.is_dir(), a.mathlib)
    env = dict(os.environ, LEAN_NUM_THREADS='1', GIT_TERMINAL_PROMPT='0', GCM_INTERACTIVE='Never',
               GIT_NO_LAZY_FETCH='1', PYTHONUTF8='1', PYTHONIOENCODING='utf-8')
    def read(*cmd):
        return subprocess.check_output(cmd, cwd=HERE, env=env, timeout=60).decode('utf8').strip()
    require(PIN in read(a.lean,'--version'), 'Lean pin')
    require(read(a.git,'-C',a.mathlib,'rev-parse','HEAD')==MATH, 'Mathlib pin')
    deps = a.mathlib/'.lake'/'packages'
    libs = [d/'.lake'/'build'/'lib'/'lean' for d in [a.mathlib] +
            [deps/n for n in ('plausible','LeanSearchClient','importGraph','proofwidgets','aesop','Qq','batteries')]]
    for d in libs:
        objects = list(d.rglob('*.olean'))
        require(d.is_dir() and objects, d)
        for f in objects: header(f)
    for f,h in HASHES.items(): pinned(HERE/f,h)
    rows = json.loads(pinned(HERE/'providers.json','668cc46f386df6675e22a971f1b8b3561aa630919f1a020755725c519a6a115e'))
    require(len(rows)==680, 'provider count')
    src = HERE/'vendor'/'lean'
    graph = {}
    for name,r in rows.items():
        path = HERE/'vendor'/r['path']
        require(path.resolve().is_relative_to(src) and
                path == (src/Path(*name.split('.'))).with_suffix('.lean'), name)
        text = pinned(path, r['sha256']).decode('utf8')
        actual = {n.replace('«','').replace('»','') for n in
                  re.findall(r'(?m)^\s*(?:(?:public|meta)\s+)*import\s+([^\s/-]+)',text)
                  if n.startswith('OAI.')}
        graph[name] = {v for v in r['imports'] if v.startswith('OAI.')}
        require(actual == graph[name] and actual <= rows.keys(), name)
    ts = graphlib.TopologicalSorter(graph)
    ts.prepare()
    print('Verified source hashes, compiler and Mathlib cache.', flush=True)
    if a.inspect: return
    import tempfile
    out = Path(tempfile.mkdtemp(prefix='replay-',dir=HERE))
    print('Logs and new outputs in', out, flush=True)
    cache = a.reuse.resolve() if a.reuse else out
    env['LEAN_PATH'] = os.pathsep.join(str(p) for p in dict.fromkeys([out,cache,*libs]))
    def lean(label, *args):
        log = out/(label+'.log')
        with log.open('wb') as f:
            run = subprocess.run([a.lean,'-j1',*args],cwd=HERE,env=env,timeout=1800,
                                 stdout=f,stderr=subprocess.STDOUT)
        require(run.returncode==0, log)
        return log
    def build(k):
        obj = (cache/Path(*k.split('.'))).with_suffix('.olean')
        if not a.reuse:
            obj.parent.mkdir(exist_ok=True,parents=True)
            lean(k,'-DautoImplicit=false','-R',src,'-o',obj,HERE/'vendor'/rows[k]['path'])
        header(obj)
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers) as pool:
        count = 0
        while ts.is_active():
            batch = ts.get_ready()
            list(pool.map(build,batch))
            ts.done(*batch)
            count += len(batch)
            if not a.reuse: print('Verified providers',count,flush=True)
    require(count==len(rows),'incomplete build')
    obj = out/(PARENT+'.olean')
    obj.parent.mkdir(parents=True,exist_ok=True)
    lean('parent','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-R',HERE,'-o',obj,HERE/(PARENT+'.lean'))
    header(obj)
    for key in ('H1','H2'):
        text = (HERE/'proofs'/(PROBLEM+'.R2.'+key+'.lean')).read_text('utf8')
        test = out/(key+'.lean')
        test.write_bytes((text+'\n#print axioms OMA.solution\n').encode())
        log = lean(key,'--json','-R',out,test)
        print(key, audit(log.read_text('utf8'), ['OMA.solution']), flush=True)
    log = lean('combined','--json','-R',HERE,HERE/'AlaogluLogs.lean')
    print(audit(log.read_text('utf8'),NAMES),flush=True)

    if a.with_ratios:
        full = lean('ratios','--json','-R',HERE,HERE/'AlaogluRatios.lean')
        print(audit(full.read_text('utf8'),RATIO_NAMES),flush=True)

if __name__ == '__main__':
    main()
