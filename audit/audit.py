"""Validate logged results and, optionally, rerun every calculation in a temporary directory."""
from pathlib import Path
import hashlib, itertools, json, re, sys, subprocess, tempfile, shutil

R=Path(__file__).resolve().parent

def must(ok,reason):
    if not ok:
        raise ValueError(reason)

def check_logs(p=R):
    def txt(name):
        return (p/name).read_text('utf-8-sig').replace("\r","")
    for line in txt("inputs/SHA256SUMS.txt").splitlines():
        code,name=line.split(maxsplit=1)
        must(hashlib.sha256((p/'inputs'/name).read_bytes()).hexdigest()==code,name)
    print("Original manifest verified")
    for name in ['branches','quantum','check_chain8','recheck_s8','bounds','negative']:
        must(txt(name+'.out').splitlines()==txt('inputs/'+name+'.txt').splitlines(), name)
    for b,k,h in ((6,197357,8),(7,1901507,9)):
        c=txt(f'cross{b}.out')
        v=txt(f'spine{b}.out')
        e=txt(f'spine{b}.err')
        m=k*k*b*(b-1)//2
        must(f'PASS. Covered pairs: {m}' in c and f'states {k}' in c,'cross total')
        must(f'unique {k} maxheight {h}' in v and 'Verified all masks' in v and f'full pairs {m}' in e,'original total')
        must(sorted(map(int,re.findall(r'direction pair (\d+) checked. Violations 0',e)))==list(range(b*(b-1)//2)),'original pairs')
        pairs=[(int(i),int(j)) for i,j in re.findall(r'pair (\d+) (\d+) ok',c)]
        must(sorted(pairs)==list(itertools.combinations(range(b),2)),'different directions')
        levels=re.findall(r'height (\d+) retained (\d+)',c)
        must(levels==re.findall(r'height (\d+) counts (\d+)',e) and levels[-1]==(str(h+1),'0'),'all levels')
        must('70 passed' in txt(f'tests/compare{b}.log'),'filter tests')
        print(f'branching {b}, {k} states, {len(pairs)} direction pairs, {m} combinations')
    for d,h,t in [(2,6,'8'),(3,16,'187 220'),(4,11,'459'),(5,8,'2700'),(6,8,'19659')]:
        must(re.search(f'degree {d} rows [0-9]+ fixed at {h} counts {t} pairs',txt('small.out')),f'degree {d}')
    must('PASS' in txt('third_probability.out'),'third probability')
    must([int(n) for n in re.findall(r'errors tested (\d+)',txt('event_stress.out'))]==[28360,50880,100024],'stress')
    must(txt('tests/direct_prefix.log').count('all histogram entries matched')==6,'prefix')
    values=re.findall(r'maximum (\d+) of (\d+)',txt('tests/double_star.log'))
    must(len(values)==8 and all(int(v)*3==int(n) for v,n in values),'double star')
    print('Audit results agree.')

def rerun():
    if not __debug__:raise RuntimeError('run without -O')
    with tempfile.TemporaryDirectory() as target:
        p=Path(target)
        for name in ['inputs','tests']:shutil.copytree(R/name,p/name,ignore=shutil.ignore_patterns('*.exe','__pycache__','compare?.log','double_star.log','direct_prefix.log'))
        for pattern in ['*.cpp','*.py']:
            for file in R.glob(pattern):shutil.copy(file,p)
        def run(cmd,log,err=None):
            print(*map(str,cmd),flush=True)
            with (p/log).open('w',encoding='utf8') as out:
                if not err:subprocess.run(cmd,cwd=p,stdout=out,check=True)
                else:
                    with (p/err).open('w',encoding='utf8') as f:
                        subprocess.run(cmd,cwd=p,stdout=out,stderr=f,check=True)
        def py(script,log):
            run([sys.executable,'-B',script+'.py'],log)
        def cc(src,opt=''):
            exe=p/'trial.exe'
            subprocess.run(['g++','-O3','-std=c++17','-fopenmp','-mpopcnt','-D_GLIBCXX_ASSERTIONS',*opt.split(),src+'.cpp','-o',str(exe)],cwd=p,check=True)
            return str(exe)
        for name in ['branches','quantum','negative','check_chain8','recheck_s8','bounds']:
            py('inputs/'+name,name+'.out')
        for name in ['expand_small','third_probability','event_stress']:py(name,name+'.out')
        for name in ['double_star','direct_prefix']:py('tests/'+name,'tests/'+name+'.log')
        run([cc('small')],'small.out')
        for b,source in [(6,'b6'),(7,'test7')]:
            flag=f'-DB={b}'
            run([cc('tests/compare',flag)],f'tests/compare{b}.log')
            run([cc('inputs/check_spine',flag),f'inputs/{source}.log'],f'spine{b}.out',f'spine{b}.err')
            run([cc('independent',flag),f'inputs/{source}.log'],f'cross{b}.out')
        check_logs(p)
if __name__=='__main__':
    if '--rerun' in sys.argv:rerun()
    else:check_logs()
