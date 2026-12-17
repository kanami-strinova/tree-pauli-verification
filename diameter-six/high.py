if not __debug__:
    raise RuntimeError("Verification requires Python assertions. Do not use -O.")

from envelope import *
from degree4 import local_random,check_dp,univ
import time
def main(D,generate=False):
    f=here/f'degree{D}.json'
    certs={} if not f.exists() else {tuple(map(tuple,T)):rows for T,rows in json.loads(f.read_text())}
    all_T=sorted(frontier(D),key=size)
    start=time.time()
    for idx,T in enumerate(all_T):
        k=formula(T)
        if T in certs and certs[T]:
            assert check_dp(T,certs[T])
            continue
        if not generate: raise RuntimeError("incomplete certificate file, read-only mode")
        rng=random.Random(D*1000+idx)
        rows=None
        for r in range(1,61):
            cand=local_random(T,rng) if k<(3<<(D-1)) else univ(T)
            if check_dp(T,cand):
                rows=cand
                break
        certs[T]=rows
        print(idx+1,len(all_T),k,size(T),T,r,'ok' if rows else 'missing',round(time.time()-start,2),flush=True)
        f.write_text(json.dumps(list(certs.items())))
    print('passed',sum(bool(row) for row in certs.values()),len(all_T),time.time()-start)
    assert all(certs.values()) and set(all_T)==set(certs)
if __name__=='__main__':
    main(int(sys.argv[1]),'--find' in sys.argv)
