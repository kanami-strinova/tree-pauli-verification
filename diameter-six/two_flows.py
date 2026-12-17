if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
from two_base import *
sys.path.insert(0,str(Path(__file__).resolve().parent/'independent'))
from flows import adjacency,cost,check_local,pauli_check,flows
import itertools

def verify(T,rows):
    adj=adjacency(T)
    D=max(a.bit_count() for a in adj)
    assert len(rows)==cost(T,D)
    check_local(adj,rows)
    for w,m in rows:pauli_check(adj,m)
    return flows(adj,rows)

for m in range(2,8):
    for hh in [False,True]:
        T=tree(m)
        r=encode(T,initial(m,hh))
        print(m,'HH' if hh else 'LH','states',verify(T,r),flush=True)
arms=[a[::-1] for k in range(1,4) for a in itertools.combinations_with_replacement(range(4),k) if a[-1]]
for T in itertools.product(arms,repeat=2):
    verify(T,solve(T))
print('checked',len(arms)**2,'inputs of maximum degree <=4')
for T in [((8,8,6,4),(7,6,6,4)),((7,5,4,4),(4,4,3,2,1,1)),((4,3,2,2,1,1,1),(7,6,3,1)),((7,),(1,)*6),((6,),(6,)),((1,)*6,(1,)*7)]:
    print(T,'states',verify(T,solve(T)),flush=True)
