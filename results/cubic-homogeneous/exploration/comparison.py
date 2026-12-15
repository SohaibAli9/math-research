from itertools import combinations
from common_mark import *
U=[types[-1],types[0]]
def compare(pairs0):
 common={p for p in P4 if all(agrees(u,v,p)for u,v in pairs0)}
 b={N4[t]for t in common}
 relation=set()
 for w in wc:
    cand=[tuple(pairs.index((i,s))for i,s in zip(w[4:],z))for z in product(*(set(range(4))-{w[i],w[4+i]}for i in range(4)))]
    if all(norm(tuple(pairs[a][0]for a in p)+tuple(pairs[a][1]for a in p)) in b for p in cand):relation.add(w)
 print('common',len(common),'relation',len(relation),Counter(wt(norm(w[4:]))for w in relation),flush=True)
for t in combinations(list(product(U,repeat=2)),2):compare(t)
