from pairR import *
def agrees(u,v,p):
 return bool(set(pairs[i][1] for i in avail(u,*p[:2]))&set(pairs[j][1]for j in avail(v,*p[2:])))
def universal(vals):
 common={p for p in P4 if all(agrees(u,v,p)for u in vals for v in vals)}
 print('common',len(common))
 b={N4[t]for t in common}
 relation=set()
 for w in wc:
    cand=[tuple(pairs.index((i,s))for i,s in zip(w[4:],z))for z in product(*(set(range(4))-{w[i],w[4+i]}for i in range(4)))]
    if all(norm(tuple(pairs[a][0]for a in p)+tuple(pairs[a][1]for a in p)) in b for p in cand):relation.add(w)
 print('relation',len(relation),[wt(w) for w in list(relation)[:7]])
universal(types[:4]+types[-1:]);universal(types[:4]);universal(types[:1]+types[-1:])
