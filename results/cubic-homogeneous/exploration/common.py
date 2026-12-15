from pairR import *
def universal(vals):
 common={p for p in P4 if all(meets(u,v,p)for u in vals for v in vals)}
 print('common',len(common))
 relation=set()
 for w in wc:
    cand=[tuple(pairs.index((i,s))for i,s in zip(w[4:],z))for z in product(*(set(range(4))-{w[i],w[4+i]}for i in range(4)))]
    if all(norm(tuple(pairs[a][0]for a in p)+tuple(pairs[a][1]for a in p)) in {N4[t]for t in common} for p in cand):relation.add(w)
 print('relation',len(relation),[wt(w) for w in list(relation)[:7]])
universal(types[:4]+types[-1:]);universal(types[:4]);universal(types[:1]+types[-1:])
