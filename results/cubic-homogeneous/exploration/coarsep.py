from itertools import product,combinations,permutations
from collections import Counter
edges=[(0,1),(0,2),(1,2),(0,3),(1,4),(2,5),(3,5),(4,5)]
N=[[v for i,v in edges if i==u]+[i for i,v in edges if v==u]+[6]*(u in [3,4]) for u in range(6)]
print(N)
pairs=list(combinations(range(4),2));low=[(0,),(1,),(2,),(3,)]+pairs
def words():yield from product(low,low,low,[(1,),(2,),(1,2)],[(1,),(2,),(1,2)],low,[(0,)])
def classify(w):
 if any(set(w[a])&set(w[b])for a,b in edges):return
 vars=[i for i,x in enumerate(w)if len(x)==2]
 rows=[];eqs=[]
 for i,row in enumerate(N):
    choices=[v for v in row if v in vars]
    labels=[w[v][0]for v in row if v not in vars]
    need=[bits for bits in product(range(2),repeat=len(choices))if len(set(labels+[w[v][b]for b,v in zip(bits,choices)]))==2]
    if len(need)==2**len(choices):continue
    if len(choices)==3:
        if len(need)==6 and (0,0,0)not in need and (1,1,1)not in need:rows.append((i,choices))
        else:return
    elif len(choices)==2:
        if len(need)==2 and need[0][0]!=need[1][0]and need[0][1]!=need[1][1]:
            eqs.append((i,choices,need[0][0]^need[0][1]))
        else:return
    else:return
 if len(eqs)==len(vars)-1 and len(rows)==1:
    return tuple(vars),rows,eqs
if __name__=='__main__':
 for w in words():
    q=classify(w)
    if q is not None:print(w,q)
