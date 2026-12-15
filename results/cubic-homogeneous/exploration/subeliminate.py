from common_mark import *
from squaremenu import pairtest,S
T=types[-1];A=types[0]
ample={p for p in P4 if agrees(T,T,p)}
for j in range(1,4):
 e,f=sorted(set(range(1,4))-{j})
 q={p for p in P4 if pairtest(p,0,j) and pairtest(p,e,f)}
 print('test',j,len(q),len(q-ample),[wt(N4[p]) for p in q-ample][:25])
 for k,l in [(T,T),(A,T),(T,A)]:
    q={p for p in P4 if meets(k,l,(p[0],p[j],p[e],p[f]))}
    print('pole',j,k==T,l==T,len(q),len(q-ample))
 print('square',len(S),len({p for p in P4 if (p[0],p[e],p[j],p[f]) in S} - ample))
