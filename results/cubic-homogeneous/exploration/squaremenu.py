from pairR import *
def square(w):
 colors=tuple(pairs[p][0]for p in w)
 for t in product(*(set(range(4))-set(pairs[p])for p in w)):
    if all(t[i]!=t[i-1]and len({t[i-1],t[(i+1)%4],colors[i]})==2 for i in range(4)):return True
 return False
def pairtest(w,a,b):
 x,y=pairs[w[a]];u,v=pairs[w[b]]
 return x!=u and y!=u and v!=x
S={w for w in P4 if square(w)}
print('full',len(S))
for j in range(1,4):
 e,f=sorted(set(range(1,4))-{j})
 q={p for p in P4 if pairtest(p,0,j) and pairtest(p,e,f)}
 print('test',j,len(q),len(q-S),[wt(N4[p]) for p in q-S][:25])
