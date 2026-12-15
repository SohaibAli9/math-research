from localmarks import *
@cache
def middle(u,c):
 col,f=pairs[c]
 return {(i,j)for i in range(12)for j in range(12)for x in set(range(4))-{col,f} if u&bit((pairs[i][1],pairs[j][1],x,pairs[i][0],pairs[j][0],col))}
@cache
def options(u,x,y):
 return avail(u,x,y)
@cache
def fit(u,a,b,m,c,v,d,e):
 return any((i,j)in middle(m,c) for i in options(u,a,b) for j in options(v,d,e))
def test(x,y,m,mid):
 a0=sub(x,2);a1=sub(y,2)
 count=src=bad=0
 for a in range(1):
  for b,c,d,e in product(range(12),repeat=4):
    if fit(a0,a,b,mid,c,a1,d,e):continue
    count+=1
    if fit(x,a,b,m,c,y,d,e):bad+=1
 return count,bad
for x,y in product([T,A],repeat=2):
 print('middle',x==T,y==T,[test(x,y,m,m)for m in [T,*types[:4]]],'marked',test(x,y,T,sub(T,4)),flush=True)
