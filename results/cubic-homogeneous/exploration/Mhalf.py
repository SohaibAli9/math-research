from pairR import *
T=types[-1];A=types[0]
def check_side(a,b,x,y,t):
 return {(z,m)for z in range(4)for m in range(4)}
for req in ((T,A),(T,A,*types[1:4])):
 l=[]
 for x,y,t,a,b in product(range(4),repeat=5):
    if x==a or y==b or (x,y,t,a,b)!=norm((x,y,t,a,b)):continue
    if all(any(pairs[i][1]==t for i in avail(u,pairs.index((a,f)),pairs.index((b,h))))for f,h in product(set(range(4))-{a,x},set(range(4))-{b,y})for u in req):l.append((x,y,t,a,b))
 print(len(l),[wt(p) for p in l])
