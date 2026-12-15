from pairR import *
T=types[-1];A=types[0]
def sub(x,mask):
 out=0
 for i in bits(x):
    p=W[i]
    for q in product(*[[(p[k+3],z)for z in range(4)if z!=p[k+3]] if mask>>k&1 else [(p[k],p[k+3])] for k in range(3)]):
        a,b=zip(*q);out|=bit(a+b)
 return out
for x,y in product([T,A],repeat=2):
 t1=sub(x,2);t2=sub(y,2)
 ample={p for p in P4 if meets(t1,t2,p)}
 source={p for p in P4 if meets(x,y,p)}
 print(x==T,y==T,len(ample),len(source),len(source-ample),[wt(N4[p])for p in (source-ample)][:5])
 for i,j in [(0,2),(2,0),(1,0),(0,1)]:
    z= {p for p in P4 if meets(sub(x,i),sub(y,j),p)}
    print('alt',i,j,len(z-ample))
