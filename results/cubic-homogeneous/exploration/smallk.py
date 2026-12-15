from bitline import *
def canonical_face(x,p):
 return min(tuple(sorted(t*pow(v,-1,p)%p for t in x))for v in x if v)
def small(p):
 w=[masks(p,i,0)for i in range(p)]
 out=set();n=0
 for a in range(p):
    for b in range(a,p):
        c=(-1-a-b)%p
        if c<b:continue
        n+=1
        if not acceptable(w[1],w[a],w[b],w[c]):out.add(canonical_face((1,a,b,c),p))
 return n,out
if __name__=='__main__':
 count=0;k=0
 special=[tuple(map(int,l.split()))for l in open(D+'/exlines12.in')]
 with open(D+'/exsmallmix','w')as w:
    for p in range(2,367):
        if not prime(p):continue
        n,exc=small(p);count+=n
        fix={canonical_face([y%p for y in x],p)for x in special}
        q=exc-fix;k+=len(q)
        if q or p<10:print(p,n,len(exc),len(q),flush=True)
        for t in sorted(exc):print(p,*t,file=w)
 print(count,k)
