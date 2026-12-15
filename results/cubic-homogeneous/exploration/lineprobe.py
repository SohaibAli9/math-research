from kernel import *
def canonical_line(x):
 y=tuple(sorted(x));return min(y,tuple(-v for v in y[::-1]))
def best(v):
 f=poly(weight(8),.381);g=poly(weight(10),.267)
 choices=[]
 for u in sorted(set(permutations(v))):
    k=sum(map(abs,t3(u)))
    if av(u,[.5]*3,8,f)>0:choices.append((8*k,8,u))
    if av(u,[1/12,1/12,7/12],10,g)>0:choices.append((10*k,10,u))
 return min(choices)
def pts(n):
 f=poly(weight(n),.381 if n==8 else .267)
 for t in product(range(-n,n+1),repeat=3):
    i,j,k=t
    if t<=(0,0,0):continue
    a=(i+j+k)*6 if n==8 else (i+j+7*k)
    if a%12 in (3,9):continue
    if f(t)*cos(a*pi/6)<0:yield t
def all_lines():
 e={i:list(pts(i))for i in [8,10]}
 print(len(e[8]),len(e[10]))
 first=list(pts(8))
 c={can((*a,0))for a in first if gcd(*a)==1}
 c|={can((a//gcd(a,b,c),b//gcd(a,b,c),c//gcd(a,b,c),0))for a,b,c in first}
 lines=set();print('normals',len(c))
 for v in c:
    ws,n,u=best(v);a,b,c0=t3(u)
    for i,j,k in e[n]:
        x=b*k-c0*j;y=c0*i-a*k;z=a*j-b*i;d=gcd(x,y,z)
        if not d:continue
        x//=d;y//=d;z//=d
        lines.add(canonical_line([x,y,z,-x-y-z]))
 return lines
def success(x,t,p):
 a,b,c,d=sorted(t*z%p for z in x)
 return (b*6<=p and p<=2*d and 3*d<=2*p) or (2*p<=b*5 and d*5<=3*p)or(2*p<=a*5 and c*5<=3*p)
if __name__=='__main__':
 lines=all_lines()
 print('lines',len(lines),'height',max(max(map(abs,x))for x in lines),flush=True)
 with open(__import__('os').environ['D']+'/klines','w')as w:
    for l in sorted(lines):print(*l,file=w)
 fail=[]
 for x in lines:
    if not any(success(x,t,503)for t in range(1,503)):
        fail.append(x)
 print('fail',len(fail),sorted(fail)[:40])
