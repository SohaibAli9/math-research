from kernel import *
def canonical_line(x):
 y=tuple(sorted(x));return min(y,tuple(-v for v in y[::-1]))
def best(v):
 f=poly(weight(12),.198);g=poly(weight(10),.267)
 choices=[]
 for u in sorted(set(permutations(v))):
    k=sum(map(abs,t3(u)))
    if av(u,[.5]*3,12,f)>0:choices.append((12*k,12,u))
    if av(u,[1/12,1/12,7/12],10,g)>0:choices.append((10*k,10,u))
 return min(choices)
def pts(n):
 f=poly(weight(n),.198 if n==12 else .267)
 for t in product(range(-n,n+1),repeat=3):
    i,j,k=t
    if t<=(0,0,0):continue
    a=(i+j+k)*6 if n==12 else (i+j+7*k)
    if a%12 in (3,9):continue
    if f(t)*cos(a*pi/6)<0:yield t
def all_lines():
 e={i:list(pts(i))for i in [12,10]}
 print(len(e[12]),len(e[10]))
 first=list(pts(10))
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
 return (b*6<=p and p<=2*d and 3*d<=2*p) or (3*p<=b*7 and d*7<=4*p)or(3*p<=a*7 and c*7<=4*p)
if __name__=='__main__':
 lines=all_lines()
 print('lines',len(lines),'height',max(max(map(abs,x))for x in lines),flush=True)
 with open(__import__('os').environ['D']+'/klines12','w')as w:
    for l in sorted(lines):print(*l,file=w)
 exit(0)
 fail=[]
 for x in lines:
    if not any(success(x,t,503)for t in range(1,503)):
        fail.append(x)
 print('fail',len(fail),sorted(fail)[:40])
