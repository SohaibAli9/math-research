from lineprobe12 import *
def gen():
 first=list(pts(10))
 norms={can((a//gcd(a,b,c),b//gcd(a,b,c),c//gcd(a,b,c),0))for a,b,c in first}
 lines=set();ds=set();skips=[];f=poly(weight(10),.267)
 for v in norms:
    cand=[(sum(map(abs,t3(u))),u)for u in set(permutations(v))if av(u,[1/12,1/12,7/12],10,f)>0]
    if not cand:
        skips.append(v);continue
    cost,u=min(cand)
    a,b,c=t3(u)
    for i,j,k in first:
        x=b*k-c*j;y=c*i-a*k;z=a*j-b*i;d=gcd(x,y,z)
        if not d:continue
        ds.add(d)
        x//=d;y//=d;z//=d
        lines.add(canonical_line([x,y,z,-x-y-z]))
 for x,y in product(range(-10,11),repeat=2):
    if gcd(x,y)==1:
        lines.add(canonical_line([x,y,-x-y,0]))
        lines.add(canonical_line([x,y,-x,-y]))
 print('normals',len(norms),len(first),'cases',len(lines),skips,'max',max(max(map(abs,x))for x in lines),'div',sorted(ds),flush=True)
 with open(__import__('os').environ['D']+'/klinessix','w')as w:
    for l in sorted(lines):print(*l,file=w)
 return lines
if __name__=='__main__':gen()
