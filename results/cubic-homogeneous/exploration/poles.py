from itertools import product,permutations
from collections import Counter
import os,sys
D=os.environ['D']
def norm(p):
 r={}
 return tuple(r.setdefault(x,len(r)) for x in p)
def words(k):
 return [p for p in product(range(4),repeat=k*2)if all(p[i]!=p[i+k]for i in range(k)) and p==norm(p)]
W=words(3);MAP={x:i for i,x in enumerate(W)}
def bit(w):return 1<<MAP[norm(w)]
U=(1<<len(W))-1
def wt(w):return ''.join(map(str,w))
perm=[[(lambda p:bit(tuple(p[i] for i in a)+tuple(p[i+3]for i in a)))(p)for p in W]for a in permutations(range(3))]
rev=[bit(w[3:]+w[:3]) for w in W]
boxes=[sum(set(bit(w[:3]+p)for p in product(*(set(range(4))-{w[i],w[i+3]} for i in range(3)))))for w in W]
def bits(x):
 while x:
    b=x&-x;yield b.bit_length()-1;x^=b
def names(x):
 return ' '.join(wt(W[j])for j in bits(x))
def act(x,p):
 v=0
 for i in bits(x):v|=p[i]
 return v
def dual(x):
 y=act(x,rev)
 return sum(1<<j for j,z in enumerate(boxes) if z&y)
def canon(x):return min(act(x,p) for p in perm)
def permset(x):return {act(x,p)for p in perm}
def intro(x):
 return {w[:3]for i,w in enumerate(W)if x>>i&1}
def allp(n):
 yield sum(1<<i for i,w in enumerate(W) if len(set(w[:3]))==1 and len(set(w[3:]))==2),1,'trivial'
 for k in range(4,n+1,2):
    for line in open(D+f'/pole{k}'):
        b,c,g,v=line.strip().split()
        yield int(b[::-1],2),int(c),g+' '+v
def survey(n):
 ex={};exc={}
 for x,m,g in allp(n):ex.setdefault(canon(x),g);exc.setdefault(canon(dual(x)),g)
 print('profiles',len(ex),'dual',len(exc))
 print('P domain',Counter(tuple(sorted(wt(t)for t in intro(x))) for x in ex))
 for k in range(4,n+1,2):
    h=[]
    for line in open(D+f'/pole{k}'):
        b,c,g,v=line.strip().split();x=int(b[::-1],2);h.extend([dual(x).bit_count()]*int(c))
    print(k,'min',min(h),'all',h.count(74),'total',len(h))
 mins={}
 for x in sorted(exc,key=int.bit_count):
    if any(not t&~x for y in mins for t in permset(y)):continue
    mins[x]=exc[x]
 print('minimum',len(mins))
 for x,g in mins.items():
    print(g,x.bit_count(),names(U^x))
if __name__=='__main__':survey(int(sys.argv[1]))
