"""Explore the exceptional subgroups in the three-hole calculation."""
from collections import Counter
import itertools, math
from pathlib import Path
import subprocess
import sys
import os

FREE=(0,0,0)

def egcd(a,b):
    if b==0:return abs(a), (1 if a>=0 else -1),0
    d,x,y=egcd(b,a%b)
    return d,y,x-(a//b)*y

def add(L,v):
    a,b,c=L
    x,y=v
    if not c and not y:
        return math.gcd(a,x),0,0
    h,u,z=egcd(c,y)
    j=math.gcd(a,(x*c-b*y)//h)
    t=u*b+z*x
    return j,(t%j if j else t),h

def generators(L):
    a,b,c=L
    if a:yield (a,0)
    if c:yield (b,c)

def member(L,v):
    a,b,c=L
    x,y=v
    if c:
        if y%c:return False
        x-=(y//c)*b
    elif y:return False
    return x%a==0 if a else x==0

def contains(L,P):
    return all(member(L,u) for u in generators(P))

def valid(L):
    return not any(member(L,p) for p in [(1,0),(0,1),(1,-1)])

def axes():
    for o,x,y in itertools.permutations(((0,0),(1,0),(0,1))):
        yield (x[0]-o[0],x[1]-o[1],y[0]-o[0],y[1]-o[1])

def change(v,T):
    x,y=v;a,b,c,d=T
    return a*x+c*y,b*x+d*y

def orbit(L):
    out=set()
    for T in axes():
        R=FREE
        for g in generators(L):
            R=add(R,change(g,T))
        out.add(R)
    return out

def priority(L):
    a,b,c=L
    dist=lambda t:abs(t[0])+abs(t[1])+abs(t[0]+t[1])
    return int(bool(a))+int(bool(c)),a*c,sum(dist(z) for z in generators(L)),int(bool(c)),L

def canon(L):
    return min(orbit(L),key=priority)

def children(L,rows):
    return {canon(K) for v in rows if (K:=add(L,v))!=L and valid(K)}

def match(L,db):
    for K in sorted(orbit(L),key=priority):
        for P,D in db.items():
            if contains(K,P) and all(not member(K,x) for x in D):
                return K,P

def parse(path):
    if not path.exists():return None
    data=path.read_text().splitlines()
    if not data or not data[-1].startswith('PASS'):return None
    for line in data:
        if line.startswith('NEQ'):
            return [tuple(map(int,s.split(','))) for s in line.split()[1:]]
    return None

def directory():
    p=Path(os.environ['DATA'])/'free3-search'
    p.mkdir(exist_ok=True)
    return p

def proofpath(L):
    return directory()/('_'.join(map(str,L))+'.txt')

def check(L,cmd,limit,cases=18):
    p=proofpath(L)
    if (r:=parse(p)) is not None:return r
    with p.open('w') as f:
        proc=subprocess.run([cmd,*map(str,L),str(limit),str(cases)],stdout=f,stderr=f)
    if proc.returncode:return None
    return parse(p)

def plan(db):
    rest={FREE};done={};gaps=set()
    while rest:
        L=rest.pop()
        if L in done or L in gaps:continue
        choice=match(L,db)
        if choice is None:
            gaps.add(L)
            continue
        K,P=choice
        kids=children(K,db[P])
        done[L]=(K,P,kids)
        rest.update(kids)
    return done,sorted(gaps,key=priority)

def load():
    ans={}
    for p in sorted(directory().glob('*_*.txt')):
        if (d:=parse(p)) is not None:
            L=tuple(map(int,p.stem.split('_')))
            ans[L]=d
    return dict(sorted(ans.items(),key=lambda z:priority(z[0])))

def scan():
    db=load()
    done,gaps=plan(db)
    print('proved',len(db),'covered',len(done),'missing',len(gaps))
    print('by rank',Counter(priority(z)[0] for z in gaps))
    print('missing',gaps[:60])
    return db,done,gaps

def main():
    if len(sys.argv)<2:
        scan();return
    cmd=sys.argv[1]
    limit=int(sys.argv[2]) if len(sys.argv)>=3 else 4000000
    attempted=set()
    while True:
        db=load();done,gaps=plan(db)
        candidates=[L for L in gaps if L not in attempted]
        if not candidates:break
        L=candidates[0];attempted.add(L)
        print('trial',L,'known',len(db),'covered',len(done),'frontier',len(gaps),flush=True)
        ans=check(L,cmd,limit)
        print('result',L,len(ans) if ans else None,flush=True)
    scan()
if __name__=='__main__':main()
