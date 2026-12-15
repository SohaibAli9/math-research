"""Can an arbitrary pair with k-2 weights win in 3 more degree steps?"""
from itertools import combinations, product
from collections import Counter
import sys


class Tail:
    def __init__(self,k,cut=3,limit=50000,depth=7):
        self.k,self.cut,self.limit,self.depth=k,cut,limit,depth
        self.n=0
        self.stats=Counter()

    def routes(self,a,adj,terms):
        order={x:i for i,x in enumerate(terms)}
        P={ij:{} for ij in combinations(terms,2)}
        for i,s in enumerate(terms[:-1]):
            def dfs(x,seen,c,virtual):
                if order.get(x,-1)>i:
                    data=P[s,x]
                    if virtual:
                        for val in self.bundle:
                            data.setdefault((val+c)%self.k,[]).append(seen)
                    else:
                        data.setdefault(c%self.k,[]).append(seen)
                for y,e in adj[x].items():
                    if y in seen:continue
                    dfs(y,seen|{y},c+e+a[y],virtual or (x<2 and y<2))
            dfs(s,{s},a[s],False)
        return P

    def protected(self,caps,P,adj):
        for (x,y),ps in P.items():
            size=len(ps)
            if size>=self.k:return True
            if size==self.k-1:
                if max(caps[x],caps[y])<=self.cut-2:return True
                if min(caps[x],caps[y])>self.cut-1:continue
                for z in caps:
                    if z in (x,y) or caps[z]>self.cut-1:continue
                    current={frozenset({z})}
                    while current:
                        nxt=set()
                        for shield in current:
                            if not all(any(not v&shield for v in group) for group in ps.values()):continue
                            reach=set().union(*(adj[u].keys() for u in shield))
                            if x in reach and y in reach:return True
                            nxt.update(shield|{u} for u in reach-shield-{x,y})
                        current=nxt
        return False

    def visit(self,a,adj,caps,hist):
        k=self.k
        terms=tuple(caps)
        P=self.routes(a,adj,terms)
        if self.protected(caps,P,adj):return
        self.n+=1
        self.stats[tuple(sorted(caps.values()))]+=1
        if not terms or len(hist)>=self.depth or self.n>self.limit:
            print("open",len(hist),self.n,"history",hist,"caps",caps,"labels",a,"P",P.keys())
            print("edges",[(i,j,w) for i in range(len(adj)) for j,w in adj[i].items() if i<j])
            return True

        def weights(x,y):
            return P.get((x,y),P.get((y,x)))

        res=set(range(k))
        for hsize in range(len(caps),1,-1):
            for hit in combinations(terms,hsize):
                d={i:caps[i]+int(i in hit) for i in terms}
                h=min(d.values())
                if hsize>h+self.start:continue
                kept=tuple(i for i in hit if d[i]<=self.cut)
                first=hit[0]
                for g in range(k):
                    choices=[[(g-p)%k for p in res-set(weights(first,j))] for j in hit[1:]]
                    for rest in product(*choices):
                        f=dict(zip(hit,(0,*rest)))
                        if any((g-f[i]-f[j])%k in weights(i,j) for i,j in combinations(hit[1:],2)):continue
                        if h>self.cut:
                            print("EXTINCTION",self.n,"history",hist+[(hit,g,f,{})],"caps",caps,"labels",a)
                            print("edges",[(i,j,w) for i in range(len(adj)) for j,w in adj[i].items() if i<j])
                            print("P",[(ij,sorted(ps)) for ij,ps in P.items()])
                            return True
                        direct={}
                        for x in terms:
                            if d[x]>self.cut:continue
                            U={(t+f[j])%k for j in hit if j!=x for t in weights(x,j)}
                            bound=k-1-int(max(h,d[x])<=self.cut-2)
                            if len(U)>bound:break
                            if x in hit:direct[x]=[(j-f[x])%k for j in (U if len(U)==bound else res)]
                        else:
                            for bb in product(*(direct[x] for x in kept)):
                                b=dict(zip(kept,bb))
                                if any(len(set(weights(i,j))|{(b[i]+b[j]+f[i]+f[j]-g)%k})>=k
                                       for i,j in combinations(kept,2)):continue
                                A=a+[g]
                                G=[row.copy() for row in adj]+[{}]
                                center=len(a)
                                new={}
                                for i in terms:
                                    x=i
                                    if i in hit:
                                        if i in b and b[i]!=a[i]:
                                            x=len(A)
                                            A.append(b[i])
                                            G.append({i:-b[i]})
                                            G[i][x]=-b[i]
                                        G[center][x]=G[x][center]=f[i]-g
                                    if d[i]<=self.cut:new[x]=d[i]
                                new[center]=h
                                if self.visit(A,G,new,hist+[(hit,g,f,b)]):return True

    def run(self):
        k=self.k
        self.start=max(2,2*k-7)
        for t in range(1,k):
            self.bundle=set(range(k))-{0,t}
            for u in self.bundle:
                for v in self.bundle:
                    if u>v or (u+v)%k not in self.bundle:continue
                    a=[u,v,0]
                    e=-u-v
                    adj=[{1:e,2:0},{0:e,2:0},{0:0,1:0}]
                    if self.visit(a,adj,{0:1,1:1,2:1},[(t,u,v)]):
                        print("case",k,t,u,v,self.n,self.stats)
                        return False
        print("passed",k,self.n,self.stats)
        return True

if __name__=="__main__":
    Tail(*map(int,sys.argv[1:])).run()
