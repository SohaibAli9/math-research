"""Inspect one open symbolic family and its immediate continuations."""
from collections import Counter
import symbolic as sy


class Test(sy.Symbolic):
    def __init__(self):
        super().__init__(3, 0, 3, 4)
        self.results = Counter()
        self.displays=set()

    def scan(self,rows,neq,H,used,terms,history):
        if not history:
            super().scan(rows,neq,H,used,terms,history)
            return
        s=tuple(sorted(t for x,t in terms))
        key=(s,len(H),used-len(rows),len(neq))
        self.results[key]+=1
        if key in self.displays:return
        self.displays.add(key)
        def fmt(f):
            return tuple((self.dim-1-i,x) for i,x in enumerate(sy.rem(f,rows)) if x)
        T=tuple(x for x,t in terms)
        P=sy.weights(H,T,rows)
        print("hit",history[-1][1:],"key",key, "pivots",tuple(r[i] for i,r in rows),
              "neq",sorted(fmt(s) for s in neq),"p", {p: sorted(map(fmt,r)) for p,r in P.items()},flush=True)

    def test(self):
        labels=[-1,0,0,0,0,1,1,0]
        rows=[(0,1,1),(0,2,1),(1,2,0),(0,4,0),(1,5,-1),(2,6,-1),
              (3,4,0),(3,5,-1),(3,6,-1),(7,4,0),(7,5,-1),(7,6,-1),(3,7,-1)]
        x=sy.vars_at(self.dim,0,1)[0]
        H=[(sy.mul(x,a),{}) for a in labels]
        for i,j,e in rows:H[i][1][j]=H[j][1][i]=sy.mul(x,e)
        terms=tuple((i,4) for i in [3,4,5,6,7])
        self.scan((),frozenset(sy.mul(x,-z) for z in range(1,4)),H,1,terms,[])
        print(self.stats,self.results)


if __name__=="__main__":
    Test().test()
