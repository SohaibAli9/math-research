from double import *
class Probe(Transfer):
 def __init__(self):
    self.open=[fork(1,1)]
    self.close=[join(1,1)]
    self.perm={p:[1 << pack(w[i]for i in p)for w in FOUR]for p in permutations(range(4))}
    self.small=[[table[i%36]<<(i//36*36) for i in range(1296)]for table in (Heawood().relation(set()),double_block(1,1))]
    # only T on the 8-cycle
    self.cycles=cycle_tables()[:1]
    self.cycle_image=lru_cache(maxsize=16384)(self.cycle_image)
    self.extend=lru_cache(maxsize=4096)(self.extend)
    self.finish=lru_cache(maxsize=4096)(self.finish)
 def attempt(self,b,p,charge):
    # v deleted. b are the exterior labels. p are allowed port sets.
    start=sum(1<<j for j,(a,d)in enumerate(TWO) if PAIRS[a][0]==b[0] and PAIRS[a][1]in p[0] and PAIRS[d][0]==b[1] and PAIRS[d][1] in p[1])
    end=sum(1<<j for j,(a,d) in enumerate(TWO) if PAIRS[a][1]==PAIRS[d][1] and PAIRS[a][1]in p[2] and b[2]!=PAIRS[a][1] and len({PAIRS[a][0],PAIRS[d][0],b[2]})==2)
    opened=apply(self.open[0],start)
    initial=(VERTEX,VERTEX,charge)
    frontier={}
    why={}
    for k,v in self.extend(initial,opened):
        frontier.setdefault(k,set()).add(v);why[k,v]=[(k,v.bit_count())]
    seen=set();loops=0;bad=0;tnum=0
    while True:
        frontier={k:minimal(vals)for k,vals in frontier.items()}
        new={(k,v)for k,vals in frontier.items() for v in vals}-seen
        if not new:break
        seen.update(new)
        loops+=1
        for k,z in new:
            if k[2]!=charge:
                for t in self.finish(k,z):
                    tnum+=1
                    if not(t&end):
                        bad+=1
                        if bad<=2:print('bad',why[k,z],t.bit_count(),flush=True)
            for next_kind,t in self.extend(k,z):
                frontier.setdefault(next_kind,set()).add(t)
                why.setdefault((next_kind,t),why[k,z]+[(next_kind,t.bit_count())])
    print('summary',charge,b,p,'states',len(seen),'rounds',loops,'terminal',tnum,'bad',bad,flush=True)
if __name__=='__main__':
 p=Probe()
 for b in [(0,0,1),(0,1,0)]:
    for s in [0,1]:
        p.attempt(b,[(2,)]*3,bool(s))
