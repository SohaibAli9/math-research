"""Replay the archived geometries without running an optimizer."""
from collections import Counter
from hashlib import sha256
import json
from itertools import combinations
import numpy as np
from geometry import measure, canonical, GRID
from verification.verify import ROOT, Q, read, score

OUT = ROOT/'evolution'


def require(ok, label):
    if not ok:
        raise ValueError(label)


def checked(grid):
    value, signs = measure(grid)
    require(value>0,'degenerate')
    return value,sha256(canonical(signs)).hexdigest()


def exact(grid):
    return min(score([[Q(z,GRID) for z in pair] for pair in grid]))[0]


def check():
    log=json.loads((OUT/'campaign.json').read_text())
    grids=list(map(json.loads,(OUT/'grids.jsonl').read_text().splitlines()))
    require(log['grid']==GRID,'grid')
    reference=[[Q(z) for z in line.split()] for line in (ROOT/'inputs/points.txt').read_text().splitlines()
               if line.strip() and not line.startswith('#')]
    ref_area=min(score(reference))[0]
    ref_grid=[[round(z*GRID) for z in pair] for pair in reference]
    seen={checked(ref_grid)[1]}
    best={}
    counts=Counter()
    for i,((generation,method,digest,value),grid) in enumerate(zip(log['rows'],grids,strict=True)):
        v,key=checked(grid)
        require(key==digest and int(value)==v and key not in seen, f'row {i}')
        seen.add(key)
        counts[method]+=1
        best[method]=max(best.get(method,(0,-1)), (v,i))
    for method,(v,i) in best.items():
        require(exact(grids[i])==Q(v,2*GRID**2),method)
        print(method,counts[method],i,float(exact(grids[i])))
    value,idx=max(best.values())
    require(idx==log['best'],'winner')
    winner=read(OUT/'best.json')
    require(winner==[[Q(z,GRID) for z in a] for a in grids[idx]],'winner coordinates')
    data=json.loads((OUT/'rational.json').read_text())
    w,h=data['width'],data['height']
    pts=[[Q(x,w),Q(y,h)] for x,y in data['points']]
    require(all(abs(a-b)<Q(1,10**9) for p,q in zip(pts,winner) for a,b in zip(p,q)),'snap')
    areas=Counter(a for a,t in score(pts))
    require(min(areas)==Q(31,1485) and min(areas)<ref_area,'rational score')
    require(checked(data['points'])[1]==log['rows'][idx][2],'rational order')
    print(len(grids),'distinct types, rational area',min(areas),'tight',areas[min(areas)])

    require((w,h)==(45,33) and all((y-26*x)%31==0 for x,y in data['points']),
            'modular grid')
    tight = [t for a,t in score(pts) if a==min(areas)]
    require(len(tight)==54,'contact count')
    def hits(indices):
        return all(not indices.isdisjoint(t) for t in tight)
    require(not any(hits(set(c)) for c in combinations(range(15),6)), 'six-point cover')
    require(hits({4,5,6,9,10,11,12}), 'seven-point cover')
    print('All 5005 six-point sets miss a minimum triangle. Seven suffice to hit all.')

    rng=np.random.default_rng(42)
    for grid in grids[:100]:
        x=np.array(grid,dtype=np.int64)
        for i in range(8):
            y=x[rng.permutation(15),::(1 if i<4 else -1)]
            y=np.abs(y-np.array([i%2,i//2%2])*GRID)
            require(checked(y.tolist())==checked(grid),'symmetry')
    print('800 permutation and symmetry checks passed')


if __name__=='__main__':
    check()
