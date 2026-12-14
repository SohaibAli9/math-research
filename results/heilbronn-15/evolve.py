"""Evolution over distinct realizable order types, with local constraint generation."""
import json
from hashlib import sha256
from fractions import Fraction
import numpy as np
from scipy.optimize import linear_sum_assignment, minimize
from geometry import canonical, measure, GRID, I,J,K,N
from verification.verify import ROOT, SEED, read

SEED_NUMBER = 15122026
BATCH, ROUNDS = 36, 24


def det(p):
    u,v=p[J]-p[I],p[K]-p[I]
    return u[:,0]*v[:,1]-u[:,1]*v[:,0]


def relax(p,positive):
    """Solve a small restriction, adding all violated constraints after each solve."""
    signs=np.where(positive,1.,-1.)
    active=np.argsort(signs*det(p))[:54]
    x=np.r_[p.ravel(),0.]
    obj=np.r_[np.zeros(30),-1.]
    for _ in range(7):
        a,b,c=I[active],J[active],K[active]
        w=signs[active]
        idx=np.arange(len(active))
        def fun(z):
            return w*det(z[:-1].reshape(N,2))[active]-z[-1]
        def jac(z):
            y=z[:-1].reshape(N,2)
            grad=np.zeros((len(w),31))
            for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
                grad[idx,2*i]=w*(y[j,1]-y[k,1])
                grad[idx,2*i+1]=w*(y[k,0]-y[j,0])
            grad[:,-1]=-1
            return grad
        sol=minimize(lambda z:-z[-1],x,jac=lambda z:obj,method='SLSQP',
                     bounds=[(0,1)]*31,constraints={'type':'ineq','fun':fun,'jac':jac},
                     options={'maxiter':55,'ftol':1e-11})
        x=sol.x
        y=x[:-1].reshape(N,2)
        signed=signs*det(y)
        if not np.all(np.isfinite(x)) or np.min(signed[active])<1e-6:
            return None
        missing=np.flatnonzero(signed<x[-1]-1e-9)
        if not len(missing):
            return y
        active=np.union1d(active,missing)
    return None


def mutate(rng,p,q,mode):
    y=p.copy()
    if mode=='cross':
        # Match parents across all eight square symmetries.
        best=np.inf
        for z in (q,q[:,::-1]):
            for flips in [(0,0),(0,1),(1,0),(1,1)]:
                t=np.abs(z-flips)
                cost=((p[:,None]-t)**2).sum(axis=2)
                ii,jj=linear_sum_assignment(cost)
                if cost[ii,jj].sum()<best:
                    best=cost[ii,jj].sum()
                    matched=t[jj]
        y=rng.uniform(.25,.75,(N,1))*(matched-p)+p
    elif mode=='jump':
        # Cross a line defining a small triangle.
        m=rng.choice(np.argsort(abs(det(p)))[:40])
        i,j,k=rng.permutation([I[m],J[m],K[m]])
        edge=p[k]-p[j]
        foot=p[j]+edge*((p[i]-p[j])@edge)/(edge@edge)
        y[i]=foot+rng.uniform(.1,1.3)*(foot-p[i])
    elif mode=='relocate':
        i=rng.integers(N)
        a,b=np.triu_indices(N-1,1)
        z=np.delete(p,i,axis=0)
        edge=z[b]-z[a]
        samples=rng.random((128,2))
        samples[:48,rng.integers(2)]=np.arange(48)%2
        diff=samples[:,None]-z[a]
        quality=np.min(abs(edge[:,0]*diff[:,:,1]-edge[:,1]*diff[:,:,0]),axis=1)
        y[i]=samples[np.argsort(quality)[-rng.integers(1,10)]]
    else:
        y+=rng.normal(0,rng.uniform(.025,.11),y.shape)
    return np.clip(y,0,1)


def run():
    rng=np.random.default_rng(SEED_NUMBER)
    base=np.array(read(SEED),float)
    forbidden=canonical(det(base)>0)
    seen={forbidden}
    pool=[]
    log=[]
    archive=[]
    def add(y,mode,generation):
        grid=np.rint(y*GRID).astype(np.int64).tolist()
        area,pos=measure(grid)
        if not area:
            return
        key=canonical(pos)
        if key in seen:
            return
        seen.add(key)
        solved=relax(y,pos)
        candidates=[(area,grid)]
        if solved is not None:
            g=np.rint(solved*GRID).astype(np.int64).tolist()
            score,actual=measure(g)
            if score and np.array_equal(pos,actual):
                candidates.append((score,g))
        score,g=max(candidates)
        entry=(score,len(log),g)
        pool.append(entry)
        archive.append(g)
        log.append([generation,mode,sha256(key).hexdigest(),str(score)])
    sixteen=np.array(json.loads((ROOT/'inputs/config_n16.json').read_text())['points'])
    for i in range(16):
        add(np.delete(sixteen,i,axis=0),'deletion',0)
    add(np.array(read(ROOT/'search-best.json'),float),'previous',0)
    for _ in range(12):
        add(rng.random((N,2)),'random',0)
    for gen in range(1,ROUNDS+1):
        pool.sort(reverse=True)
        parents=[np.array(g)/GRID for _,_,g in pool[:20]]+[base]
        count=len(log)
        for trial in range(15*BATCH):
            p=parents[int(rng.random()**2*len(parents))]
            q=parents[rng.integers(len(parents))]
            mode=rng.choice(['cross','jump','relocate','jitter'],p=[.25,.25,.35,.15])
            add(mutate(rng,p,q,mode),str(mode),gen)
            if len(log)>=count+BATCH:
                break
        print(gen,len(log),max(pool)[0]/(2*GRID**2),flush=True)
    # Try individual orientation flips on the reference and the leading cells.
    anchors=[base]+[np.array(g)/GRID for _,_,g in sorted(pool,reverse=True)[:6]]
    for parent in anchors:
        initial=det(parent)>0
        for m in np.argsort(abs(det(parent)))[:32]:
            flipped=initial.copy()
            flipped[m]=not flipped[m]
            trial=relax(parent,flipped)
            if trial is not None and np.array_equal(det(trial)>0,flipped):
                add(trial,'flip',ROUNDS+1)
    score,idx,g=max(pool)
    folder=ROOT/'evolution'
    folder.mkdir(exist_ok=True)
    (folder/'campaign.json').write_text(json.dumps(dict(seed=SEED_NUMBER,grid=GRID,
        best=idx,columns=['generation','operator','order_sha256','min_abs_determinant'],
        rows=log),separators=(',',':')).replace('],[','],\n[')+'\n')
    (folder/'grids.jsonl').write_text(''.join(json.dumps(a,separators=(',',':'))+'\n' for a in archive))
    snapped=[[round(Fraction(x*den,GRID)) for x,den in zip(pair,(45,33))] for pair in g]
    if all(abs(Fraction(x,GRID)-Fraction(z,den)) < Fraction(1,10**9)
           for a,b in zip(g,snapped) for x,z,den in zip(a,b,(45,33))):
        (folder/'rational.json').write_text(json.dumps(dict(width=45,height=33,points=snapped))+'\n')
    print('final',len(log),idx,log[idx])
    coords=[f'    [{x//GRID}.{x%GRID:015d}, {y//GRID}.{y%GRID:015d}]' for x,y in g]
    (folder/'best.json').write_text('{"n":15,"points":[\n'+',\n'.join(coords)+'\n]}\n')


if __name__=='__main__':
    run()
