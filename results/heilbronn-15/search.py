"""Fixed-seed multi-start search over signed triangle constraints."""
import json
from itertools import combinations
import numpy as np
from scipy.optimize import minimize
from verification.verify import ROOT, SEED, read, score

I,J,K = np.array(list(combinations(range(15),3))).T
rows = np.arange(len(I))


def det(x):
    p=x[:30].reshape(-1,2)
    a,b=p[J]-p[I],p[K]-p[I]
    return a[:,0]*b[:,1]-a[:,1]*b[:,0]


def optimize(p):
    x=np.r_[p.ravel(),0.]
    sign=np.sign(det(x))
    def jac(x):
        y=x[:30].reshape(-1,2)
        out=np.zeros((len(I),31))
        for a,b,c in [(I,J,K),(J,K,I),(K,I,J)]:
            out[rows,2*a]=sign*(y[b,1]-y[c,1])
            out[rows,2*a+1]=sign*(y[c,0]-y[b,0])
        out[:,-1]=-1
        return out
    return minimize(lambda z:-z[-1],x,jac=lambda z:np.r_[np.zeros(30),-1.],
                    bounds=[(0,1)]*31,method='SLSQP',
                    constraints={'type':'ineq','fun':lambda z:sign*det(z)-z[-1],'jac':jac},
                    options={'maxiter':150,'ftol':1e-12})


if __name__ == '__main__':
    rng=np.random.default_rng(20261214)
    base=np.array(read(SEED),dtype=float)
    results=[]
    log=[]
    for i in range(96):
        p=base.copy()
        if i<48:
            # Relocate one or two points, preferring large incident areas.
            for j in rng.choice(15,size=1+i%2,replace=False):
                mask=(I==j)|(J==j)|(K==j)
                trials=rng.random((64,2))
                trials[:16,i%2]=np.arange(16)%2
                def quality(q):
                    p[j]=q
                    return np.min(abs(det(p.ravel())[mask]))
                p[j]=max(trials,key=quality)
        elif i<80:
            p=np.clip(p+rng.normal(0,.085,p.shape),0,1)
        else:
            p=rng.random(p.shape)
        start=np.sign(det(p.ravel()))
        if 0 in start:
            p=.999*p+.001*rng.random(p.shape)
        log.append({"trial":i,"status":"unchanged"})
        if np.array_equal(np.sign(det(p.ravel())),np.sign(det(base.ravel()))):
            continue
        sol=optimize(p)
        log[-1]["status"]="solver failure or sign change"
        pts=sol.x[:30].reshape(-1,2)
        if not sol.success or np.any(np.sign(det(sol.x))!=np.sign(det(p.ravel()))):
            continue
        text=json.dumps({'n':15,'points':pts.tolist()},indent=2)+'\n'
        from fractions import Fraction
        val=min(score(json.loads(text,parse_float=Fraction)['points']))[0]
        log[-1].update(status="verified",score=str(val))
        results.append((val,i,text))
    (ROOT/"runs.json").write_text(json.dumps(log,indent=2)+"\n")
    best,idx,witness=max(results)
    (ROOT/'search-best.json').write_text(witness)
    print('successful changed-label runs',len(results),'best trial',idx,'area',float(best))
