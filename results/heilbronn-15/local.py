"""Refine the published 25 nearly tight triangles by Newton iteration."""
from mpmath import mp
from verification.verify import ROOT, SEED, read, score

def linearize(x, triples):
    rows, values = [], []
    for i,j,k in triples:
        row = [0]*30
        for a,b,c in [(i,j,k),(j,k,i),(k,i,j)]:
            row[2*a] = x[2*b+1]-x[2*c+1]
            row[2*a+1] = x[2*c]-x[2*b]
        det = sum(row[a]*x[a] for a in range(30))/2
        sign = 1 if det > 0 else -1
        rows.append([sign*v/2 for v in row]+[-1])
        values.append(abs(det)/2-x[-1])
    for a,v in enumerate(x[:30]):
        if v in (0,1):
            row = [0]*31
            row[a] = 1-2*v
            rows.append(row)
            values.append(0)
    return mp.matrix(rows),mp.matrix(values)

if __name__ == '__main__':
    mp.dps = 260
    seed = read(SEED)
    ranked = sorted(score(seed))
    triples = [t for v,t in ranked[:25]]
    x = [mp.mpf(v.numerator)/v.denominator for pair in seed for v in pair]+[mp.mpf('0.02121')]
    for _ in range(5):
        jac,res = linearize(x,triples)
        x = list(mp.matrix(x)-mp.lu_solve(jac,res))
    jac,res = linearize(x,triples)
    inv = jac**-1
    print('area',mp.nstr(x[-1],65),'min dual',mp.nstr(min(-inv[30,i] for i in range(31)),10))
    print('min abs dual',mp.nstr(min(abs(inv[30,i]) for i in range(31)),10))
    def dec(v):
        return mp.nstr(v,215, min_fixed=-300)
    pairs = [f'    [{dec(x[i])}, {dec(x[i+1])}]' for i in range(0,30,2)]
    (ROOT/'refined.json').write_text('{"n": 15, "points": [\n'+',\n'.join(pairs)+'\n]}\n')
    # Two nonpositive linear combinations per coordinate bound both signs.
    import json
    scale = 10**14
    multipliers = []
    for i in range(30):
        for sign in (-1,1):
            k = 1+max(sign*inv[i,j]/(-inv[30,j]) for j in range(31))
            weights = [-sign*inv[i,j]-k*inv[30,j] for j in range(31)]
            multipliers.append([int(mp.nint(w*scale)) for w in weights])
    (ROOT/'dual.json').write_text(json.dumps({'scale':scale,'triples':triples,
        'weights':multipliers},indent=1)+'\n')
