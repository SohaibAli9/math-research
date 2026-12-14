"""Check 60 supporting inequalities independently with integers only."""
from math import lcm
from verify import Q, ROOT, json, read, score


def require(ok):
    if not ok:
        raise ValueError("invalid supporting inequality certificate")


def prove(points, cert):
    values = dict((t,a) for a,t in score(points))
    minimum = min(values.values())
    require(minimum > Q(1,50))
    triples = [tuple(row) for row in cert['triples']]
    spread = max(values[t] for t in triples) - minimum
    scale = cert['scale']
    require(type(scale) is int and scale > 0 and len(cert['weights']) == 60)
    den = lcm(*(x.denominator for pair in points for x in pair))
    p = [int(x*den) for pair in points for x in pair]

    def twice(t, v):
        i,j,k = (2*a for a in t)
        return sum(v[a]*v[b+1]-v[b]*v[a+1] for a,b in [(i,j),(j,k),(k,i)])

    gradients = []
    for t in triples:
        # Exact forward differences since the determinant is affine in each entry.
        area = twice(t,p)
        require(Q(abs(area),2*den*den) == values[t])
        row = []
        for j in range(30):
            shifted = p.copy()
            shifted[j] += 1
            row.append((1 if area>0 else -1)*(twice(t,shifted)-area))
        gradients.append(row)
    for i,x in enumerate(p):
        if x in (0,den):
            row = [0]*30
            row[i] = 2*den if x == 0 else -2*den
            gradients.append(row)

    divisor = 2*den*scale
    for i,w in enumerate(cert['weights']):
        require(len(w)==len(gradients) and all(type(z) is int and z>=0 for z in w))
        require(sum(w) <= 10000*scale)
        combined = [sum(a*b for a,b in zip(w,col)) for col in zip(*gradients)]
        combined[i//2] += (-1 if i%2==0 else 1)*divisor
        require(4*sum(map(abs,combined)) <= divisor)
    require(spread < Q(1,10**214))
    return minimum,spread


if __name__ == '__main__':
    a,e = prove(read(ROOT/'refined.json'),json.loads((ROOT/'dual.json').read_text()))
    print('60 inequalities verified, contact spread',float(e))
