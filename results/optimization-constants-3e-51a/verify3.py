"""Finite exact comparison for C3e. Python 3 standard library only."""
from fractions import Fraction as F

P = 10**48
S = set(range(401)) - {1, 2, 3, 6, 7, 11}
R = F('1.2725583638973314')
OLD = F('1.2725583638973312')

def check(ok):
    if not ok:
        raise ArithmeticError('failed certificate')

def exp_table(x, up):
    # Alternating Taylor enclosure for exp(-x), then directed integer powers.
    check(0 < x < 1)
    term = total = F(1)
    for k in range(1, 41 if up else 40):
        term *= -x/k
        total += term
    def div(a, b):
        return -(-a//b) if up else a//b
    base = div(P*total.numerator, total.denominator)
    out = [P]
    for _ in range(400):
        out.append(div(out[-1]*base, P))
    return out

def logbounds(x):
    # Range reduction, then twice the atanh series with geometric remainder.
    def series(y):
        z = (y-1)/(y+1)
        check(0 <= z <= F(1,3))
        m = 32
        lo = 2*sum(z**i/i for i in range(1,2*m,2))
        return lo, lo + 2*z**(2*m+1)/(1-z*z)
    k = 0
    while x >= 2:
        x /= 2
        k += 1
    a,b = series(x)
    c,d = series(F(2))
    return a+k*c, b+k*d

def labels(old, diff, a, b):
    # Each entry records two coordinates of the total cost, before weighting.
    out = {}
    if diff:
        X = range(-184,185) if old else range(-200,201)
        w = {}
        for i in X:
            j = min(j for j in range(13) if j in S and abs(i)+j in S)
            check(abs(i)+j <= 200)
            w[i] = abs(i)+2*j
    else:
        X = S
        w = {i:i for i in X}
        if old:
            half = {i:min(max(j,i-j) for j in S if i-j in S) for i in X}
    for i in X:
        for j in X:
            n = 71*i + 72*j
            if old:
                if diff and abs(n) > 13104:
                    continue
                if not diff and 71*half[i]+72*half[j] > 13104:
                    continue
            cost = a*w[i]+b*w[j]
            if n not in out or cost < out[n][0]:
                out[n] = cost,w[i],w[j]
    return out

def partition(table, a, b, up):
    x,y = exp_table(a,up),exp_table(b,up)
    return {n:x[i]*y[j] for n,(_,i,j) in table.items()}

def types(N, labels, mass, diff):
    # Symmetric pairs for differences, even counts for nonzero sum labels.
    M = sum(mass.values())
    check(min(mass.values()) > 0)
    check(mass[0] == P**2 and 1 < F(M,P**2) < 32)
    counts = {}
    for d,w in mass.items():
        if diff:
            check(w == mass[-d])
            counts[d] = N*w//M
        else:
            counts[d] = 2*(N*w//(2*M))
    counts[0] += N-sum(counts.values())
    cost = sum(labels[d][0]*v for d,v in counts.items())
    check(cost%2 == 0 and counts[0]*P**2 > 0)
    k = len(labels)
    check(counts[0]*M <= N*P**2+2*k*M)
    # Zero-label rounding loss <= 64k/N; type loss <= 100k/N.
    check(N+1 < 2**100)
    print("labels, positive counts, n0, half cost",k,sum(v>0 for v in counts.values()),counts[0],cost//2)
    return cost//2, F(164*k,N)

def new():
    a,b = 16081466450610438,16088727277398987
    unit,N = F(1,10**17),10**30
    d,s = labels(False,True,a,b),labels(False,False,a,b)
    check(2*(71+72)*200+1 == 57201 and max(map(abs,d)) < 57201//2+1)
    dm = partition(d,a*unit*R,b*unit*R,False)
    sm = partition(s,a*unit,b*unit,True)
    L,loss = types(N,d,dm,True)
    check(L == 122940603052782312010573486150015532681918837241)
    D,Z = F(sum(dm.values()),P**2),F(sum(sm.values()),P**2)
    gap = logbounds(D)[0]-R*logbounds(Z)[1]-loss
    print("new sum labels, L",len(s),L)
    check(gap > F(12,10**17))
    print("new log gap per site > 1.2e-16")

def old():
    a,b = 2215,2216
    unit = F('.00007260256000625444309008149')
    N,L = 10**24,16933370200635035117298054925
    d,s = labels(True,True,a,b),labels(True,False,a,b)
    dm = partition(d,a*unit*OLD,b*unit*OLD,True)
    sm = partition(s,a*unit,b*unit,False)
    H,loss = types(N,s,sm,False)
    check(H <= L)
    D,Z = F(sum(dm.values()),P**2),F(sum(sm.values()),P**2)
    gap = OLD*(logbounds(Z)[0]-loss-2*unit*(L-H)/N)-logbounds(D)[1]
    print("old relaxed diff labels, unused cost",len(d),L-H)
    check(gap > F(5,10**16))
    print("old log gap per site > 5e-16")

if __name__ == '__main__':
    new()
    old()
    check(R-OLD == F(2,10**16))
    print('previous set ratio <',OLD,'<',R,'< C3e')
