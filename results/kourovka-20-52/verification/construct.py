#!/usr/bin/env python3
"""Compact witnesses for LARGE.md. Pure integer arithmetic over the integers and F3."""
from dataclasses import dataclass
from itertools import product
from math import gcd, isqrt, prod

from verify import exact, require

CUTOFF = 144
DEFECT_CUTOFF = 199


@dataclass(frozen=True)
class Shape:
    # Each entry gives the radix (2 or 3) and exponent weight of a coordinate.
    left: tuple
    right: tuple
    pad: int = 0
    parents: tuple = (None, None)

    @property
    def coords(self):
        return self.left+self.right

    @property
    def span(self):
        return sum((d-1)*w for d, w in self.coords)

    @property
    def overhead(self):
        return 2*sum(prod(d for d, w in part) for part in (self.left, self.right))+5+self.pad

    @property
    def size(self):
        return self.overhead+sum((1 if d == 2 else 3)*w for d, w in self.coords)

    def digits(self, j):
        values = [0]*len(self.coords)
        for i in sorted(range(len(values)), key=lambda a: (self.coords[a][1], a), reverse=True):
            d, w = self.coords[i]
            digit = min(j//w, d-1)
            j -= digit*w
            values[i] = (1-digit) if d == 2 else (digit-1) % 3
        require(j == 0)
        return tuple(values)


def split(coords):
    groups = [[], []]
    widths = [1, 1]
    for d, w in coords:
        i = int(widths[0] > widths[1])
        groups[i].append((d, w))
        widths[i] *= d
    return Shape(*(tuple(part) for part in groups))


def floor_log9(t):
    lo, hi = 0, t.bit_length()
    while hi-lo > 1:
        mid = (hi+lo)//2
        if 9**mid <= t:
            lo = mid
        else:
            hi = mid
    return lo


def shape_for(b, r, L, pad=0):
    T = 3**r
    require(2**(b-1)*T <= L < 2**b*T)
    tri = [(3,3**i) for i in range(r)]
    binary = [(2,T*2**i) for i in range(b-1)]+[(2,L-2**(b-1)*T+1)]
    if (b,r) in ((3,2),(5,1)):
        return Shape(tuple(binary[:3]),tuple(tri+binary[3:]),pad)
    result = split(tri+binary)
    return Shape(result.left,result.right,pad)


def interval(b, r=0, pad=0, defect=False):
    largest = 2**b*3**r-1
    shape = shape_for(b,r,largest,pad)
    E = shape.size-largest
    if defect:
        alpha, beta = (8*E+7*(b+r+7)+5)//6+2, (b+r+7)//2
    else:
        alpha, beta = (4*E+2)//3+3, 0
    smallest = max(2**(b-1)*3**r, alpha-beta+1)
    require(smallest <= largest)
    return smallest, largest, E, alpha, beta, smallest+E+alpha, 2*largest+E+beta-1


def dimensions(N, defect=False):
    if N < (DEFECT_CUTOFF if defect else CUTOFF):
        raise ValueError('outside the guaranteed range')
    if N >= 40000 and not defect:
        L = 3*N//5
        T = 1
        r = 0
        while 24*T <= L:
            T *= 3
            r += 1
        b = (L//T).bit_length()
        shape = shape_for(b,r,L)
        E = shape.size-L
        alpha, beta = (4*E+2)//3+3, 0
    else:
        choices = [] if defect else [(6,0,i) for i in range(4)]+[(3,2,0)]
        choices.append((5,1,0))
        b = 7
        while True:
            if choices:
                n,r,pad = choices.pop(0)
            else:
                n,r,pad = b,0,0
                b += 1
            low,high,E,alpha,beta,a,z = interval(n,r,pad,defect)
            if a <= N <= z:
                L = min(high, N-E-alpha)
                require(L >= low)
                shape = shape_for(n,r,L,pad)
                break
    require(all(w > 0 for d, w in shape.coords))
    require(L == shape.span and shape.size == L+E and
            shape.size+alpha <= N < shape.size+L+beta)
    return shape


def parent_masks(part, parents=None):
    labels = list(product(*(range(d) for d in part)))
    index = {x: j for j, x in enumerate(labels)}
    out = [0]*len(part)
    require(parents is None or len(parents) == len(labels)-1)
    used = set()
    for pos,x in enumerate(labels[1:]):
        j = max(i for i, e in enumerate(x) if e) if parents is None else int(parents[pos])
        require(0 <= j < len(x) and x[j] > 0)
        parent = list(x)
        parent[j] -= 1
        used.add(tuple(parent))
        out[j] |= 1 << index[tuple(parent)]
    require(any(x not in used and all(d==2 or e==0 for e,d in zip(x,part))
                for x in labels), 'no binary-only leaf')
    return out


def base_counts(shape):
    # The unprogrammed table prescribes two zero digits on every grid point.
    # At y=0 the active tree rows depend only on the support of the input.
    current = 1
    fixed_u = 1
    unused = shape.size
    for side, part in enumerate((shape.left, shape.right)):
        radices = tuple(d for d, w in part)+(2,)  # additional u or v
        masks = parent_masks(radices,shape.parents[side])
        weights = [w if d==2 else 3*w for d,w in part]+[side]
        amount = prod(radices)+sum(w for w in weights[:-1])
        unused -= amount
        result = fixed = 0
        for support in range(1 << len(radices)):
            active = degree = 0
            for i, w in enumerate(weights):
                if support >> i & 1:
                    active |= masks[i]
                    degree += w
            x = 2**support.bit_count()*9**(amount-degree-active.bit_count())
            result += x
            if side or not (support >> len(part)):
                fixed += x
        current *= result
        fixed_u *= fixed
    require(unused == 5+shape.pad)
    mult = 9**shape.pad*(9**4+2)*(9**2+2)
    a0, b0 = exact(current*mult,9), exact(fixed_u*mult,9)
    all_x = prod(9**w+2 if d==2 else 1+9**w+9**(2*w) for d,w in shape.coords)
    grid_x = prod(9**w+1 if d==2 else 1+9**w+9**(2*w) for d,w in shape.coords)
    return a0+2*(297*all_x-64*grid_x), b0+2*(99*all_x-32*grid_x)


@dataclass(frozen=True)
class Witness:
    shape: Shape
    U: int
    V: int
    i: int
    j: int

    @property
    def s(self):
        return self.U**2+3*self.V**2

    def class_count(self):
        a,b = base_counts(self.shape)
        return self.s*a+8*b+16*((self.s+8)*self.i+self.s*self.j)

    def order(self):
        return 9*self.s * 3**(2*self.shape.size+len(self.shape.coords)+5)

    def table(self):
        # Four base-three digits per grid point, before interpolation.
        rows = {}
        powers = [self.i, self.j]
        for k in range(self.shape.span+1):
            x = self.shape.digits(k)
            digits = []
            for sector in range(2):
                powers[sector], digit = divmod(powers[sector], 9)
                digits.extend((digit%3,digit//3))
            require(x not in rows)
            rows[x] = tuple(digits)
        require(not any(powers))
        return rows


def residues(r):
    pairs = [(x,y) for x in range(24) for y in range(8)
             if x%3 and (x*x+3*y*y-r)%16 == 0]
    return {x for x,y in pairs}, {y for x,y in pairs}


def round_down(n, classes, modulus):
    return max(n-(n-a)%modulus for a in classes)


def construct(t):
    require(t % 2 == 1 and t >= 9**CUTOFF)
    shape = dimensions(floor_log9(t))
    A,B = base_counts(shape)
    require(9**shape.size <= A <= 3*9**shape.size and 0 < B <= A and A % 2)
    xs,ys = residues((t-8*B)*pow(A,-1,16)%16)
    z = t-8*B
    floor_x = (z*A**2-32*z**2)//(A**3)
    x = round_down(isqrt(floor_x)-1,xs,24)
    y = round_down(isqrt((floor_x-x*x)//3),ys,8)
    s = x*x+3*y*y
    require(y >= 0 and 1 < s <= floor_x and gcd(s, 6)==1)
    D = exact(t-s*A-8*B, 16)
    i = D*pow(8, -1, s) % s
    j = exact(D-(s+8)*i, s)
    require(0 <= min(i,j) and max(i,j) < 9**(shape.span+1))
    out = Witness(shape, x, y, i, j)
    require(out.class_count() == t and out.order()%16 == t%16)
    return out


def construct_defect(delta):
    require(delta % 16 == 0 and delta >= 9**DEFECT_CUTOFF)
    shape = dimensions(floor_log9(delta), True)
    a,b = base_counts(shape)
    T = 3**(len(shape.coords)+7)*9**shape.size-a
    z = delta+8*b
    num, den = z*T**2+32*z**2, T**3
    x = isqrt(num//den)
    x -= (x-1)%6
    residue = num-den*x*x
    v = isqrt(residue//(12*den))
    if 12*v*v*den < residue:
        v += 1
    y = 2*v
    s = x*x+3*y*y
    require(s*den >= num and s>1 and gcd(s, 6) == 1)
    D = exact(s*T-z, 16)
    i = D*pow(8, -1, s) % s
    j = exact(D-(s+8)*i, s)
    require(0 <= min(i,j) and max(i,j) < 9**(shape.span+1))
    result = Witness(shape, x, y, i, j)
    require(result.order()-result.class_count() == delta)
    return result


if __name__ == '__main__':
    example = construct(9**CUTOFF)
    print(example)
    print('PASS explicit parameters for 9^144, table entries', len(example.table()))
    other = construct_defect(2**631)
    print('PASS explicit parameters for D=2^631, table entries', len(other.table()))
