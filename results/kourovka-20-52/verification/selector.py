#!/usr/bin/env python3
"""Build the literal linear matrices in LARGE.md and independently recount ranks."""
from itertools import product
from pathlib import Path
import subprocess
import sys

from check_matrices import rank
from construct import Shape, construct, construct_defect
from verify import require


def interpolate(shape, values):
    domains = [range(d) for d, w in shape.coords] + [range(2), range(2)]
    result = {}
    for inputs in product(*domains):
        x,u,v = inputs[:-2],inputs[-2],inputs[-1]
        digit = values.get(x,(0,0,0,0))[2*u+v]
        guard = (1+u)*(1+v)
        for t,(d,_) in zip(x,shape.coords):
            if d==2:
                guard *= 1+t
        result[inputs] = -(digit+1)*guard % 3
    for j, domain in enumerate(domains):
        for x in list(result):
            if x[j] != 0:
                continue
            keys = [x[:j]+(v,)+x[j+1:] for v in domain]
            f = [result[k] for k in keys]
            if len(f) == 2:
                result[keys[1]] = (f[1]-f[0])%3
            else:
                result[keys[1]] = (f[2]-f[1])%3
                result[keys[2]] = (-sum(f))%3
    return result


def selector_coeffs(shape, table):
    """Output one coefficient matrix per variable, ordered x, u, v, w, c, y."""
    u,v,w,c,y = range(len(shape.coords), len(shape.coords)+5)
    edges = []
    order = 0

    def new():
        nonlocal order
        index = order
        order += 1
        return index

    def edge(a, b, *terms):
        edges.extend((a, b, j, coefficient) for j, coefficient in terms)

    def monomials(part, offset, extra, backwards):
        vertices = {}
        parents = shape.parents[int(backwards)]
        for ex in product(*(range(d) for d, weight in part), range(2)):
            z = vertices[ex] = new()
            if any(ex):
                i = (max(i for i, a in enumerate(ex) if a) if parents is None
                     else int(parents[len(vertices)-2]))
                require(ex[i] >= 1)
                parent = vertices[ex[:i]+(ex[i]-1,)+ex[i+1:]]
                a, b = (z, parent) if backwards else (parent, z)
                edge(a, b, (offset+i if i < len(part) else extra, 1))
        return vertices

    source,pre = new(),new()
    l = len(shape.left)
    left = monomials(shape.left, 0, u, False)
    right = monomials(shape.right, l, v, True)
    root = left[(0,)*(l+1)]
    sink = right[(0,)*(len(shape.right)+1)]
    edge(source, sink, (c,1))
    edge(source, root, (y,2))
    edge(source, pre, (c,-1))
    edge(pre, root, (c,1))
    a,b,p,q = [new() for _ in range(4)]
    for ex,node in left.items():
        if all(d==2 or e==0 for e,(d,_) in zip(ex,shape.left)):
            edge(node,a,(c,1))
    for ex,node in right.items():
        if all(d==2 or e==0 for e,(d,_) in zip(ex,shape.right)):
            edge(b,node,(c,1))
    edge(a,b,(y,1))
    edge(a,p,(y,1),(v,-1))
    edge(p,q,(w,1))
    edge(q,b,(w,-1))
    for ex, val in interpolate(shape, table).items():
        if val:
            edge(left[ex[:l]+(ex[-2],)], right[ex[l:-2]+(ex[-1],)], (y,val))

    n = order-1+shape.pad
    require(n == shape.overhead)
    mat = [[[0]*n for _ in range(n)] for _ in range(y+1)]
    def row(i):
        require(i != sink)
        return i-(i>sink)
    for i in range(order):
        if i not in (sink,source):
            mat[y][row(i)][i-1] = 1
    for a,b,j,beta in edges:
        require(b != source)
        mat[j][row(a)][b-1] = (mat[j][row(a)][b-1]-beta)%3
    for i in range(n-shape.pad,n):
        mat[y][i][i] = 1
    return mat


def direct(shape, vals):
    coeffs = selector_coeffs(shape, vals)
    n = shape.overhead
    for inputs in product(range(3), repeat=len(shape.coords)+3):
        x, (u,v,w) = inputs[:-3], inputs[-3:]
        grid = all(a < d for a,(d,_) in zip(x, shape.coords))
        expected = 1
        if grid and u!=2 and (v==1 or (v==0 and w==0)):
            expected = vals.get(x,(0,0,0,0))[2*u+v]
        actual = 0
        for c in range(3):
            matrix = [[0]*n for _ in range(n)]
            for scalar, mat in zip(inputs+(c,1), coeffs):
                if not scalar:
                    continue
                for i, row in enumerate(mat):
                    for j, a in enumerate(row):
                        matrix[i][j] += scalar*a
            nu = n-rank(matrix)
            require(nu in (0,1))
            actual += nu
        require(actual==expected, (inputs, actual, expected))
    print('PASS literal selector check', shape.coords)


def recount(binary, target, defect=False, params=None, quiet=False):
    if params is None:
        params = construct_defect(target) if defect else construct(target)
    mat = selector_coeffs(params.shape, params.table())
    n = params.shape.overhead
    require(n <= 64)
    words = [n, len(params.shape.coords), len(mat)]
    for d, w in params.shape.coords:
        words += [d, w]
    words.extend(x for m in mat for row in m for x in row)
    data = ' '.join(map(str, words))
    out = subprocess.check_output([binary], text=True, input=data)
    hist = [list(map(int, row.split())) for row in out.splitlines()]
    require(len(hist) == 2 and all(len(row) == params.shape.size+1 for row in hist))
    total = sum(map(sum, hist))
    require(total == 3**len(mat))
    k0,k1 = [sum(a*9**i for i,a in enumerate(row)) for row in hist]
    counted = (params.s+8)*k0+params.s*k1
    require((params.order()-counted if defect else counted) == target,
            (target,params.order(),counted))
    if not quiet:
        print('PASS all', total, 'parameter assignments, size', params.shape.size,
              'defect' if defect else 'class count', 'target bits', target.bit_length(), 'residue', target % 16)
    return total


if __name__ == '__main__':
    direct(Shape(((2,1),), ((3,1),)), {(0,1):(2,1,1,2), (1,2):(1,2,2,2), (1,0):(0,0,0,1)})
    binary = str(Path(sys.argv[1]).resolve())
    for t in (9**144,9**144+14,9**165,9**166,9**185,9**249,9**307-2):
        recount(binary,t)
    for D in (9**199+7,2**631,2**818):
        recount(binary,D,defect=True)
