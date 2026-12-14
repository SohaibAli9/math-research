"""Integer scoring and order types for 15-point candidates."""
from itertools import combinations
import numpy as np

N = 15
I,J,K = np.array(list(combinations(range(N),3))).T
GRID = 10**15
TRIPLES = list(zip(I.tolist(),J.tolist(),K.tolist()))


def measure(grid):
    """Exact twice-areas in grid units. Use Python integers to avoid overflow."""
    if len(grid)!=N or any(len(row)!=2 or any(type(x)!=int or not 0<=x<=GRID
                                              for x in row) for row in grid):
        raise ValueError('invalid integer grid')
    areas = []
    for i,j,k in TRIPLES:
        a,b = grid[i]
        c,d = grid[j]
        e,f = grid[k]
        areas.append((c-a)*(f-b)-(d-b)*(e-a))
    return min(map(abs,areas)), np.array([a>0 for a in areas])


def canonical(positive):
    """Canonical oriented triple table modulo relabeling and mirror reversal.

    From a hull vertex all rays lie in an open semicircle, so the number
    of other rays clockwise of each gives distinct ranks 0 through 13.
    Try every such anchor in both orientations. Nonzero determinants required.
    """
    s = np.zeros((N,N,N),dtype=np.int8)
    s[I,J,K] = s[J,K,I] = s[K,I,J] = np.where(positive,1,-1)
    s -= s.swapaxes(1,2).copy()
    ranks = (s<0).sum(axis=2)
    np.fill_diagonal(ranks,-1)
    order = ranks.argsort(axis=1)
    order = order[(ranks==N-2).any(axis=1)]
    variants = []
    for o,sign in [(order,1),(np.c_[order[:,0],order[:,:0:-1]],-1)]:
        table = s[o[:,I],o[:,J],o[:,K]]*sign
        variants.extend(map(bytes,np.packbits(table>0,axis=1)))
    return min(variants)
