"""Exact controls and witness scoring, no optimizer imports."""
import json
from fractions import Fraction as Q
from itertools import combinations
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent


def evaluate(w,h,m,s,b,points):
    if not (w>0 and h>0 and m>0 and len(points)==15 and len(set(map(tuple,points)))==15):
        raise ValueError('bad dimensions or point count')
    if not all(type(x)==type(y)==int and 0<=x<=w and 0<=y<=h and
               (y-s*x-b)%m==0 for x,y in points):
        raise ValueError('bad grid point')
    p=[(Q(x,w),Q(y,h)) for x,y in points]
    return min(abs(x*(v-j)+u*(j-y)+i*(y-v))/2
               for (x,y),(u,v),(i,j) in combinations(p,3))


def controls():
    p=json.loads((HERE.parent/'evolution/rational.json').read_text())['points']
    assert evaluate(45,33,31,26,0,p)==Q(31,1485)
    assert evaluate(33,45,31,6,0,[(y,x) for x,y in p])==Q(31,1485)
    assert evaluate(14,1,1,0,0,[(x,0) for x in range(15)])==0
    for bad in [p[:-1],p[:-1]+[p[0]],p[:-1]+[[1,1]],p[:-1]+[[62,0]]]:
        try:
            evaluate(45,33,31,26,0,bad)
        except ValueError:
            continue
        raise AssertionError('bad point accepted')


if __name__=='__main__':
    controls()
    print('controls passed')


def verify_hits(lines,k):
    expected=json.loads((HERE.parent/'evolution/rational.json').read_text())['points']
    grids=set()
    for line in lines:
        level,m,s,b,w,h,*coords=map(int,line.split())
        assert level==k and len(coords)==30 and 62*w*h==1485*k*m
        pts=list(zip(coords[::2],coords[1::2]))
        assert evaluate(w,h,m,s,b,pts)==Q(31,1485)
        assert not ({x for x,y in pts if y==0} & {x for x,y in pts if y==h})
        assert not ({y for x,y in pts if x==0} & {y for x,y in pts if x==w})
        dx,dy=gcd(*coords[::2]),gcd(*coords[1::2])
        assert (dx==dy==1)==(k==2)
        assert w%dx==h%dy==0
        norm=[(x//dx,y//dy) for x,y in pts]
        if w//dx<h//dy:
            norm=[(y,x) for x,y in norm]
        assert max(norm)[0]==45 and max(y for x,y in norm)==33
        assert gcd(*(abs((u-x)*(j-y)-(v-y)*(i-x))
                     for (x,y),(u,v),(i,j) in combinations(norm,3)))==31
        assert any(sorted((45-x if flip_x else x,33-y if flip_y else y)
                          for x,y in norm)==sorted(map(tuple,expected))
                   for flip_x in (False,True) for flip_y in (False,True))
        grids.add(tuple(sorted(pts)))
    if k==2:
        assert len(lines)==2
        assert grids=={tuple(sorted((x,33-y if flip else y) for x,y in expected))
                       for flip in (False,True)}
    elif k==4:
        assert len(lines)==6
    else:
        assert not lines


if __name__=='__main__':
    import sys
    if not __debug__:
        raise RuntimeError('run without -O')
    folder=Path(sys.argv[1]) if len(sys.argv)>1 else HERE
    for name,log,last in [('hits','counts',2),('env','log',4)]:
        for k in range(1,last+1):
            lines=(folder/f'{name}{k}.txt').read_text().splitlines()
            counts=(folder/f'{log}{k}.txt').read_text().splitlines()
            assert int(counts[-1].split()[0])==24*k-1
            assert int(counts[-1].split()[-1])==len(lines)
            verify_hits(lines,k)
            print(name,k,len(lines),'witnesses checked')
