#!/usr/bin/env python3
"""Check additional deficiency certificates, including the actual finite complements.

No GAP or database lookup is used. Each group is built recursively by a cyclic
extension, checking the automorphism and the power relation at every step.
"""
from array import array
from itertools import product
from math import gcd, isqrt, prod
import json
from pathlib import Path

from verify import exact, require


def normal_forms(orders):
    return product(*(range(d) for d in orders))


def index(word, orders):
    require(len(word)==len(orders))
    value=0
    for v,d in zip(word,orders):
        require(0 <= v < d)
        value=value*d+v
    return value


def build(orders, powers, images):
    """Elements are x^i n with n in the smaller group. alpha(n)=x^-1 n x."""
    require(len(orders)==len(powers)==len(images))
    require(prod(orders)<=2187 and all(p>1 and p%2 for p in orders))
    table = [array('H',[0])]
    gens = []
    for pos in reversed(range(len(orders))):
        tail = orders[pos+1:]
        n = len(table)
        p = orders[pos]
        a = index(powers[pos], tail)
        hom = [index(v, tail) for v in images[pos]]
        require(len(hom)==len(gens))
        alpha = []
        for exps in normal_forms(tail):
            t=0
            for b, power in zip(hom, exps):
                for _ in range(power):
                    t = table[t][b]
            alpha.append(t)
        require(len(set(alpha))==n and alpha[0]==0 and alpha[a]==a)
        require([alpha[g] for g in gens]==hom)
        # Right multiplication by the displayed generators reaches all n elements.
        # Equivariance on those edges suffices for multiplicativity.
        for i in range(n):
            for g,b in zip(gens,hom):
                require(alpha[table[i][g]]==table[alpha[i]][b])
        shifts=[list(range(n))]
        for _ in range(p):
            shifts.append([alpha[t] for t in shifts[-1]])
        require(all(table[a][shifts[p][i]]==table[i][a] for i in range(n)))
        # Cache x^k times a complete row of the previous table.
        chunks=[[array('H',(k*n+b for b in row)) for row in table] for k in range(p)]
        extended=[]
        for i in range(p):
            for z in range(n):
                row=array('H')
                for j in range(p):
                    carry,k=divmod(i+j,p)
                    d=shifts[j][z]
                    if carry:
                        d=table[a][d]
                    row.extend(chunks[k][d])
                extended.append(row)
        table=extended
        gens=[n]+gens
    require(len(table)==prod(orders))
    return table,gens


def check_profile(data, histograms):
    signature, database_index, orders, powers, images, maps = data
    table, gens = build(orders,powers,images)
    n=len(table)
    def classes(S):
        return exact(sum(table[a][b]==table[b][a] for a in S for b in S),len(S))

    actual=[n,classes(range(n))]
    kernels=[]
    all_maps=[]
    for coeff in maps:
        require(len(coeff)==len(orders) and set(coeff)<={0,1,2})
        vals=[sum(a*b for a,b in zip(coeff,v))%3 for v in normal_forms(orders)]
        require(set(vals)=={0,1,2})
        require(all(vals[table[i][g]]==(vals[i]+vals[g])%3
                    for i in range(n) for g in gens))
        kernel={i for i in range(n) if vals[i]==0}
        all_maps.append(vals)
        require(3*len(kernel)==n)
        kernels.append(kernel)
        actual.append(classes(kernel))
    if len(kernels)==2:
        common=kernels[0]&kernels[1]
        require(9*len(common)==n)
        actual.append(classes(common))
    require(len(kernels)<=2 and actual==signature,(signature,actual,database_index))
    if all_maps:
        # Partition ALL commuting pairs by their images in the cyclic quotients.
        # For a two-quotient profile the second quotient supplies the second digit.
        size = 3**len(all_maps)
        codes = [sum(3**r * v[j] for r,v in enumerate(all_maps)) for j in range(n)]
        hist = [[0]*size for _ in range(size)]
        for i,row in enumerate(table):
            out=hist[codes[i]]
            for j,p in enumerate(row):
                if p == table[j][i]:
                    out[codes[j]]+=1
        if size == 3:
            f = exact(3*signature[1]-signature[2],8)
            for a,b in product(range(3),repeat=2):
                require(hist[a][b] == (f if a or b else signature[2])*(n//3))
        histograms[tuple(signature)]=hist
    return tuple(signature)


def check_one(j, kind, base, norms):
    sizes=[u*u+3*v*v for u,v in norms]
    require(all(x>1 and gcd(x,6)==1 for x in sizes))
    delta=16<<j
    if kind=='A':
        h,w,*sub=base
        require(len(sizes) in (1,2))
        require(len(sub)==(1 if len(sizes)==1 else 3))
        order=h*prod(sizes)
        k=w+sum(exact(x-1,3)*a for x,a in zip(sizes,sub))
        if len(sizes)==2:
            k+=sub[2]*exact((sizes[0]-1)*(sizes[1]-1),9)
    else:
        require(len(sizes)==1 and len(base) in (0,2))
        h,w=base or (1,1)
        x=sizes[0]
        if kind=='F':
            order,k=h*3*x,w*exact(x+8,3)
        else:
            require(kind=='I')
            # Enlarge x by 3^b with b forced by the deficiency.
            num=delta+8*w
            y=exact(num,9*h-w)
            u=exact(y,x)
            while u%3==0:
                u//=3
            require(u==1)
            order,k=9*h*y,w*(y+8)
    require(order%2==1 and k>0 and order-k==delta,(j,order,k,delta))


def factor_profile(descriptor, histograms):
    kind,u,v,e=descriptor
    if kind=='G':
        hist=histograms[(u,v,e)]
        t=exact(u,3)
        return t,e,exact(3*v-e,8),hist
    require(kind=='Y' and e>=0)
    m=u*u+3*v*v
    require(m>0 and gcd(m,6)==1)
    n=m*3**e
    f=3 if e else 1
    hist=[[n*(f if a or b else n) for b in range(3)] for a in range(3)]
    return n,n,f,hist


def check_fiber(row, histograms):
    j,base,X,Y=row
    h,w,a,b,c=base
    n,t,f,F=factor_profile(X,histograms)
    m,r,g,G=factor_profile(Y,histograms)
    d,e=exact(t-f,3),exact(r-g,3)
    order=h*n*m
    k=w*f*g+a*d*g+b*e*f+c*d*e
    # Independently sum the actual number of commuting lifts over the
    # 81 possible pairs of two-digit quotient images.
    H=histograms[tuple(base)]
    count=sum(H[i][l]*F[i%3][l%3]*G[i//3][l//3]
              for i,l in product(range(9),repeat=2))
    require(count==order*k and order%2==1 and k>0 and order-k==16<<j)
    if j in (34,64):
        print(f'PASS j={j}, order={order}, k={k}, deficiency={order-k}')
    return j


def check_triple(row, histograms):
    """Three scalar modules on quotient maps phi, psi, phi + sign*psi."""
    j,base,sign,modules,extra=row
    require(len(modules)==3 and sign in (0,1,2))
    X,Y,Z=[factor_profile(module,histograms) for module in modules]
    h=base[0]
    def weight(a,b):
        i,k=a%3,a//3
        l,m=b%3,b//3
        return ((X[1] if i==l==0 else X[2])*(Y[1] if k==m==0 else Y[2])*
                (Z[1] if (i+sign*k)%3==(l+sign*m)%3==0 else Z[2]))
    hist=histograms[tuple(base)]
    k=exact(sum(hist[a][b]*weight(a,b) for a,b in product(range(9),repeat=2)),h)
    order=h*X[0]*Y[0]*Z[0]
    if extra:
        u,v=extra
        q=u*u+3*v*v
        require(q>1 and gcd(q,6)==1)
        order*=3*q
        k*=exact(q+8,3)
    require(order-k==16<<j and order%2==1 and k>0)
    return j


def product_264():
    u=3476653087075249489525095178031416
    v=2521707656026467229823197643999297
    x=u*u+3*v*v
    require(x>1 and gcd(x,6)==1)
    n,k=3*x,exact(x+8,3)
    for q in (11,18457607281):
        require(all(q%d for d in range(2,isqrt(q)+1)))
        n*=5*q
        k*=5+exact(q-1,5)
    require(n-k==16<<264 and n%2==1)
    return 264


def verify(path=None):
    data=json.loads((path or Path(__file__).with_name('extensions.json')).read_text())
    histograms={}
    profiles={check_profile(record,histograms) for record in data['profiles']}
    require(len(profiles)==len(data['profiles']))
    powers=set()
    for j, kind, base, norms in data['witnesses']:
        require(j%2==0 and j>=0 and j not in powers)
        require(not base or tuple(base) in profiles)
        check_one(j,kind,base,norms)
        powers.add(j)
    for row in data['fibers']:
        j=check_fiber(row,histograms)
        require(j%2==0 and j>=0 and j not in powers)
        powers.add(j)
    for row in data['triples']:
        j=check_triple(row,histograms)
        require(j%2==0 and j>=0 and j not in powers)
        powers.add(j)
    require(264 not in powers)
    powers.add(product_264())
    gaps={184,220,230,234,244,270,274}
    require(powers==set(range(16,280,2))-gaps)
    print(f'PASS {len(profiles)} finite complements built and counted from relations')
    print(f'PASS {len(powers)} additional even-power witnesses from {min(powers)} through {max(powers)} (nonconsecutive)')
    return powers


if __name__ == '__main__':
    verify()
