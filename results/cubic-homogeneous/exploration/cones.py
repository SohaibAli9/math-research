from itertools import product, permutations
from areas import *
templ=[(0,"021021112200200112112200"),(1,'030102311223122331203010'),(1,'021232300113133001212320')]
def cells(t):
 ok={};w=words(t[1]);path=t[0]
 m=len(w[0])
 for i,j,k in product([0,3],repeat=3):
    all=[]
    for a,b,c in product(range(-2,3),repeat=3):
        if good(w,6*i+a,6*j+b,6*k+c,path):
            all.append((a,b,c))
    if all:ok[i,j,k]=all
 return ok
def shifts(g,path):
 a,b,c,d=g
 return (a,b,c)if not path else (a,-a-d,-b)
def works(x):
 for path,t in templ:
    w=words(t)
    for a in set(permutations(x)):
        y=shifts(a,path)
        for u in (-1,1):
            t0=[(3*z%6)*6+u*(1 if z>0 else -1 if z<0 else 0)for z in y]
            if good(w,*t0,path):return True
 return False
if __name__=='__main__':
 for t in templ:
    c=cells(t)
    for q,r in c.items():
        print(t[0],q,len(r),r[:20])
 print('test')
 for x in product(range(-3,4),repeat=4):
    if not any(z%2 for z in x)or sum(x)or tuple(sorted(x))!=x or -x[0]>x[3]:continue
    print(x,works(x))
