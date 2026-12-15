from cactus import *
from collections import Counter
def box(a,f):return menu(lambda x,b:x==a and b!=f)
def code(a):return '/'.join(''.join(map(str,legal(a,i)))for i in range(4))
def relab(a,p):return sum(1<<PAIRS.index((p[x],p[b]))for j,(x,b) in enumerate(PAIRS)if a>>j&1)
def canon(a):
 return min(relab(a,p)for p in permutations(C))
def joined(a,b):return node(a,b)
if __name__=='__main__':
 states=set(box(a,b) for a,b in PAIRS);old=set()
 for h in range(7):
    orbit={canon(a)for a in states}
    print('depth',h,len(states),len(orbit),Counter(a.bit_count()for a in orbit),flush=True)
    if h<3:print('small',[code(a)for a in sorted(orbit,key=int.bit_count)][:28])
    if states==old:break
    old=states;states={joined(a,b)for a in states for b in states}
