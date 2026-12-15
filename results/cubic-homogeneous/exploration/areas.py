from itertools import product, permutations, combinations
wd="021021112200200112112200"
def words(t):
 n=len(t)//4
 return [list(map(int,t[j*n:j*n+n]))for j in range(4)]
def good(w,a,b,c,path=0):
 n=len(w[0])
 pairs=[(0,1),(1,2),(2,3)] if path else [(1,2),(2,3),(3,1)]
 p=6
 volt=dict(zip(pairs,(a,b,c)))
 for i,j in pairs:volt[j,i]=-volt[i,j]
 for v in range(4):
    for k in range(n*p):
        e={w[u][(k+volt.get((v,u),0))//p%n]for u in range(4)if u!=v}
        if len(e)!=2 or w[v][k//p] in e:return False
 return True
if __name__=='__main__':
 for path,t in enumerate([wd,'030102311223122331203010','021232300113133001212320']):
    w=words(t);print(w)
    for k in range(3):
        q=[]
        for a,b in product([1,3,5],repeat=2):
            v=[u for u in range(36)if good(w,u,a,b,path)] if k==0 else [u for u in range(36)if good(w,a,u,b,path)] if k==1 else [u for u in range(36)if good(w,a,b,u,path)]
            if v:print(k,a,b,v)
    for r,s,t0 in product(range(6),repeat=3):
        q=[(a,b,c)for a,b,c in permutations([1,2,3]) if good(w,r*6+a,s*6+b,t0*6+c,path)]
        if q:print('area',(r,s,t0),q)
