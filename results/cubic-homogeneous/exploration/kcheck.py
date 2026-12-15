from itertools import product
def circuits(w,path,x,y,z):
 g=[[0]*4 for _ in range(4)]
 for (a,b),c in zip([(0,1),(1,2),(2,3)] if path else [(1,2),(2,3),(3,1)],(x,y,z)):
    g[a][b]=c;g[b][a]=-c
 return g
def valid(w,path,x,y,z):
 n=len(w)//4;g=circuits(w,path,x,y,z)
 for v,j in product(range(4),range(n)):
    neigh=[]
    for u in range(4):
        if u==v:continue
        from math import floor,ceil
        neigh.append([w[u*n+(j+k)%n]for k in {floor(g[v][u]),ceil(g[v][u])}])
    for q in product(*neigh):
        if len(set(q))!=2 or w[v*n+j]in q:
            return False
 return True
if __name__=='__main__':
 for m,path,bits,a,b,c,w in map(str.split,open(__import__('os').environ['D']+'/konelist')):
    if int(m)not in (6,8,10):continue
    shifts=[int(m)//2*int(b)+int(x)/10 for b,x in zip(bits,(a,b,c))]
    if valid(w,int(path),*shifts):
        print(m,path,bits,*(int(v)//1>0 for v in (a,b,c)),w)
