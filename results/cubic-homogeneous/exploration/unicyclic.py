from tree_boundary import *
from cactus import menu,transition,append,closes,IDENTITY,covers
def reduce_states():
 states=run()
 classes={}
 for (x,a),s in sorted(states.items(),key=lambda z:len(z[1])):
    m=menu(lambda i,b: i in x[b])
    ar=classes.setdefault(a,{})
    if any(covers(m,y) for y in ar):continue
    for y in list(ar):
        if covers(y,m):del ar[y]
    ar[m]=s
 for a,items in classes.items():print(a,items)
 return [(m,a,s)for a,items in classes.items() for m,s in items.items()]
if __name__=='__main__':
 pool=reduce_states()
 for k in range(3,6):
    bad=0;h={}
    for w in product(pool,repeat=k):
        if w[0][1]!=0:continue
        rel=IDENTITY
        for m,a,s in w:rel=append(rel,m)
        if not closes(rel):
            if bad<10:print('bad',w)
            bad+=1
            q=''.join(str(a) for m,a,s in w)
            h[q]=h.get(q,0)+1
    print(k,bad,len(h),sorted(h.items())[:30],flush=True)
