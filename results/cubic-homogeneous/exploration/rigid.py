from tree_boundary import *
states=run()
t=[(x,w)for (x,a),w in states.items()if a==0]
def works(x,y,z):
 return any(any(len({a,b,c})==2 for a in x[i]for b in y[i]for c in z[i]) for i in range(4))
def extend(x,y):
 return any(i in y[j]for i in range(4)for j in x[i])
sx=[(x,a) for x,a in states]
Q=[(x,w) for (x,a),w in states.items()]
n=0;hist={}
for x,a in Q:
 for y,b in Q:
    bad=tuple(i for i in range(3)if not extend(join(f(i),x),join(f(i),y)))
    hist[len(bad)]=hist.get(len(bad),0)+1
    if len(bad)==3:
        if n<6:print('bad',a,b,display(x),display(y),bad)
        n+=1
print(hist)
