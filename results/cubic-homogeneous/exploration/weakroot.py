from tree_boundary import *
states={(f(i),i,0):str(i) for i in range(3)};todo=list(states)
for x,a,i in todo:
 for y,b,j in list(todo):
    z=join(x,y);q=(-a-b)%3;d=int(not(i or j))
    if (z,q,d)not in states:
        todo.append((z,q,d));states[z,q,d]='('+states[x,a,i]+states[y,b,j]+')'
print('states',len(todo))
t=[(x,w)for (x,a,d),w in states.items()if a==0 and d]
print('narrow',[(display(x),s)for x,s in t if any(len(x[b])==1 for b in range(3))])
