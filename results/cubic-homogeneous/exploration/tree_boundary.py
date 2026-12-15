from itertools import product
from functools import lru_cache
def join(x,y):
 return tuple(frozenset(i for i in range(4) if i!=b and any(len({s,t,b})==2 for s in x[i]for t in y[i]))for b in range(4))
def f(i):
 return tuple(frozenset({i}) if i!=b else frozenset() for b in range(4))
def code(x):
 return tuple(''.join(map(str,sorted(s))) for s in x)
def display(x):
 return '/'.join(code(x))
def run():
 states={(f(i),i):str(i) for i in range(3)};todo=list(states)
 for x,a in todo:
    for y,b in list(todo):
        z=join(x,y);q=(-a-b)%3
        if (z,q)not in states:
            todo.append((z,q));states[z,q]='('+states[x,a]+states[y,b]+')'
    if len(todo)>2000:break
 print('states',len(todo))
 for k,(x,a) in enumerate(todo):
    if a!=0 or k==0:continue
    for b in (1,2):
        if len(x[b])<2:
            print('narrow',a,display(x),b,states[x,a]);break
 return states
if __name__=='__main__':run()
