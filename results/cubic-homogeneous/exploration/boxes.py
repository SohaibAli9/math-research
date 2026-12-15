from poles import *
C=[dual(x) for x in boxes]
def DS(t):
 out=0
 for i in bits(t):out|=C[i]
 return out
def common(t):
 return U^DS(t)
def boxcan(n):
 caps={}
 for x,m,g in allp(n):
    if g=='trivial':
        # The single vertex is not a three-port with independent responses.
        y=dual(x)
    else:y=dual(x)
    for z in permset(y):
        caps.setdefault(z,g)
 def good(v):
    return all(v&z for z in caps)
 minimal=[v for v in caps if not any(w!=v and (v&w)==w for w in caps)]
 print('caps',len(caps),len(minimal),[caps[v] for v in minimal])
 states={U};todo=[U]
 for x in todo:
    for c in C:
        v=x&~c
        if v not in states and all(v&z for z in minimal):
            states.add(v);todo.append(v)
 pairs=[]
 for x in states:
    y=common(x)
    if good(y):
        assert common(y)==x
        if x<=y:pairs.append((x,y))
 print('states',len(states),'badpairs',len(pairs))
 for x,y in sorted(pairs,key=lambda p:sum(t.bit_count()for t in p),reverse=True)[:6]:
    print('bad',x.bit_count(),y.bit_count(),names(x),'|',names(y))
 return pairs
if __name__=='__main__':boxcan(14)
