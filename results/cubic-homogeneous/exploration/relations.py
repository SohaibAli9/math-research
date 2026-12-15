from cactus import *
def relation(rel):
 return tuple(tuple(int(any(a==p and y==q and rel[i]>>j&1 for i,(a,x)in enumerate(PAIRS)for j,(b,y)in enumerate(PAIRS)))for q in range(3))for p in range(3))
seen={IDENTITY:''};q=[IDENTITY];r={}
for a in q:
 b=relation(a)
 r.setdefault(b,seen[a])
 for m in range(3):
    v=append(a,X[m])
    if v not in seen:seen[v]=seen[a]+str(m);q.append(v)
print(len(seen),len(r))
for b,w in r.items():
 print(w or 'empty',' '.join(''.join(map(str,row))for row in b))
