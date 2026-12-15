from localmarks import *
for x,y in product([T,A],[T,*types[:4]]):
 t=sub(x,2)
 ample={p for p in P4 if meets(t,y,p)}
 source={p for p in P4 if meets(x,y,p)}
 print(x==T, types.index(y),len(ample),len(source),len(source-ample))
