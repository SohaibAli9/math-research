from common_mark import *
T=types[-1];A=types[0]
for x,y in product([T,A],repeat=2):
 ample={p for p in P4 if agrees(x,y,p)}
 source={p for p in P4 if meets(x,y,p)}
 print(x==T,y==T,len(ample),len(source),len(source-ample))
