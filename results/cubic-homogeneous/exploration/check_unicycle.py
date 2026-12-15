from unicyclic import *
pool=reduce_states()
h={(IDENTITY, ()):()}
for l in range(1,12):
 d={}
 for (rel,p),w in h.items():
    for m,a,s in pool:
        if not w and a!=0:continue
        rel2=append(rel,m)
        d.setdefault((rel2,()),w+((m,a,s),))
 h=d
 bad=[w for (rel,p),w in d.items()if not closes(rel)]
 badn=[w for w in bad if len(set(i for m,i,s in w))>1]
 print(l,len(h),len(bad),len(badn),badn[:1],flush=True)
 if l>=6 and bad:break
