from pathlib import Path
src=Path('exploration/countcaps.cpp').read_text().replace('auto k=popcount(mask);cnt[k]+= w[((1u<<g.n)-1)^touched^(1u<<z)]<<(2*k);','''auto k=popcount(mask);int a=0;
            for(unsigned m=touched;m;m&=m-1)if(popcount(adj[countr_zero(m)]&touched)==1)a++;
            cnt[k]+= w[((1u<<g.n)-1)^touched^(1u<<z)]<<a;''')
Path('exploration/countcaps2.cpp').write_text(src)
