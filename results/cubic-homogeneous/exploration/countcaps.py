from pathlib import Path
src=Path('exploration/threecuts.cpp').read_text()
a=src.index(' void test(Instance');b=src.index('bool prime(',a)
src=src[:a]+''' void run(){
    vector<long long>w(1<<g.n);
    for(unsigned x=0;x<w.size();x++)w[x]=1ll<<(2*(popcount(x)-popcount(best[x])));
    for(int i=0;i<g.n;i++)for(unsigned x=0;x<w.size();x++)if(x>>i&1)w[x]+=w[x^(1u<<i)];
    array<long long,10> cnt{};
    for(int z=0;z<g.n;z++){
        auto rec=[&](auto&&self,unsigned j,unsigned mask,unsigned touched)->void{
            auto k=popcount(mask);cnt[k]+= w[((1u<<g.n)-1)^touched^(1u<<z)]<<(2*k);
            for(unsigned i=j;i<edges.size();i++)if(!(endpoint[i]&((1u<<z)|touched)))
                self(self,i+1,mask|(1u<<i),touched|endpoint[i]);
        };
        rec(rec,0,0,0);
    }
    cout<<g.g6()<<" "<<syms.size();for(auto v:cnt)cout<<" "<<(v/syms.size());cout<<endl;
 }
};
''' +src[b:]
Path('exploration/countcaps.cpp').write_text(src)
