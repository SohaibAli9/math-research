from pathlib import Path
src=Path('exploration/coarse.cpp').read_text()
a=src.index('struct Family {');b=src.index('bool prime(')
header=src[:a]
header=header.replace('array<int,16>', 'array<int,32>').replace('int which[16][5];','').replace('int n,len=0;', 'int n,len=0;').replace('int at[3],pos[3],letter_at[3];','int at[3],pos[3];')
header=header.replace('bool closed;','').replace('Instance(const Graph&g,int z,int u):n(g.n),closed(u>=0)', 'Instance(const Graph&g,int z,unsigned marks):n(g.n)').replace('if(!closed)for','for').replace('        for(auto [v,t]:g.edges()){\n            if(!closed&&(v==z||t==z))continue;','        int j=0;\n        for(auto [v,t]:g.edges()){\n            bool on=marks>>j++&1;\n            if(v==z||t==z){if(on)throw runtime_error("marked root");continue;}')
header=header.replace('if(closed&&z==v&&u==t){\n                e[len++]={v,a,g.n,0};e[len++]={t,b,g.n,1};','if(on){\n                e[len++]={v,a,n,0};e[len++]={t,b,n,1};d[n++]=MARK;')
header=header.replace('        if(!closed)n=g.n;\n        else {n=g.n+1;d[g.n]=MARK;}','').replace('        if(closed)return find_solution(0);','')
header=header.replace('if(loc[a]==0&&loc[b]==0)','if(loc[a]==loc[b])').replace('The middle vertex of a marked edge can be given colour 0.','The middle vertex of a marked edge has a common colour at its two ends.')
header=header.replace('constexpr int N=13*13*13, ANY=4095;', 'constexpr int N=13*13*13;')
old=src[a:b]
t=old[old.index('        Index w{};'):old.index('    void test(Instance')]
i=t.index('                for (int v = 0; v < g.n; v++) {')
k=t.index('                syms.push_back',i)
t=t[:i]+t[k:]
insert='''
// Join two abstract restrictions on one edge and verify that every choice
// of one triangle or an oriented prism at each end also passes the test.
unsigned pair_options(int t, int i,int j){
    unsigned v=0;
    for(int x=0;x<12;x++)if(loc[x]==out[i]&&out[x]==loc[i]){} // removed below
    for(int x=0;x<12;x++)if(out[x]==loc[i]&&loc[x]!=out[i])
    for(int y=0;y<12;y++)if(out[y]==loc[j]&&loc[y]!=out[j])
        v|=ok[t][13*(1+x)+169*(1+y)][0];
    return v;
}
void verify_pairs(){
    unsigned tab[6][12][12]{},back[6][12][12]{};
    for(int t=1;t<=5;t++)for(int i=0;i<12;i++)for(int j=0;j<12;j++){
        unsigned h=tab[t][i][j]=pair_options(t,i,j);
        for(;h;h&=h-1)back[t][i][j]|=1u<<flip[countr_zero(h)];
    }
    int tested=0;
    for(int i=0;i<12;i++)for(int j=0;j<12;j++)
    for(int k=0;k<12;k++)for(int l=0;l<12;l++){
        if(!(tab[5][i][j]&back[5][k][l]))continue;
        ++tested;
        for(int p=1;p<=4;p++)for(int q=1;q<=4;q++)
        if(!(tab[p][i][j]&back[q][k][l]))throw runtime_error("coupled replacements");
    }
    cerr<<"PASS compatible labelled four-port requests "<<tested<<endl;
}
struct Family{
 const Graph&g;vector<Sym> syms;
 unsigned adj[16]{};
 uint64_t sizes[17][80]{},expected[17]{},certified[17]{};
 uint64_t tries=0,nodes=0,split=0,checks=0;
 unsigned best[1<<14]{};
 unsigned endpoint[32]{},index[16][16]{};
 vector<pair<int,int>> edges;
 explicit Family(const Graph&h):g(h),edges(g.edges()){
    for(int i=0;i<g.n;i++)for(int j:g.a[i])adj[i]|=1u<<j;
    for(unsigned j=0;j<edges.size();j++){
        auto [x,y]=edges[j];
        endpoint[j]=(1u<<x)|(1u<<y);
        index[x][y]=index[y][x]=j;
    }
    // A removable group can consist of isolated vertices and adjacent
    // pairs. Keep isolated vertices only for the four-vertex graph.
    for(unsigned x=1;x<(1u<<g.n);x++){
        best[x]=x;
        for(unsigned t=x;t;t&=t-1){
            auto a=t&-t;
            unsigned u=adj[countr_zero(a)]&x;
            if(popcount(u)>(g.n==4?0:1)){
                auto b=u&-u;u^=b;
                best[x]=best[x^a];
                for(auto y:{b,(g.n==4?b:u&-u)})
                    if(popcount(best[x^y])>popcount(best[x]))best[x]=best[x^y];
                break;
            }
        }
    }
    // Number of concrete choices of order above 20 when the
    // unknown replacements are each a triangle or one of three prisms.
    for(int k=0;k<80;k++)sizes[0][k]=k>20;
    for(int i=1;i<=g.n;i++)for(int k=0;k<78;k++)sizes[i][k]=sizes[i-1][k]+3*sizes[i-1][k+2];
'''
insert=insert.replace('    for(int x=0;x<12;x++)if(loc[x]==out[i]&&out[x]==loc[i]){} // removed below','')
body='''
 void test(Instance&m,unsigned loose,int order,int k,uint64_t factor){
    uint64_t ways=k?(order<8?0:(1ull<<(2*popcount(loose)))):sizes[popcount(loose)][order];
    if(k&&order<8){
        // Some minimum choices can be below the threshold with prisms still pending.
        if(order+2*popcount(loose)<8)return;
    }else if(!ways)return;
    if(ways&&m.all_menus(tries)){
        ++checks;certified[k]+=factor*ways;
        return;
    }
    if(!loose){
        cerr<<"failed "<<g.g6()<<" marks="<<k<<" order="<<order<<endl;
        throw runtime_error("uncertified concrete assignment");
    }
    ++split;
    int i=countr_zero(loose);loose&=loose-1;
    for(int t=1;t<=4;t++){
        m.d[i]=t;test(m,loose,order+2*(t>1),k,factor);
    }
    m.d[i]=LOOSE;
 }
 uint64_t count(int k)const{
    array<uint64_t,80> h{};h[g.n]=1;
    for(int i=0;i<g.n-1;i++){
        auto old=h;
        for(int j=0;j<=74;j++){
            h[j+2]+=old[j];if(i>=2*k)h[j+4]+=3*old[j];
        }
    }
    return accumulate(h.begin()+(k?8:21),h.end(),uint64_t(0));
 }
 void run_matching(int z,unsigned mark,unsigned touched){
    int k=popcount(mark);
    expected[k]+=count(k);
    vector<const Sym*> stab;
    for(auto&p:syms){
        if(p.image[z]<z)return;
        if(p.image[z]>z)continue;
        unsigned r=0;
        for(unsigned m=mark;m;m&=m-1){
            auto [x,y]=edges[countr_zero(m)];
            r|=1u<<index[p.image[x]][p.image[y]];
        }
        if(r<mark)return;
        if(r==mark)stab.push_back(&p);
    }
    unsigned avail=(1u<<g.n)-1-(1u<<z);
    Instance model(g,z,mark);
    for(unsigned x=avail;;x=(x-1)&avail){
        if(x==0&&(!k||g.n<8))break;
        int same=0;
        for(auto p:stab){
            unsigned y=0;
            for(unsigned bits=x;bits;bits&=bits-1)y|=1u<<p->image[countr_zero(bits)];
            if(y<x){same=0;break;}if(y==x)++same;
        }
        if(same){
            if(syms.size()%same)throw runtime_error("orbit size");
            unsigned loose=best[x&~touched];
            for(int i=0;i<g.n;i++)model.d[i]=(loose>>i&1)?LOOSE:int(x>>i&1);
            auto rec=[&](auto&&self,unsigned mask,int order)->void{
                if(!mask){test(model,loose,order,k,syms.size()/same);return;}
                int i=countr_zero(mask);
                for(int t=1;t<=4;t++){
                    model.d[i]=t;self(self,mask&(mask-1),order+2*(t>1));
                }
            };
            rec(rec,x&~touched&~loose,g.n+2*popcount(x));
        }
        if(!x)break;
    }
    nodes+=model.nodes;
 }
 void run(){
    for(int z=0;z<g.n;z++){
        auto rec=[&](auto&&self,unsigned j,unsigned mask,unsigned touched)->void{
            run_matching(z,mask,touched);
            for(unsigned i=j;i<edges.size();i++)if(!(endpoint[i]&((1u<<z)|touched)))
                self(self,i+1,mask|(1u<<i),touched|endpoint[i]);
        };
        rec(rec,0,0,0);
    }
    for(int k=0;k<=g.n;k++)if(expected[k]!=certified[k])throw runtime_error("coverage count");
    cout<<g.g6()<<" aut="<<syms.size()<<" cases="<<checks<<" tries="<<tries<<" split="<<split<<" nodes="<<nodes<<" totals";
    for(int k=0;k<=(g.n-1)/2;k++)cout<<" "<<certified[k];
    cout<<endl;
 }
};
'''
tail=src[b:].replace('int main(int argc,char**argv)', 'int main()').replace('    init();','    init();verify_pairs();').replace('g.n > 12','g.n > 14').replace('if(prime(g)){Family f(g);if(argc>1)f.limit=stoull(argv[1]);f.run();}','if(prime(g))Family(g).run();')
Path('exploration/threecuts.cpp').write_text(header+insert+t+body+tail)
