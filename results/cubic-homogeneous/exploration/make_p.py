p='exploration/boxp.cpp';s=open(p).read()
i=s.index(' void init(');j=s.index(' bool dfs(',i)
s=s[:i]+''' vector<pair<int,int>>edges{{0,1},{0,2},{1,2},{0,3},{1,4},{2,5},{3,5},{4,5}};
 void init(int mm,vector<int>lo,int denom){
    m=mm;n=6*m+1;
    fill_n(deg,n,0);fill_n(count,n,0);fill_n(mask,n,15);
    mask[n-1]=1;for(int i=3*m;i<5*m;++i)mask[i]=6;mask[3*m]=2;
    for(int a=0;a<6;a++)for(int i=0;i<m;i++){
        set<array<int,3>> done;
        vector<int>deltas={0};
        for(int e=0;e<edges.size();++e){
            auto [u,v]=edges[e];if(u!=a&&v!=a)continue;
            int k=u==a?v:u,s=u==a?1:-1;deltas.push_back((-lo[e]*s%denom+denom)%denom);
        }
        for(int delta:deltas){
            array<int,3>t;int d=0;
            for(int e=0;e<edges.size();++e){
                auto [u,v]=edges[e];if(u!=a&&v!=a)continue;
                int k=u==a?v:u,s=u==a?1:-1;
                t[d++]=k*m+(i*denom+delta+s*lo[e]+denom*m*10)%(denom*m)/denom;
            }
            if(d==2)t[2]=n-1;
            if(done.insert(t).second)add(a*m+i,t[0],t[1],t[2]);
        }
    }
 }
 vector<int> gauge(int mask,int x,int y,int z){
    vector<int>q={0},k(6),w={z,0,0,0,0,0,x,y};int a=1;
    for(int i=0;i<q.size();i++)for(int e=0;e<edges.size();e++)if(!(mask>>e&1)){
        auto [u,v]=edges[e];
        if(u==q[i]&&!(a>>v&1)){k[v]=k[u]+w[e];a|=1<<v;q.push_back(v);}
        if(v==q[i]&&!(a>>u&1)){k[u]=k[v]-w[e];a|=1<<u;q.push_back(u);}
    }
    if(a!=63)return {};
    for(int i=0;i<edges.size();i++)w[i]+=k[edges[i].first]-k[edges[i].second];
    return w;
 }
'''+s[j:]
s=s[:s.index('int main')]+'''int main(int argc,char**argv){
 Multi s;int floor=atoi(argv[1]);int ceiling=atoi(argv[2]);
 for(int ty=0;ty<2;ty++)for(int m=floor;m<=ceiling;m++){
    int total=0,ok=0;s.nodes=0;
    set<vector<int>> seen;
    for(int mask=0;mask<256;mask++)if(__builtin_popcount(mask)==3){
        vector<int>d=s.gauge(mask,100,100*ty,1);
        if(d.empty()||!seen.insert(d).second)continue;
        bool found=false;
        for(int a=0;a<m;a++)for(int b=0;b<m;b++)for(int d:{1,3,7,9}){
            int x=20*a+d,z=20*b+5;
            auto w=s.gauge(mask,x,ty*x,z);
            ++total;s.init(m,w,20);if(!s.solve())continue;++ok;
            if(!found){
                cout<<ty<<" "<<m<<" "<<mask<<" "<<x<<" "<<z<<" ";
                for(int i=0;i<6*m;i++)cout<<s.val[i];cout<<endl;found=true;
            }
        }
    }
    cerr<<"type="<<ty<<" m="<<m<<" total="<<total<<" ok="<<ok<<" nodes="<<s.nodes<<endl;
 }
}
'''
open('exploration/pplane.cpp','w').write(s)
