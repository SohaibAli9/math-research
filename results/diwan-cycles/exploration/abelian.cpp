#include "linear.hpp"
struct Test{
    int cap;
    vector<V> items;
    void put(const V&x){
        if(find(items.begin(),items.end(),x)==items.end())items.push_back(x);
    }
};
using Rules=vector<Test>;
using Resume=function<void(const System&)>;
void refine(System S,const Rules &rules,const Resume&go) {
    if(lost)return;
    ++stats.splits;
    vector<V> best;
    for(auto &test:rules){
        if(int(test.items.size())<=test.cap)continue;
        V distinct[8];int count=0;
        for(auto &x:test.items){
            V y=S.reduce(x);
            if(find(distinct,distinct+count,y)==distinct+count)distinct[count++]=y;
            if(count>test.cap)break;
        }
        if(count<=test.cap)continue;
        vector<V> choices;
        for(int i=0;i<count;++i)for(int j=0;j<i;++j){
            V diff=S.normal(distinct[i]-distinct[j]);
            if(!S.known(diff)&&find(choices.begin(),choices.end(),diff)==choices.end()) choices.push_back(diff);
        }
        if(choices.empty()){++stats.rank;return;}
        if(best.empty()||choices.size()<best.size())best=move(choices);
        if(best.size()==1)break;
    }
    if(best.empty()){++stats.leaves;go(S);return;}
    for(auto &x:best){
        if(lost)return;
        System T=S;
        if(T.impose(x))refine(move(T),rules,go);else ++stats.bad;
        need(S.exclude(x),"equality and inequality");
    }
}
struct Paths {
    int m;
    vector<Routes> tab;
    array<int,MAXN> marker;
    Paths(const Graph&g,const System&S):m(int(g.t.size())),tab(m*m){
        marker.fill(-1);
        for(int i=0;i<m;++i)marker[g.t[i].x]=i;
        for(int i=0;i+1<m;++i){
            int x=g.t[i].x;
            dfs(g,S,i,x,unit(x),g.a[x]);
        }
    }
    void dfs(const Graph&g,const System&S,int i,int x,Bits visited,const V &w){
        int j=marker[x];
        if(j>i)record(tab[i*m+j],S.reduce(w),visited);
        for(auto &[y,z]:g.adj[x])if(!(visited&unit(y)))
            dfs(g,S,i,y,visited|unit(y),w+z+g.a[y]);
    }
    const Routes& get(int i,int j)const{
        if(i>j)swap(i,j);
        return tab[i*m+j];
    }
};

bool case_shield(const Graph&g,int i,int j,const Routes&r,int s,Bits mask,int bound){
    if(s==int(r.size()))return connected_shield(g,i,j,mask,bound);
    for(Bits m:r[s].supports)if(case_shield(g,i,j,r,s+1,mask|m,bound))return true;
    return false;
}
bool coset(const Routes&r,const System&S){
    for(auto &x:r)for(auto &y:r){
        V t=S.reduce(x.cost+y.cost-r[0].cost);
        if(none_of(r.begin(),r.end(),[&](const Route&p){return p.cost==t;}))return false;
    }
    return true;
}
Rules guards(const Graph&g,const Paths&P,const System&S) {
    Rules tests;
    for(int i=0;i<P.m;++i)for(int j=0;j<i;++j){
        int x=g.t[i].d,y=g.t[j].d,m=card(x,y);
        if(min(x,y)>low(m))continue;
        Routes r;
        for(auto &path:P.get(i,j)){
            V cost=S.reduce(path.cost);
            for(auto bits:path.supports)record(r,cost,bits);
        }
        need(int(r.size())<=m,"unchecked cardinality");
        if(int(r.size())<m)continue;
        if((max(x,y)<=low(m) && coset(r,S))||case_shield(g,i,j,r,0,0,low(m))){
            Test test{m-1,{}};
            for(auto &p:r)test.put(p.cost);
            tests.push_back(move(test));
        }
    }
    return tests;
}

struct Trace {Bits hit,splits;int n;};
vector<Trace> trail;
set<vector<int>> registered;
Count duplicate=0;
vector<int> profile(const System&S,const Graph&g,const Paths&P){
    need(P.m==4,"projection size");
    vector<int> out{S.dim};
    auto add=[&](const V&x){out.insert(out.end(),x.c.begin(),x.c.begin()+S.dim);};
    auto list=[&](const set<V>&values){
        out.push_back(int(values.size()));
        for(auto &x:values)add(x);
    };
    for(int i=0;i<S.dim;++i)add(S.rel[i]);
    list(set<V>(S.neq.begin(),S.neq.end()));
    for(auto [x,d]:g.t){out.push_back(d);add(g.a[x]);}
    for(int i=1;i<4;++i)for(int j=0;j<i;++j){
        for(Bits avoid=0;avoid<16;++avoid)if(!(avoid&(unit(i)|unit(j)))){
            Bits marked=0;
            for(Bits bits=avoid;bits;)marked|=unit(g.t[take(bits)].x);
            set<V> values;
            for(auto &r:P.get(i,j))
                for(Bits m:r.supports)if(!(m&marked)){values.insert(r.cost);break;}
            list(values);
        }
    }
    for(int i=1;i<4;++i){
        Bits bits=14^unit(i);
        int j=take(bits),l=take(bits);
        set<V> values;
        for(auto &r:P.get(0,i))for(auto &s:P.get(j,l))
            for(Bits u:r.supports)for(Bits v:s.supports)if(!(u&v))
                values.insert(S.reduce(r.cost+s.cost));
        list(values);
    }
    return out;
}

void search(const System&S,const Graph&g);
void child(const System&S,const Graph&G,Bits hit,const V&center,const vector<V>&gain,const vector<V>&single,int h,Bits split){
    ++stats.networks;
    Graph g=G;
    const int m=g.t.size(),v=g.add(center);
    for(int i=0;i<m;++i)if(hit&unit(i)){
        int x=g.t[i].x;
        if(split&unit(i)){
            int z=g.add(single[i]);
            g.link(x,z,-single[i]);x=z;
        }
        g.link(x,v,gain[i]-center);
        g.t[i]={x,g.t[i].d+1};
    }
    g.t.push_back({v,h});
    auto [T,H]=compact(S,move(g));
    Paths q(H,T);
    Rules all;
    for(int i=0;i<q.m;++i)for(int j=0;j<i;++j){
        Test r{card(H.t[i].d,H.t[j].d),{}};
        for(auto &p:q.get(i,j))r.items.push_back(p.cost);
        if(int(r.items.size())>r.cap)all.push_back(move(r));
    }
    refine(T,all,[&](const System&sol){
        auto tests=guards(H,q,sol);
        refine(sol,tests,[&](const System&Vsys){
            auto [U,R]=compact(Vsys,H);
            erase_if(R.t,[](Term t){return t.d>keep_cap;});
            if(count_if(R.t.begin(),R.t.end(),[](Term t){return t.d==2;})==2){
                vector<Term> chosen;
                for(auto t:R.t)if(t.d==2)chosen.push_back(t);
                for(auto t:R.t)if(t.d==3 && chosen.size()<4)chosen.push_back(t);
                if(chosen.size()==4)R.t=move(chosen);
            }
            trail.push_back({hit,split,m});
            search(U,R);
            trail.pop_back();
        });
    });
}

void beads(System S,const Graph&g,Bits hit,const V&center,const vector<V>&gain,const vector<V>&single,int h,Bits left,Bits split){
    if(lost)return;
    if(!left){child(S,g,hit,center,gain,single,h,split);return;}
    int i=take(left);
    V t=S.normal(single[i]-g.a[g.t[i].x]);
    if(t==V{}){beads(S,g,hit,center,gain,single,h,left,split);return;}
    if(!S.known(t)){
        System T=S;
        if(T.impose(t))beads(move(T),g,hit,center,gain,single,h,left,split);
        need(S.exclude(t),"invalid bead");
    }
    beads(move(S),g,hit,center,gain,single,h,left,split|unit(i));
}
void star(const System&S,const Graph&g,const Paths&P,Bits hit,int h){
    ++stats.stars;
    System A=S;
    V center=A.variable();
    vector<V> f(P.m),b(P.m);
    int first=countr_zero(hit);
    for(Bits s=hit;s;){
        int i=take(s);if(i!=first)f[i]=A.variable();
    }
    for(Bits s=hit;s;){int i=take(s);b[i]=A.variable();}
    auto d=[&](int i){return g.t[i].d+int((hit>>i)&1);};
    Rules tests;
    for(int i=0;i<P.m;++i){
        Test nv{card(h,d(i)),{}};
        if(hit&unit(i))nv.put(b[i]+f[i]);
        for(Bits s=hit&~unit(i);s;){
            int j=take(s);
            for(auto &t:P.get(i,j))nv.put(t.cost+f[j]);
        }
        if(int(nv.items.size())>nv.cap)tests.push_back(move(nv));
        if(!(hit&unit(i)))continue;
        for(int j=0;j<i;++j)if(hit&unit(j)){
            int rank=card(d(i),d(j)); Test old{rank-1,{}},direct{rank,{}};
            V delta=f[i]+f[j]-center;
            for(auto &t:P.get(i,j)){
                need(A.exclude(t.cost+delta),"fresh center");
                old.put(t.cost);direct.put(t.cost);
            }
            if(h<=low(rank)&&min(d(i),d(j))<=low(rank)&&int(old.items.size())>=rank)tests.push_back(move(old));
            direct.put(b[i]+b[j]+delta);
            if(int(direct.items.size())>direct.cap)tests.push_back(move(direct));
        }
    }
    refine(A,tests,[&](const System&answer){beads(answer,g,hit,center,f,b,h,hit,0);});
}
void search(const System&S,const Graph&g){
    if(lost)return;
    int dep=int(trail.size()),m=int(g.t.size());
    need(dep<MAXN,"depth storage");
    ++stats.states;
    ++stats.peaks[dep];
    stats.maxn=max(stats.maxn,int(g.a.size()));
    stats.maxdepth=max(stats.maxdepth,dep);
    stats.maxt=max(stats.maxt,m);
    string key;
    for(auto t:g.t)key+=char('0'+t.d);
    sort(key.begin(),key.end());
    ++stats.degrees[key];
    if(stats.states%10000==0)stats.print();
    Paths P(g,S);
    if(key=="2233"
#ifdef NOMATCH
    && false
#endif
    ){
        if(!registered.insert(profile(S,g,P)).second){++duplicate;return;}
    }
    if(!m || dep>=depth_cap || stats.states>state_cap){
        lost=true;
        cout<<"OPEN "<<(m?"limit":"extinction")<<" depth "<<dep<<"\n";
        for(auto &[hit,split,n]:trail)cout<<"from "<<n<<" hit "<<hit<<" split "<<split<<"\n";
        for(int i=1;i<m;++i)for(int j=0;j<i;++j){
            cerr<<j<<","<<i<<":";
            for(auto &r:P.get(i,j))cerr<<" "<<r.cost;
            cerr<<"\n";
        }
        S.print();g.print();return;
    }
    need(m<24,"many terminals");
    for(int size=min(m,keep_cap+1);size>=2 && !lost;--size)
        for(Bits hit=1;hit<unit(m)&&!lost;++hit){
            if(popcount(hit)!=size)continue;
            int h=keep_cap+1,two=0;
            for(int i=0;i<m;++i){
                int y=g.t[i].d+int((hit>>i)&1);
                h=min(h,y);two+=int(y==2);
            }
            if(h<size)continue;
            if(two>=2){++stats.resets;continue;}
            star(S,g,P,hit,h);
        }
}
int main(int argc,char**argv){
    try{
        if(argc>1)keep_cap=stoi(argv[1]);
        if(argc>2)depth_cap=stoi(argv[2]);
        if(argc>3)state_cap=stoull(argv[3]);
        need(keep_cap>=3 && keep_cap<=RHO+1 && RHO>=3 && RHO<=5,"invalid threshold");
        System S;Graph g;
        V t[3];
        for(int i=0;i<3;++i){t[i]=S.variable();g.add(-t[i]);g.t.push_back({i,2});}
        for(int i=0;i<3;++i)for(int j=0;j<i;++j)g.link(i,j,t[i]+t[j]);
        need(S.exclude(t[0]+t[1]+t[2]),"triangle");
        search(S,g);
        stats.print();
        cerr<<"profiles "<<registered.size()<<" repeats "<<duplicate<<"\n";
        if(lost)return 1;
        cout<<"symbolic branches exhausted\n";
    }catch(const exception&e){cerr<<"INCOMPLETE "<<e.what()<<"\n";return 2;}
}
