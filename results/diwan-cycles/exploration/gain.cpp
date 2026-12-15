// Relative-cap experiment starting with a bundle A \ {0,t}.
// A successful finite escape for final cap 3 would save a step at the end.
#include "linear.hpp"

struct Lit {
    V form;
    bool equal;
};
using Clause=vector<Lit>;
using Formula=vector<Clause>;
Lit eq(V v){return {v,true};}
Lit ne(V v){return {v,false};}
using Next=function<void(const System&)>;
int target=3;
int maximum=0;
Count walks=0;
V hole(int a){V t;t.c[0]=a;return t;}

void solve(System S,const Formula&F,const Next&next){
    if(lost)return;
    ++stats.splits;
    size_t best=100;
    V decision{};
    bool both=true,must=false;
    for(const Clause &cl:F){
        bool sat=false;
        V current{};
        int n=0;
        bool first=false;
        for(auto &l:cl){
            V t=S.normal(l.form);
            if(t==V{}){
                if(l.equal){sat=true;break;}
            }else if(S.known(t)){
                if(!l.equal){sat=true;break;}
            }else{
                if(!n){current=t;first=l.equal;}
                ++n;
            }
        }
        if(sat)continue;
        if(!n){++stats.bad;return;}
        if(size_t(n)<best){
            best=n;decision=current;both=n!=1;must=first;
            if(!both)break;
        }
    }
    if(best==100){++stats.leaves;next(S);return;}
    if(both || must){
        System T=S;
        if(T.impose(decision))solve(move(T),F,next);
    }
    if(both||!must){
        if(S.exclude(decision))solve(move(S),F,next);
    }
}

struct Data { Routes ordinary,bundle; };
struct Paths{
    int m;
    vector<Data> tab;
    array<int,MAXN> marker;
    Paths(const Graph&g,const System&S):m(int(g.t.size())),tab(m*m){
        marker.fill(-1);
        for(int i=0;i<m;++i)marker[g.t[i].x]=i;
        for(int i=0;i+1<m;++i){
            int x=g.t[i].x;
            dfs(g,S,i,x,unit(x),g.a[x],false);
        }
    }
    void dfs(const Graph&g,const System&S,int i,int x,Bits visited,const V &w,bool special){
        ++walks;
        int j=marker[x];
        if(j>i){
            auto &a=tab[i*m+j];
            record(special?a.bundle:a.ordinary,S.reduce(w),visited);
        }
        for(auto &[y,z]:g.adj[x])if(!(visited&unit(y)))
            dfs(g,S,i,y,visited|unit(y),w+z+g.a[y],special||(x<2&&y<2));
    }
    const Data& get(int i,int j)const{
        if(i>j)swap(i,j);
        return tab[i*m+j];
    }
};
#ifdef TRIAD
// Upper bound on the omitted values after normalizing the parameters.
vector<V> gaps(const System&S,const Data&d,Bits avoid=0){
    vector<V> ans;
    auto active=[&](const Route&r){return any_of(r.supports.begin(),r.supports.end(),[&](Bits q){return !(avoid&q);});};
    auto it=find_if(d.bundle.begin(),d.bundle.end(),active);
    if(it==d.bundle.end())return {V{},V{}};
    for(int u=0;u<2;++u){
        V v=S.reduce(it->cost+hole(u));
        bool ok=true;
        for(auto&r:d.ordinary)if(active(r)&&S.reduce(r.cost-v)==V{}){ok=false;break;}
        for(auto&r:d.bundle)if(active(r)&&S.known(S.normal(v-r.cost))&&S.known(S.normal(v-r.cost-hole(1)))){ok=false;break;}
        if(ok)ans.push_back(v);
    }
    return ans;
}
Count triads=0;
bool three(const Graph&g,const System&S,const Paths&P){
    int m=P.m;
    vector<vector<V>> r(m*m);
    for(int i=1;i<m;++i)for(int j=0;j<i;++j){
        r[i*m+j]=r[j*m+i]=gaps(S,P.get(i,j));
        if(r[i*m+j].empty())return true;
    }
    for(int z=0;z<m;++z)if(g.t[z].d<=2)
        for(int i=1;i<m;++i)for(int j=0;j<i;++j){
            if(z==i||z==j||min(g.t[i].d,g.t[j].d)>2)continue;
            if(r[i*m+j].size()!=1||r[i*m+z].size()!=1||r[j*m+z].size()!=1)continue;
            V adj=g.a[g.t[z].x]-r[i*m+z][0]-r[j*m+z][0]+r[i*m+j][0];
            if(S.reduce(adj)==V{}||gaps(S,P.get(i,j),unit(g.t[z].x)).size()<=1)return true;
        }
    return false;
}
#endif

void missing(Formula&out,const Data&d,bool twice){
    if(d.bundle.empty())return;
    V t=hole(1),a=d.bundle.front().cost;
    Formula opts[2];
    for(int u=0;u<=1;++u){
        V x=a+hole(u);
        for(size_t j=1;j<d.bundle.size();++j){
            V y=x-d.bundle[j].cost;
            opts[u].push_back({eq(y),eq(y-t)});
        }
        for(auto &r:d.ordinary)opts[u].push_back({ne(x-r.cost)});
    }
    if(twice){
        for(auto &side:opts)out.insert(out.end(),side.begin(),side.end());
    }else{
        for(auto &x:opts[0])for(auto &y:opts[1]){
            auto cl=x;cl.insert(cl.end(),y.begin(),y.end());out.push_back(move(cl));
        }
    }
    maximum=max(maximum,int(out.size()));
    need(out.size()<50000,"clause growth");
}

void require_shields(Formula&out,const Graph&g,int i,int j,const Data&d){
    int bound=target-1;
    if(min(g.t[i].d,g.t[j].d)>bound)return;
    auto outside=[&](const Route &a,const Route&b){
        for(Bits x:a.supports)for(Bits y:b.supports)
            if(connected_shield(g,i,j,x|y,bound))return true;
        return false;
    };
    for(auto &a:d.bundle){
        for(auto &b:d.ordinary)if(outside(a,b))missing(out,Data{{b},{a}},true);
        for(auto &b:d.bundle)if(a.cost<b.cost&&outside(a,b))missing(out,Data{{},{a,b}},true);
    }
}

vector<pair<Bits,Bits>> history;
#ifdef PROFILES
set<vector<int>> visited;
Count duplicate=0;
void append(vector<int>&dst,const V&v,int dim){
    dst.insert(dst.end(),v.c.begin(),v.c.begin()+dim);
}
void append_mask(vector<int>&dst,const System&S,const Data&d,Bits avoid,V gain){
    set<V> finite,translations;
    for(auto &r:d.ordinary)for(Bits z:r.supports)if(!(z&avoid)){finite.insert(S.reduce(r.cost+gain));break;}
    for(auto &r:d.bundle)for(Bits z:r.supports)if(!(z&avoid)){translations.insert(S.reduce(r.cost+gain));break;}
    if(translations.empty()){
        dst.push_back(1);dst.push_back(finite.size());
        for(auto &v:finite)append(dst,v,S.dim);
        return;
    }
    vector<vector<int>> candidates;
    for(int u=0;u<2;++u){
        V w=S.reduce(*translations.begin()+hole(u));
        if(finite.contains(w))continue;
        bool ok=true;
        set<pair<V,V>> req;
        set<V> notzero;
        for(auto &v:translations){
            V x=S.normal(w-v),y=S.normal(w-v-hole(1));
            if(x==V{}||y==V{})continue;
            if(S.known(x)&&S.known(y)){ok=false;break;}
            if(y<x)swap(x,y);
            req.emplace(x,y);
        }
        if(!ok)continue;
        for(auto &v:finite){
            V x=S.normal(w-v);
            if(!S.known(x))notzero.insert(x);
        }
        vector<int> item;
        append(item,w,S.dim);item.push_back(req.size());
        for(auto &[x,y]:req){append(item,x,S.dim);append(item,y,S.dim);}
        item.push_back(notzero.size());
        for(auto &x:notzero)append(item,x,S.dim);
        candidates.push_back(move(item));
    }
    sort(candidates.begin(),candidates.end());
    dst.push_back(2);dst.push_back(candidates.size());
    for(auto &v:candidates)dst.insert(dst.end(),v.begin(),v.end());
}
Data joint(const Paths&P,int x,int y,int z,int w,const System&S){
    Data out;
    auto add=[&](const Routes&A,const Routes&B,Routes&C){
        for(auto &a:A)for(auto &b:B)for(auto m:a.supports)for(auto n:b.supports)
            if(!(m&n))record(C,S.reduce(a.cost+b.cost),0);
    };
    auto &left=P.get(x,y);auto &right=P.get(z,w);
    add(left.ordinary,right.ordinary,out.ordinary);
    add(left.bundle,right.ordinary,out.bundle);
    add(left.ordinary,right.bundle,out.bundle);
    return out;
}
vector<int> profile(const System&S,const Graph&g,const Paths&P){
    int m=P.m;
    vector<int> key{m,S.dim};
    for(int i=0;i<S.dim;++i)append(key,S.rel[i],S.dim);
    auto neq=S.neq;sort(neq.begin(),neq.end());
    key.push_back(neq.size()); for(auto &v:neq)append(key,v,S.dim);
    vector<V> t(m);
    V h=-g.a[g.t[0].x];
    for(int i=1;i<m;++i){
        const auto&r=P.get(0,i).bundle;
        need(!r.empty(),"empty translated mask");
        t[i]=-h-r[0].cost;
    }
    for(int i=0;i<m;++i){
        key.push_back(g.t[i].d);
        append(key,S.reduce(g.a[g.t[i].x]+t[i]+t[i]+h),S.dim);
    }
    for(int i=1;i<m;++i)for(int j=0;j<i;++j){
        for(Bits avoid=0;avoid<unit(m);++avoid)if(!(avoid&(unit(i)|unit(j)))){
            Bits mask=0;for(Bits bits=avoid;bits;)mask|=unit(g.t[take(bits)].x);
            append_mask(key,S,P.get(i,j),mask,t[i]+t[j]+h);
        }
    }
    if(m==4)for(int i=1;i<4;++i){
        Bits bits=14^unit(i);
        int j=take(bits),l=take(bits);
        append_mask(key,S,joint(P,0,i,j,l,S),0,t[0]+t[1]+t[2]+t[3]+h+h);
    }
    return key;
}
#endif
void check(const System&S,const Graph&g);
void extend(const System&S,const Graph&G,Bits hit,const V&center,const vector<V>&gain,const vector<V>&single,int h,Bits split){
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
    erase_if(g.t,[](Term z){return z.d>target;});
    auto [T,H]=compact(S,move(g));
    need(T.rel[0].c[0]!=1,"lost bundle parameter");
    Paths P(H,T);
    Formula guards,needs;
    for(int i=0;i<P.m;++i)for(int j=0;j<i;++j){
        auto &d=P.get(i,j);
        need(!d.bundle.empty(),"no path through the bundle");
        bool twice=max(H.t[i].d,H.t[j].d)<=target-2;
        missing(needs,d,twice);
        if(!twice)require_shields(guards,H,i,j,d);
    }
    guards.insert(guards.end(),needs.begin(),needs.end());
    solve(T,guards,[&](const System&answer){
        auto [U,R]=compact(answer,H);
        need(U.rel[0].c[0]!=1,"zero bundle parameter");
        history.emplace_back(hit,split);
        check(U,R);
        history.pop_back();
    });
}

void beads(System S,const Graph&g,Bits hit,const V&center,const vector<V>&gain,const vector<V>&single,int h,Bits left,Bits split){
    if(lost)return;
    if(!left){extend(S,g,hit,center,gain,single,h,split);return;}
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
    auto d=[&](int i){return g.t[i].d+int((hit>>i)&1);};
    Bits live=0;
    for(Bits s=hit;s;){
        int i=take(s);if(d(i)<=target){b[i]=A.variable();live|=unit(i);}
    }
    Formula init;
    for(Bits a=hit;a;){
        int i=take(a);
        for(Bits bset=a;bset;){
            int j=take(bset);
            V comp=center-f[i]-f[j];
            for(auto &r:P.get(i,j).ordinary)init.push_back({ne(comp-r.cost)});
            for(auto &r:P.get(i,j).bundle)init.push_back({eq(comp-r.cost),eq(comp-r.cost-hole(1))});
        }
    }
    solve(A,init,[&](const System&T){
        Formula early;
        for(int i=0;i<P.m;++i)if(d(i)<=target){
            Data nv;
            if(hit&unit(i))record(nv.ordinary,T.reduce(b[i]+f[i]),0);
            for(Bits s=hit&~unit(i);s;){
                int j=take(s);
                for(auto &r:P.get(i,j).ordinary)record(nv.ordinary,T.reduce(r.cost+f[j]),0);
                for(auto &r:P.get(i,j).bundle)record(nv.bundle,T.reduce(r.cost+f[j]),0);
            }
            missing(early,nv,max(h,d(i))<=target-2);
            for(int j=0;j<i;++j)if(d(j)<=target){
                if(!(hit&(unit(i)|unit(j))))continue;
                auto old=P.get(i,j);
                if((hit&unit(i)) && (hit&unit(j))){
                    if(h<=target-1 && min(d(i),d(j))<=target-1)missing(early,old,true);
                    record(old.ordinary,T.reduce(b[i]+b[j]+f[i]+f[j]-center),0);
                }
#ifdef ARMS
                auto extras=[&](int a,int y){
                    if(!(hit&unit(a)))return;
                    for(Bits zset=hit&~(unit(i)|unit(j));zset;){
                        int z=take(zset);
                        V delta=b[a]+f[a]+f[z]-center;
                        auto extend_one=[&](const Routes&source,Routes&out){
                            for(auto &r:source)for(Bits support:r.supports)if(!(support&unit(g.t[a].x))){
                                record(out,T.reduce(r.cost+delta),0);break;
                            }
                        };
                        extend_one(P.get(z,y).ordinary,old.ordinary);
                        extend_one(P.get(z,y).bundle,old.bundle);
                    }
                };
                extras(i,j);extras(j,i);
#endif
                missing(early,old,max(d(i),d(j))<=target-2);
            }
        }
        solve(T,early,[&](const System&sol){beads(sol,g,hit,center,f,b,h,live,0);});
    });
}

void check(const System&S,const Graph&g){
    if(lost)return;
    int dep=int(history.size()),m=int(g.t.size());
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
    if(stats.states%5000==0)stats.print();
#ifdef SKIM
    if(dep>=depth_cap)return;
#endif
    if(!m || dep>=depth_cap || stats.states>state_cap){
        lost=true;
        cout<<"OPEN "<<(m?"limit":"extinction")<<" depth "<<dep<<"\n";
        for(auto &[hit,split]:history)cout<<"hit "<<hit<<" split "<<split<<"\n";
        S.print();g.print();return;
    }
    need(m<24,"many terminals");
    Paths P(g,S);
#ifdef TRIAD
    if(three(g,S,P)){++triads;return;}
#endif
#ifdef PROFILES
    if(m>=2 && m<=4 && !visited.insert(profile(S,g,P)).second){++duplicate;return;}
#endif
#ifdef SMALL_FIRST
    for(int size=2;size<=m && !lost;++size)
#else
    for(int size=m;size>=2 && !lost;--size)
#endif
        for(Bits hit=1;hit<unit(m)&&!lost;++hit){
            if(popcount(hit)!=size)continue;
            int h=target+1,ones=0;
            for(int i=0;i<m;++i){
                int d=g.t[i].d+int((hit>>i)&1);
                h=min(h,d);
                ones+=int(d==1);
            }
#ifdef RESET_ONE
            if(ones>=2){++stats.resets;continue;}
#endif
            star(S,g,P,hit,h);
        }
}
int main(int argc,char**argv){
    try{
        if(argc>1)depth_cap=stoi(argv[1]);
        if(argc>2)state_cap=stoull(argv[2]);
        System S;Graph g;
        auto t=S.variable(),u=S.variable(),v=S.variable();
        need(S.exclude(t)&&S.exclude(u)&&S.exclude(v)&&S.exclude(u+v)
              &&S.exclude(u-t)&&S.exclude(v-t)&&S.exclude(u+v-t),"normal form");
#ifdef NOT_TWO
        need(S.exclude(t+t),"nonbinary");
#endif
#ifdef ONLY_TWO
        need(S.impose(t+t),"binary");
#endif
        g.add(u);g.add(v);g.add(V{});
        g.link(0,1,-u-v);g.link(1,2,V{});g.link(0,2,V{});
        for(int i=0;i<3;++i)g.t.push_back({i,1});
        check(S,g);
        stats.print();
#ifdef TRIAD
        cerr<<"triads "<<triads<<"\n";
#endif
#ifdef PROFILES
        cerr<<"profiles "<<visited.size()<<" repeats "<<duplicate<<"\n";
#endif
        cerr<<"max clauses "<<maximum<<" paths "<<walks<<"\n";
        if(lost)return 1;
        cout<<"symbolic branches exhausted\n";
    } catch (const exception&e){cerr<<"INCOMPLETE "<<e.what()<<"\n";return 2;}
}
