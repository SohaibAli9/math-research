// An edge with all but two labels. The two original endpoint labels are wild.
// Track coefficients of t in Z/oZ and ignore ordinary paths through those poles.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;

using Bits=uint64_t;
using Count=uint64_t;
constexpr int MAXV=55, MAXT=14;
constexpr int WILD=-1000000000;
Bits at(int i){return Bits(1)<<i;}
int pop(Bits &q){int x=countr_zero(q);q&=q-1;return x;}
int period=0, largest=0, maxDepth=0, maxWidth=0,maxOrder=0;
int depthLimit=12;
Count budget=200000,nodes=0,stars=0,candidates=0,paths=0,resets=0;
Count tree_reject=0;
Count triples=0;
unordered_set<string> registry;
Count reuses=0;
bool failed=false;
int norm(int64_t a){
    if(abs(a)>100000000)throw overflow_error("coefficient overflow");
    if(!period){largest=max(largest,int(abs(a)));return int(a);}
    return int((a%period+period)%period);
}
struct Values {
    int a[8]{},n=0;
    bool has(int x) const {return find(a,a+n,x)!=a+n;}
    void put(int x) {
        if(has(x))return;
        if(n==8)throw runtime_error("set capacity");
        a[n++]=x;
    }
    void remove(int x){
        for(int i=0;i<n;++i)if(a[i]==x){a[i]=a[--n];return;}
    }
    Values translated(int d)const{
        Values r;
        for(int i=0;i<n;++i)r.put(norm(a[i]+d));
        return r;
    }
    void meet(const Values &s){
        for(int i=n-1;i>=0;--i)if(!s.has(a[i]))remove(a[i]);
    }
    Values minus(const Values &s)const{
        Values r;
        for(int i=0;i<n;++i)for(int j=0;j<s.n;++j)r.put(norm(a[i]-s.a[j]));
        return r;
    }
    const int* begin()const{return a;}
    const int* end()const{return a+n;}
};
Values holes(int base){
    Values v;v.put(base);v.put(norm(base+1));return v;
}
using Chart=Values[MAXT][MAXT];
Values differences(const Chart &r,int i,int j,Bits alive){
    Bits q=alive&~(at(i)|at(j));
    int z=pop(q);
    Values v=r[i][z].minus(r[j][z]);
    while(q && v.n){
        z=pop(q);
        v.meet(r[i][z].minus(r[j][z]));
    }
    return v;
}
bool tree_possible(Chart &r,Bits alive){
    if(popcount(alive)<=3)return true;
    for(Bits q=alive;q;){
        int i=pop(q);
        for(Bits rest=q;rest;){
            int j=pop(rest);
            for(int t:differences(r,i,j,alive)){
                Values save[MAXT];
                Bits other=alive&~(at(i)|at(j));
                for(Bits bits=other;bits;){
                    int z=pop(bits);
                    save[z]=r[i][z];
                    r[i][z].meet(r[j][z].translated(t));
                    r[z][i]=r[i][z];
                }
                bool ok=tree_possible(r,alive^at(j));
                for(Bits bits=other;bits;){
                    int z=pop(bits);
                    r[i][z]=r[z][i]=save[z];
                }
                if(ok)return true;
            }
        }
    }
    return false;
}

Bits adj[MAXV]{};
int vertex[MAXV]{},edgecost[MAXV][MAXV]{};
void link(int u,int v,int e){
    if(adj[u]&at(v))throw runtime_error("duplicate edge");
    adj[u]|=at(v);adj[v]|=at(u);edgecost[u][v]=edgecost[v][u]=norm(e);
}
void remove_edge(int u,int v){
    adj[u]&=~at(v);adj[v]&=~at(u);
}
struct Route{Bits support;int cost;bool special;};
#ifdef CACHE
struct Record{
    bool complement=false;
    vector<int> elems;
    void put(int w,bool special){
        if(special){
            int z=norm(w+1);
            if(complement)erase_if(elems,[&](int a){return a!=w && a!=z;});
            else{
                auto old=move(elems);elems.clear();complement=true;
                if(find(old.begin(),old.end(),w)==old.end())elems.push_back(w);
                if(find(old.begin(),old.end(),z)==old.end())elems.push_back(z);
            }
        }else if(complement)erase(elems,w);
        else if(find(elems.begin(),elems.end(),w)==elems.end())elems.push_back(w);
    }
    void write(string&key,int shift) {
        if(elems.size()>100)throw runtime_error("profile size");
        key+=char(elems.size()+128*complement);
        for(int&v:elems)v=norm(v+shift);
        sort(elems.begin(),elems.end());
        for(int v:elems){
            if(abs(v)>120)throw runtime_error("profile range");
            key+=char(v);
        }
    }
};
#endif
struct Trace{Bits hit;int g;vector<int>f,b;};
vector<Trace> history;
void collect(int x,int y,Bits seen,int val,bool special,vector<Route>&routes){
    if(x==y){
        if(special || !(seen&3)){
            ++paths;
            routes.push_back({seen,val,special});
        }
        return;
    }
    for(Bits q=adj[x]&~seen;q;){
        int z=pop(q);
        collect(z,y,seen|at(z),norm(val+edgecost[x][z]+vertex[z]),special||(x<2&&z<2),routes);
    }
}

struct Frame {
    int dep=0,n=0,m=0;
    int x[MAXT]{},d[MAXT]{};
    Values r[MAXT][MAXT];
    Chart delta;
    Bits hit=0,keep=0;
    int g=0,h=0,f[MAXT]{},b[MAXT]{};
    Values direct[MAXT],choices[MAXT];
#ifdef PRECUT
    // At most one path of a disjoint pair can traverse the special edge.
    vector<Route> routes_at[MAXT][MAXT];
    Chart base,extra;
    const vector<Route>& options(int i,int j)const{
        return i>j?routes_at[i][j]:routes_at[j][i];
    }
#ifdef CACHE
    string key(){
        string out;out.reserve(256);
        int t[MAXT]{};
        int h=norm(-vertex[x[0]]);
        out+=char(m);
        for(int i=1;i<m;++i)t[i]=norm(-h-r[i][0].a[0]);
        for(int i=0;i<m;++i){
            out+=char(d[i]);
            int y=norm(vertex[x[i]]+2*t[i]+h);
            if(abs(y)>120)throw runtime_error("profile label");
            out+=char(x[i]<2?127:y);
        }
        for(int i=1;i<m;++i)for(int j=0;j<i;++j){
            Bits left=(at(m)-1)^at(i)^at(j);
            for(Bits avoid=left;;avoid=(avoid-1)&left){
                Bits z=0;
                for(Bits q=avoid;q;)z|=at(x[pop(q)]);
                Record c;
                for(auto &a:options(i,j))if(!(a.support&z))c.put(a.cost,a.special);
                c.write(out,h+t[i]+t[j]);
                if(!avoid)break;
            }
            for(int u=i+1;u<m;++u)for(int v=0;v<u;++v)if(v!=i&&v!=j){
                Bits other=left^at(u)^at(v);
                for(Bits avoid=other;;avoid=(avoid-1)&other){
                    Bits z=0;
                    for(Bits q=avoid;q;)z|=at(x[pop(q)]);
                    Record c;
                    for(auto &a:options(i,j))if(!(a.support&z))
                        for(auto &b:options(u,v))if(!(b.support&(z|a.support)))
                            c.put(norm(a.cost+b.cost),a.special||b.special);
                    c.write(out,2*h+t[i]+t[j]+t[u]+t[v]);
                    if(!avoid)break;
                }
            }
        }
        return out;
    }
#endif
    bool full_before_labels(){
        for(Bits high=keep;high;){
            int i=pop(high);
            for(Bits low=high;low;){
                int j=pop(low);
                Values remain=r[i][j];
                Bits available=hit&~(at(i)|at(j));
                for(Bits pa=available;pa;){
                    int p=pop(pa);
                    for(Bits qa=available^at(p);qa;){
                        int q=pop(qa);
                        int delta=norm(f[p]+f[q]-g);
                        for(auto &left:options(i,p))for(auto &right:options(j,q)){
                            if(left.support&right.support)continue;
                            int t=norm(left.cost+right.cost+delta);
                            if(left.special||right.special)remain.meet(holes(t));
                            else remain.remove(t);
                            if(!remain.n)return true;
                        }
                    }
                }
                base[i][j]=base[j][i]=remain;
            }
        }
        return false;
    }
    bool full_after_label(int i,int w){
        for(Bits q=keep&~at(i);q;){
            int j=pop(q);
            Values now=base[i][j];
            if(w!=WILD){
                for(Bits t=hit&~(at(i)|at(j));t;){
                    int z=pop(t);
                    int delta=norm(f[i]+w+f[z]-g);
                    if(x[i]<2 || w!=vertex[x[i]])now.meet(r[z][j].translated(delta));
                    else for(auto &u:options(z,j))if(!(u.support&at(x[i]))){
                        int c=norm(u.cost+delta);
                        if(u.special)now.meet(holes(c));
                        else now.remove(c);
                        if(!now.n)return true;
                    }
                    if(!now.n)return true;
                }
            }
            extra[i][j]=now;
            if(j<i && (hit&at(j))){
                now.meet(extra[j][i]);
                if(w!=WILD && b[j]!=WILD)now.remove(norm(w+b[j]+f[i]+f[j]-g));
                if(!now.n)return true;
            }
        }
        return false;
    }
#endif
    void show(){
        cerr<<"active";
        for(int i=0;i<m;++i)cerr<<" "<<x[i]<<"/"<<d[i];
        cerr<<"\n";
        for(int i=0;i<n;++i){
            cerr<<i<<":"<<vertex[i];
            for(Bits q=adj[i];q;){
                int j=pop(q);
                if(j>i)cerr<<" ->"<<j<<":"<<edgecost[i][j];
            }
            cerr<<"\n";
        }
        for(int i=1;i<m;++i)for(int j=0;j<i;++j){
            cerr<<j<<","<<i<<":";
            for(int y:r[i][j])cerr<<" "<<y;
            cerr<<"\n";
        }
    }
    void stop(string reason){
        failed=true;
        cerr<<"OPEN "<<reason<<" depth "<<dep<<"\n";
        for(auto &z:history){
            cerr<<"hit "<<z.hit<<" g "<<z.g<<" f,b ";
            for(size_t i=0;i<z.f.size();++i)if(z.hit&at(i))cerr<<" "<<z.f[i]<<","<<z.b[i];
            cerr<<"\n";
        }
        show();
    }
    bool shield(int i,int j,Bits excluded){
        if(min(d[i],d[j])>2)return false;
        Bits low=0;
        for(int a=0;a<m;++a)if(d[a]<=2)low|=at(x[a]);
        low&=~excluded;
        while(low){
            int root=pop(low);
            Bits vis=at(root),q=vis,near=0;
            while(q){
                int v=pop(q);
                near|=adj[v];
                Bits add=adj[v]&~(vis|excluded);
                vis|=add;q|=add;
            }
            if((near&at(x[i]))&&(near&at(x[j])))return true;
            low&=~vis;
        }
        return false;
    }
    bool masks(){
        vector<Route> routes;
        for(int i=1;i<m;++i)for(int j=0;j<i;++j){
            routes.clear();
            collect(x[i],x[j],at(x[i]),vertex[x[i]],false,routes);
            bool start=true;
            Values out;
            for(auto &q:routes)if(q.special){
                if(start){out=holes(q.cost);start=false;}
                else out.meet(holes(q.cost));
                if(!out.n)return false;
            }
            if(start)throw runtime_error("missing special path");
            for(auto &q:routes)if(!q.special)out.remove(q.cost);
            if(!out.n)return false;
            if(out.n==1){
                if(max(d[i],d[j])<=1)return false;
                if(min(d[i],d[j])<=2){
                    for(auto &q:routes)if(q.special)for(auto &u:routes){
                        if(u.special){
                            auto z=holes(q.cost);z.meet(holes(u.cost));
                            if(z.n==2)continue;
                        }else if(!holes(q.cost).has(u.cost))continue;
                        if(shield(i,j,q.support|u.support))return false;
                    }
                }
            }
            r[i][j]=r[j][i]=out;
#ifdef PRECUT
            routes_at[i][j]=routes;
#endif
        }
#ifdef TRIAD
        for(int z=0;z<m;++z)if(d[z]<=2 && x[z]>=2)
            for(int i=1;i<m;++i)for(int j=0;j<i;++j){
                if(z==i||z==j||min(d[i],d[j])>2)continue;
                if(r[i][j].n!=1||r[i][z].n!=1||r[j][z].n!=1)continue;
                if(norm(vertex[x[z]]-r[i][z].a[0]-r[j][z].a[0]+r[i][j].a[0])==0){
                    ++triples;return false;
                }
                bool start=true;Values v;
                for(auto &a:options(i,j))if(a.special && !(a.support&at(x[z]))){
                    if(start){v=holes(a.cost);start=false;}
                    else v.meet(holes(a.cost));
                }
                if(start)continue;
                for(auto &a:options(i,j))if(!a.special && !(a.support&at(x[z])))v.remove(a.cost);
                if(v.n<=1){++triples;return false;}
            }
#endif
        return true;
    }
    void apply(){
        ++candidates;
        Frame t;
        t.n=n+1;t.dep=dep+1;vertex[n]=g;
        int ext[MAXT];
        for(int i=0;i<m;++i){
            int y=x[i];
            if(hit&at(i)){
                if((keep&at(i)) && b[i]!=WILD && (y<2||vertex[y]!=b[i])){
                    y=t.n++;
                    vertex[y]=b[i];
                    link(x[i],y,-b[i]);
                }
                link(y,n,f[i]-g);
            }
            if(keep&at(i)){
                t.x[t.m]=y;t.d[t.m++]=d[i]+int(bool(hit&at(i)));
            }
            ext[i]=y;
        }
        t.x[t.m]=n;t.d[t.m++]=h;
        if(t.masks()){
            history.push_back({hit,g,vector<int>(f,f+m),vector<int>(b,b+m)});
            t.search();
            history.pop_back();
        }
        for(int i=0;i<m;++i)if(hit&at(i)){
            remove_edge(ext[i],n);
            if(ext[i]!=x[i])remove_edge(x[i],ext[i]);
        }
    }
    void choose(Bits rem){
        if(!rem){apply();return;}
        int i=pop(rem);
        for(int w:choices[i]){
            if(failed)return;
            if(w!=WILD){
                Values possible=direct[i];possible.remove(norm(f[i]+w));
                if(!possible.n)continue;
                bool ok=true;
                for(Bits q=keep&hit&(at(i)-1);q;){
                    int j=pop(q);
                    if(b[j]==WILD)continue;
                    if(r[i][j].n==1 && r[i][j].has(norm(f[i]+f[j]+w+b[j]-g))){ok=false;break;}
                }
                if(!ok)continue;
            }
#ifdef PRECUT
            if(full_after_label(i,w))continue;
#endif
            b[i]=w;
            choose(rem);
        }
    }
    void star(){
        for(Bits q=hit;q;){
            int i=pop(q);
            for(Bits s=q;s;){
                int j=pop(s);
                if(!r[i][j].has(norm(g-f[i]-f[j])))return;
                if(h<=2 && max(d[i],d[j])<=2 && min(d[i],d[j])<=1 && r[i][j].n==1)return;
            }
        }
        ++stars;
        if(h>3){stop("extinction");return;}
        for(Bits q=keep;q;){
            int i=pop(q);
            Bits a=hit&~at(i);
            int k=pop(a);
            auto T=r[i][k].translated(f[k]);
            while(a){
                int z=pop(a);T.meet(r[i][z].translated(f[z]));
            }
            if(!T.n || (T.n==1 && d[i]+int(bool(hit&at(i)))<=1 && h<=1))return;
            direct[i]=T;
        }
        for(Bits q=keep&hit;q;){
            int i=pop(q);
#ifdef SEALED
            // A singleton at an original pole would be an ignored path.
            if(x[i]<2){choices[i]={};choices[i].put(WILD);continue;}
#endif
            Values options;bool first=true;
            for(Bits marks=keep&~at(i);marks;){
                int j=pop(marks);
                for(Bits ports=hit&~(at(i)|at(j));ports;){
                    int z=pop(ports);
                    auto possible=r[i][j].minus(r[z][j]).translated(norm(g-f[i]-f[z]));
                    if(first){options=possible;first=false;}
                    else options.meet(possible);
                }
            }
            if(first){stop("uncontrolled label");return;}
            options.put(x[i]<2?WILD:vertex[x[i]]);
            choices[i]=options;
        }
#ifdef PRECUT
        if(full_before_labels())return;
#endif
        choose(keep&hit);
    }
    void gains(Bits rem,int firstseed,int p,int q){
        if(failed)return;
        if(rem){
            int i=pop(rem);
            for(int y:r[firstseed][i]){
                f[i]=y;
                gains(rem,firstseed,p,q);
            }
            return;
        }
        int saved[MAXT];copy(f,f+m,saved);
        Values centers;
        if(q<0){
            Bits other=(at(m)-1)&~hit;
            if(!other){stop("no third mark");return;}
            int y=pop(other);
            centers=r[firstseed][y].minus(r[p][y]).translated(f[p]);
        }else{
            for(int y:r[p][q])centers.put(norm(f[p]+f[q]-y));
        }
        for(int y:centers){
            if(failed)return;
            g=y;
            for(Bits a=hit&~at(firstseed);a;){
                int i=pop(a);f[i]=norm(g-saved[i]);
            }
            star();
        }
        copy(saved,saved+m,f);
    }
    void choose_gains(Bits rem,Values centers){
        if(failed)return;
        if(!rem){
            for(int v:centers){
                if(failed)return;
                g=v;
                star();
            }
            return;
        }
        int j=pop(rem);
        Bits assigned=hit&(at(j)-1);
        int i=countr_zero(assigned);
        for(int v:delta[i][j]){
            f[j]=v;
            Values now=r[i][j].translated(v);
            if(centers.n)now.meet(centers);
            for(Bits rest=assigned^at(i);rest&&now.n;){
                int w=pop(rest);
                if(!delta[w][j].has(norm(v-f[w]))){now.n=0;break;}
                now.meet(r[w][j].translated(norm(v+f[w])));
            }
            if(now.n)choose_gains(rem,now);
        }
    }
    void search(){
        ++nodes;
#ifdef CACHE
        if(m<=CACHE){
            if(m>5)throw runtime_error("third matching missing");
            if(!registry.insert(key()).second){++reuses;return;}
        }
#endif
#ifdef PROJECT
        if(m>PROJECT){
            int wh[MAXT],dh[MAXT],newm=0;
            for(int dd=1;dd<=3;++dd)for(int j=0;j<m;++j)if(d[j]==dd && newm<PROJECT){
                wh[newm]=x[j];dh[newm++]=d[j];
            }
            copy(wh,wh+newm,x);copy(dh,dh+newm,d);
            m=newm;
            if(!masks())return;
        }
#endif
        maxDepth=max(maxDepth,dep);maxWidth=max(maxWidth,m);maxOrder=max(maxOrder,n);
        if(nodes%50000==0)cerr<<"progress "<<nodes<<" depth "<<maxDepth<<" width "<<maxWidth<<" profiles "<<registry.size()<<" reuses "<<reuses<<" triads "<<triples<<" first "<<(history.empty()?0:history.front().hit)<<"\n";
        if(nodes>budget||dep>=depthLimit||m+2>MAXT||n+m+2>=MAXV){stop("limit");return;}
#ifdef TREE
        if(!tree_possible(r,at(m)-1)){++tree_reject;return;}
#endif
#ifndef SIMPLE
        if(m<3){stop("two terminals");return;}
        for(int i=0;i<m;++i)for(int j=0;j<i;++j)
            delta[j][i]=differences(r,j,i,at(m)-1);
#endif
        for(Bits a=at(m)-1;a&&!failed;--a){
            if(popcount(a)<2)continue;
            hit=a;keep=0;h=4;int one=0;
            for(int i=0;i<m;++i){
                int bnd=d[i]+int(bool(hit&at(i)));h=min(h,bnd);
                if(bnd<=3)keep|=at(i);
                if(bnd==1)++one;
            }
            if(one>=2){++resets;continue;}
            Bits select=a;
#ifdef SIMPLE
            int first=pop(select),p=countr_zero(select);
            Bits more=select&~at(p);
            int q=more?countr_zero(more):-1;
            f[first]=0;
            gains(select,first,p,q);
#else
            int first=pop(select);
            f[first]=0;
            choose_gains(select,{});
#endif
        }
    }
};
int main(int argc,char**argv){
    try{
        if(argc>1)period=stoi(argv[1]);
        if(argc>2)depthLimit=stoi(argv[2]);
        if(argc>3)budget=stoull(argv[3]);
        if(period==1||period<0)throw runtime_error("invalid order");
        Frame f;f.n=f.m=3;
        for(int i=0;i<3;++i){f.x[i]=i;f.d[i]=1;}
        link(0,1,0);link(1,2,0);link(0,2,0);
        if(f.masks())f.search();
        cout<<"o="<<period<<" fail="<<failed<<" nodes="<<nodes<<" stars="<<stars<<" experiments="<<candidates
            <<" paths="<<paths<<" maxAbs="<<largest<<" depth="<<maxDepth<<" width="<<maxWidth<<" order="<<maxOrder<<" resets="<<resets<<" tree="<<tree_reject<<" profiles="<<registry.size()<<" reused="<<reuses<<"\n";
        return int(failed);
    }catch(const exception&e){cerr<<e.what()<<"\n";return 2;}
}
