#define main __oldmain
#include "kbound.cpp"
#undef main
int main(int argc,char**argv){
 int all=0,neg=0,cand=0,maxg=0;
 vector<Line> lines;
 Line x;
 while(cin>>x[0]>>x[1]>>x[2]>>x[3])lines.push_back(x);
 for(int p=2;p<=atoi(argv[1]);p++){
    bool prime=true;for(int i=2;i*i<=p;++i)if(p%i==0)prime=false;
    if(!prime)continue;
    int bad=0,t=0;
    set<Line> exc;
    for(auto line:lines){
        auto x=line;
        for(auto&y:x)y=(y%p+p)%p;
        bool ok=false;
        for(int i=1;i<p;++i)if(good(x,i,p)){ok=true;break;}
        if(ok)continue;
        ++t;Line best={p,p,p,p};
        for(int j=1;j<p;++j){
            Line a=x;for(auto&u:a)u=u*j%p;
            if(find(a.begin(),a.end(),1)==a.end())continue;
            sort(a.begin(),a.end());best=min(best,a);
        }
        exc.insert(best);
    }
    bad=exc.size();all+=bad;
    if(p<60||p>=1015||p%20<=2){
        cerr<<"p="<<p<<" raw="<<t<<" orbits="<<bad<<endl;
    }
    for(auto a:exc){cout<<p;for(auto y:a)cout<<" "<<y;cout<<endl;}
 }
 cerr<<"total="<<all<<endl;
}
