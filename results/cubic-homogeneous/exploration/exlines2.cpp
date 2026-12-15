#define main __oldmain
#include "circk4.cpp"
#undef main
int main(int argc,char**argv){
 Multi s;
 int path;
 array<int,4>l;
 while(cin>>l[0]>>l[1]>>l[2]>>l[3]){
    for(int u:l)cout<<u<<" ";cout<<": ";
    for(int m=3;m<=10;m++){
        auto v=l;
        do{
            for(int path=0;path<2;path++){
                int a=v[0],b=path?-v[0]-v[3]:v[1],c=path?-v[1]:v[2];
                for(int t=1;t<10*m;++t){if(((a+b)*t)%10==0&&(a+b)||((b+c)*t)%10==0&&(b+c)||!path&&((a+c)*t)%10==0&&(a+c))continue;
                    int X=(a*t%(10*m)+10*m)%(10*m),Y=(b*t%(10*m)+10*m)%(10*m),Z=(c*t%(10*m)+10*m)%(10*m);
                    if(((X%10)==0&&a)||((Y%10)==0&&b)||((Z%10)==0&&c))continue;
                    s.init(m,X,Y,Z,path);
                    if(!s.solve())continue;
                    cout<<" "<<m<<" path="<<path<<" v="<<a<<","<<b<<","<<c<<" t="<<t<<" w=";
                    for(int i=0;i<4*m;i++)cout<<s.val[i];goto next;
                }
            }
        }while(next_permutation(v.begin(),v.end()));
    }
    next:cout<<endl;
 }
}
