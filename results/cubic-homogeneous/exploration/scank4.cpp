#define main __oldmain
#include "circk4.cpp"
#undef main
int main(int argc,char**argv){
 Multi s;
 int path=atoi(argv[1]);
 for(int m=2;m<=atoi(argv[2]);m+=2){
    int total=0,ok=0;s.nodes=0;
    set<array<int,3>>seen;
    for(int x:{0,m/2})for(int y:{0,m/2})for(int z:{0,m/2}){
        if(!x&&!y&&!z)continue;
        if(!path&&x<y||!path&&y<z)continue;
        for(int a:{1,-1})for(int b:{2,-2})for(int c:{3,-3}){
            array<int,3>d={1,2,3};
            do{
                int X=(10*m+10*x+d[0]*a)%(10*m),Y=(10*m+10*y+d[1]*(b/2))%(10*m),Z=(10*m+10*z+d[2]*(c/3))%(10*m);
                s.init(m,X,Y,Z,path);
                ++total;
                if(!s.solve())continue;++ok;
                if(seen.insert({x,y,z}).second){
                    cout<<"m="<<m<<" angles="<<X<<","<<Y<<","<<Z<<" w=";
                    for(int i=0;i<4*m;i++)cout<<s.val[i];cout<<endl;
                }
            }while(next_permutation(d.begin(),d.end()));
        }
    }
    cerr<<"path="<<path<<" m="<<m<<" total="<<total<<" ok="<<ok<<" floor="<<seen.size()<<" nodes="<<s.nodes<<endl;
 }
}
