#define main __oldmain
#include "circk4.cpp"
#undef main
int main(int argc,char**argv){
 Multi s;
 for(int m=4;m<=14;m+=2){
    s.nodes=0;
    for(int q:{1,9}){
        int shift=m*5+q;
        s.init(m,shift,shift,shift,0);
        Multi t;
        t.init(m,m*5+10-q,m*5+10-q,m*5+10-q,0);
        for(int i=1;i<=3;i++)for(int j=0;j<m;j++)s.add(i*m+j,j,(i%3+1)*m+(j+m/2+1)%m,((i+1)%3+1)*m+(j+m/2-1)%m);
        if(s.solve()){
            cout<<"m="<<m<<" "<<q<<" w=";
            for(int i=0;i<4*m;i++)cout<<s.val[i];cout<<endl;
        }
    }
 }
}
