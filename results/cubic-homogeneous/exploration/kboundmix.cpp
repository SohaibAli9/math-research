#include <bits/stdc++.h>
using namespace std;
using Line=array<int,4>;
int good(Line x,int t,int p,int e=0){
 int a=0,b=0,c=0;int d=0,l=0,h=0;
 for(int y:x){
    int r=(t*y%p+p)%p;y=abs(y);
    a+=r>=e*y&&6*(r+e*y)<=p;
    b+=2*(r-e*y)>=p&&3*(r+e*y)<=2*p;
    c+=7*(r-e*y)>=3*p&&7*(r+e*y)<=4*p;
    bool ok=8*(r-e*y)>=3*p&&8*(r+e*y)<=5*p;
    d+=ok;l+=ok&&2*(r+e*y)<=p;h+=ok&&2*(r-e*y)>=p;
 }
 return (a>=2&&b>=1)||c>=3||(d>=3&&l&&h);
}
int main(){
 Line x;int total=0;map<int,int>val;
 while(cin>>x[0]>>x[1]>>x[2]>>x[3]){
    total++;
    int pred=0;
    for(int q=32;q<=8192;q*=2){
        bool ok=false;
        for(int i=1;i<q;i++){
            if(good(x,i,q,1)){ok=true;break;}
        }
        if(ok){pred=q/2;break;}
    }
    ++val[pred];
    if(!pred){for(int y:x)cout<<y<<" ";cout<<endl;}
 }
 for(auto [k,v]:val)cerr<<k<<" "<<v<<endl;
}
