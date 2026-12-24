// Exact diagonalisation of the t-J_z model on the torus with 4x4 sites, with the signs of ordinary fermions: E(n)-E(0), E(0) = -8 J(1+g).  Plausibility only: the theorems are for L >= 64.
// usage: test_tori UP DOWN J:g ...
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
#include <random>
using namespace std;typedef unsigned u32;int main(int ac,char**av){int nu=atoi(av[1]),nd=atoi(av[2]),n=16-nu-nd;vector<u32> K;for(u32 u=0;u<65536;u++)if(__builtin_popcount(u)==nu)for(u32 d=0;d<65536;d++)if(!(u&d)&&__builtin_popcount(d)==nd)K.push_back(u<<16|d);size_t N=K.size();vector<pair<int,int>> bo;for(int y=0;y<4;y++)for(int x=0;x<4;x++){bo.push_back({4*y+x,4*y+(x+1)%4});bo.push_back({4*y+x,4*((y+1)%4)+x});}
  for(int q=3;q<ac;q++){double J,g;sscanf(av[q],"%lf:%lf",&J,&g);vector<float> dg(N);for(size_t i=0;i<N;i++){u32 u=K[i]>>16,d=K[i]&65535;double e=0;for(auto&b:bo){int a=(u>>b.first&1)-(d>>b.first&1),c=(u>>b.second&1)-(d>>b.second&1);if(a&&c)e+=J*(a*c-g)/4;}dg[i]=e+J*(1+g)*8;}
    vector<double> v(N),w(N,0),al,be;mt19937 r(5);double s=0;for(auto&x:v){x=(r()/4294967296.-.5);s+=x*x;}for(auto&x:v)x/=sqrt(s);double beta=0,last=0,E=0;for(int it=0;it<160;it++){for(size_t i=0;i<N;i++){u32 u=K[i]>>16,d=K[i]&65535,oc=u|d;double t=dg[i]*v[i];for(auto&b:bo)for(int k=0;k<2;k++){int x=k?b.first:b.second,y=k?b.second:b.first;if((oc>>x&1)||!(oc>>y&1))continue;u32 mv=(1u<<x)|(1u<<y);u32 key=(u>>y&1)?((u^mv)<<16|d):(u<<16|(d^mv));int lo=min(x,y),hi=max(x,y);u32 btw=oc&((1u<<hi)-1)&~((1u<<(lo+1))-1);int sg=__builtin_popcount(btw)&1?1:-1;t+=sg*v[lower_bound(K.begin(),K.end(),key)-K.begin()];}w[i]=t-beta*w[i];}
        double a=0;for(size_t i=0;i<N;i++)a+=w[i]*v[i];double z=0;for(size_t i=0;i<N;i++){w[i]-=a*v[i];z+=w[i]*w[i];}al.push_back(a);beta=sqrt(z);be.push_back(beta);for(size_t i=0;i<N;i++){double x=w[i]/beta;w[i]=v[i];v[i]=x;}
        if(it%10==9){double lo=-40,hi=100;for(int k=0;k<60;k++){double m=(lo+hi)/2;int neg=0;double p=1;for(size_t i=0;i<al.size();i++){p=al[i]-m-(i?be[i-1]*be[i-1]/p:0);if(p==0)p=1e-300;neg+=p<0;}(neg>0?hi:lo)=m;}E=lo;if(fabs(E-last)<1e-7)break;last=E;}}
    printf("4x4 n %d up %d down %d J %g g %g states %zu: E(n)-E(0) = %.4f\n",n,nu,nd,J,g,N,E);fflush(stdout);}
  printf("RESULT done\n");return 0;}
