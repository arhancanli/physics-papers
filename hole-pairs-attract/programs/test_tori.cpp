// TEST: exact diagonalisation of the t-J_z model with n holes on a small torus, ordinary Fock states (electrons ordered by site), Lanczos, one S^z sector. Floating point.
// usage: test_tori N(16|18) n nup iterations J:g ...    16 sites: 4x4; 18 sites: periods (3,3),(3,-3)
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <random>
#include <array>
using namespace std;
int main(int ac,char**av){int N=atoi(av[1]),n=atoi(av[2]),up=atoi(av[3]),IT=atoi(av[4]);vector<array<int,2>> st;map<array<int,2>,int> ix;auto red=[&](int x,int y)->array<int,2>{if(N==16)return {((x%4)+4)%4,((y%4)+4)%4};for(int a=-4;a<=4;a++)for(int b=-4;b<=4;b++){int u=x+3*a+3*b,v=y+3*a-3*b;if(v>=0&&v<3&&u>=0&&u<6)return {u,v};}puts("red");exit(1);};
  if(N==16){for(int x=0;x<4;x++)for(int y=0;y<4;y++)st.push_back({x,y});}else for(int x=0;x<6;x++)for(int y=0;y<3;y++)st.push_back({x,y});for(int i=0;i<N;i++)ix[st[i]]=i;vector<array<int,2>> bd;for(int i=0;i<N;i++){bd.push_back({i,ix[red(st[i][0]+1,st[i][1])]});bd.push_back({i,ix[red(st[i][0],st[i][1]+1)]});}
  int m=N-n;vector<uint32_t> hs;vector<int> hid(1u<<N,-1);for(uint32_t a=0;a<(1u<<N);a++)if(__builtin_popcount(a)==n){hid[a]=hs.size();hs.push_back(a);}vector<uint32_t> sp;vector<int> rk(1u<<m,-1);for(uint32_t s=0;s<(1u<<m);s++)if(__builtin_popcount(s)==up){rk[s]=sp.size();sp.push_back(s);}size_t D=sp.size(),DIM=D*hs.size();
  struct Hop{int from,to,p,p2,sg;};vector<Hop> hp;vector<int8_t> par(DIM);vector<int8_t> nb(hs.size());for(size_t i=0;i<hs.size();i++){uint32_t h=hs[i];auto pos=[&](int s,uint32_t hh){return s-__builtin_popcount(hh&((1u<<s)-1));};vector<array<int,2>> eb;for(auto&b:bd)if(!((h>>b[0])&1)&&!((h>>b[1])&1))eb.push_back({pos(b[0],h),pos(b[1],h)});nb[i]=eb.size();for(size_t r=0;r<D;r++){int c=0;for(auto&e:eb)c+=!(((sp[r]>>e[0])^(sp[r]>>e[1]))&1);par[i*D+r]=c;}
    for(auto&b:bd)for(int q=0;q<2;q++){int x=b[q],y=b[1-q];if(!((h>>x)&1)||((h>>y)&1))continue;uint32_t h2=(h^(1u<<x))|(1u<<y);int lo=min(x,y),hi=max(x,y),el=0;for(int z=lo+1;z<hi;z++)el+=!((h>>z)&1);int p=pos(y,h);int p2=pos(x,h2);hp.push_back({(int)i,hid[h2],p,p2,(el&1)?-1:1});}}
  for(int q=5;q<ac;q++){double J,g;sscanf(av[q],"%lf:%lf",&J,&g);vector<float> a(DIM),b(DIM,0.f),c(DIM);mt19937 R(5);double nn=0;for(auto&z:a){z=(int)(R()%2001)-1000;nn+=(double)z*z;}for(auto&z:a)z/=sqrt(nn);vector<double> al,be;double E=0;for(int it=0;it<IT;it++){for(size_t i=0;i<hs.size();i++)for(size_t r=0;r<D;r++)c[i*D+r]=(-J*(1+g)/4*(nb[i]-par[i*D+r])+J*(1-g)/4*par[i*D+r])*a[i*D+r];
      for(auto&h:hp){const float*v=&a[h.from*D];float*w=&c[h.to*D];float s=-h.sg;uint32_t lm=(1u<<h.p)-1,lm2=(1u<<h.p2)-1;for(size_t r=0;r<D;r++){uint32_t t=sp[r],bit=(t>>h.p)&1,u=(t&lm)|((t>>1)&~lm);u=(u&lm2)|((u&~lm2)<<1)|(bit<<h.p2);w[rk[u]]+=s*v[r];}}
      double A=0;for(size_t i=0;i<DIM;i++)A+=(double)a[i]*c[i];al.push_back(A);double B=0,bo=it?be.back():0;for(size_t i=0;i<DIM;i++){c[i]-=A*a[i]+bo*b[i];B+=(double)c[i]*c[i];}B=sqrt(B);be.push_back(B);for(size_t i=0;i<DIM;i++){b[i]=a[i];a[i]=c[i]/B;}
      double l=-200,hh=100;for(int t=0;t<60;t++){double e=(l+hh)/2,pv=1;int neg=0;for(size_t i=0;i<al.size();i++){pv=al[i]-e-(i?be[i-1]*be[i-1]/pv:0);neg+=pv<0;}if(neg)hh=e;else l=e;}E=hh;}
    printf("ED N %d holes %d up %d J %g g %g dim %zu steps %zu E-E0 %.5f\n",N,n,up,J,g,DIM,al.size(),E+J*(1+g)/4*2*N);fflush(stdout);}
  puts("RESULT done");}
