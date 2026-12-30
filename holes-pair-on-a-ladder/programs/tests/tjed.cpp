// exact diagonalisation (Lanczos, floating point) of the t-J model on a two-leg ladder with n rungs.
// site = 2*x + leg. H = -t sum P(c^+c+h.c.)P + J (S.S - nn/4)
// usage: tjed n per tl tp Jl Jp h twoSz [iters]
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <cstdint>
#include <random>
#include <sys/resource.h>
using namespace std; typedef uint32_t u32; typedef uint64_t u64;
int main(int c,char**v){ int n=atoi(v[1]),per=atoi(v[2]); double tl=atof(v[3]),tp=atof(v[4]),Jl=atof(v[5]),Jp=atof(v[6]); int h=atoi(v[7]),tsz=atoi(v[8]); int it=c>9?atoi(v[9]):120;
 int L=2*n,ne=L-h; if((ne+tsz)%2){printf("bad sz\n");return 1;} int nu=(ne+tsz)/2;
 vector<u32> hs; vector<int> hid(1u<<L,-1); for(u32 m=0;m<(1u<<L);m++) if(__builtin_popcount(m)==h){hid[m]=hs.size();hs.push_back(m);}
 vector<u32> ss; vector<int> sid(1u<<ne,-1); for(u32 m=0;m<(1u<<ne);m++) if(__builtin_popcount(m)==nu){sid[m]=ss.size();ss.push_back(m);}
 size_t NS=ss.size(),N=hs.size()*NS; if(N*8*3>280e6*1.0 && !getenv("BIG")){printf("too big %zu\n",N);return 2;}
 struct B{int a,b;double t,J;}; vector<B> bs; for(int x=0;x<n;x++){ bs.push_back({2*x,2*x+1,tp,Jp}); if(x+1<n||(per&&n>2)) for(int l=0;l<2;l++) bs.push_back({2*x+l,2*((x+1)%n)+l,tl,Jl}); }
 auto app=[&](const vector<double>&x,vector<double>&y){ fill(y.begin(),y.end(),0.0);
  for(size_t hi=0;hi<hs.size();hi++){ u32 H=hs[hi]; double*yy=&y[hi*NS]; const double*xx=&x[hi*NS];
   auto pos=[&](int s){return s-__builtin_popcount(H&((1u<<s)-1));};
   for(auto&b:bs){ bool ha=H>>b.a&1,hb=H>>b.b&1; if(ha&&hb)continue;
    if(!ha&&!hb){ if(b.J==0)continue; int p=pos(b.a),q=pos(b.b); u32 M=(1u<<p)|(1u<<q); for(size_t k=0;k<NS;k++){u32 s=ss[k],r=s&M; if(r&&r!=M){ yy[k]+=-0.5*b.J*xx[k]+0.5*b.J*xx[sid[s^M]]; } } }
    else { if(b.t==0)continue; int from=ha?b.b:b.a,to=ha?b.a:b.b; // electron from->to
      u32 H2=(H|(1u<<from))&~(1u<<to); int h2=hid[H2]; int p=pos(from); int q=to-__builtin_popcount(H2&((1u<<to)-1)); // new position
      int lo=min(p,q),hi2=max(p,q); double sg=((hi2-lo)&1)?-1:1; double amp=-b.t*sg; double*y2=&y[(size_t)h2*NS];
      for(size_t k=0;k<NS;k++){u32 s=ss[k]; u32 e=s>>p&1; u32 lowm=(1u<<p)-1; u32 r=(s&lowm)|((s>>(p+1))<<p); u32 lq=(1u<<q)-1; u32 w=(r&lq)|(e<<q)|((r&~lq)<<1); y2[sid[w]]+=amp*xx[k]; } } } } };
 mt19937 g(5); normal_distribution<double> nd; vector<double> q0(N,0),q1(N),w(N); double nr=0; for(auto&z:q1){z=nd(g);nr+=z*z;} nr=sqrt(nr); for(auto&z:q1)z/=nr;
 vector<double> al,be; double e=0,eo=1e9; for(int i=0;i<it&&i<(int)N;i++){ app(q1,w); double a=0; for(size_t k=0;k<N;k++)a+=q1[k]*w[k]; double b0=be.empty()?0:be.back(); double b=0; for(size_t k=0;k<N;k++){w[k]-=a*q1[k]+b0*q0[k];b+=w[k]*w[k];} b=sqrt(b); al.push_back(a);
   // lowest eigenvalue by bisection
   if(i%5==4||b<1e-9||i==it-1){ double lo=-200,hi=200; for(int z=0;z<70;z++){double m=(lo+hi)/2,d=1;int cnt=0; for(size_t k=0;k<al.size();k++){double bb=k?be[k-1]*be[k-1]:0; d=al[k]-m-(k?bb/(d==0?1e-300:d):0); if(d<0)cnt++;} if(cnt>=1)hi=m;else lo=m;} e=(lo+hi)/2; if(fabs(e-eo)<1e-9)break; eo=e; }
   if(b<1e-9)break; be.push_back(b); for(size_t k=0;k<N;k++){double z=w[k]/b;q0[k]=q1[k];q1[k]=z;} }
 printf("%.8f\n",e); return 0; }
