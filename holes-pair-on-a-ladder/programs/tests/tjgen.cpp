// general t-J cluster, Lanczos. stdin: L ns nh twoSz / nb lines a b t J / L potentials for holes / L block labels / nblocks hole counts per block (-1 = free)
#include <cstdio>
#include <cmath>
#include <vector>
#include <random>
#include <cstdint>
using namespace std; typedef uint32_t u32;
int main(){ int L,nh,tsz; while(scanf("%d %d %d",&L,&nh,&tsz)==3){ int nb; scanf("%d",&nb); struct B{int a,b;double t,J;}; vector<B> bs(nb); for(auto&b:bs)scanf("%d %d %lf %lf",&b.a,&b.b,&b.t,&b.J); vector<double> mu(L); for(auto&z:mu)scanf("%lf",&z); vector<int> bl(L); for(auto&z:bl)scanf("%d",&z); int K; scanf("%d",&K); vector<int> cn(K); for(auto&z:cn)scanf("%d",&z);
 int ne=L-nh,nu=(ne+tsz)/2; vector<u32> hs; vector<int> hid(1u<<L,-1); for(u32 m=0;m<(1u<<L);m++) if(__builtin_popcount(m)==nh){ vector<int> c(K,0); for(int s=0;s<L;s++) if(m>>s&1) c[bl[s]]++; bool ok=true; for(int k=0;k<K;k++) if(cn[k]>=0&&cn[k]!=c[k]) ok=false; if(ok){hid[m]=hs.size();hs.push_back(m);} }
 vector<u32> ss; vector<int> sid(1u<<ne,-1); for(u32 m=0;m<(1u<<ne);m++) if(__builtin_popcount(m)==nu){sid[m]=ss.size();ss.push_back(m);} size_t NS=ss.size(),N=hs.size()*NS;
 auto app=[&](const vector<double>&x,vector<double>&y){ fill(y.begin(),y.end(),0.0); for(size_t hi=0;hi<hs.size();hi++){ u32 H=hs[hi]; auto pos=[&](int s){return s-__builtin_popcount(H&((1u<<s)-1));}; double*yy=&y[hi*NS]; const double*xx=&x[hi*NS]; double d=0; for(int s=0;s<L;s++) if(H>>s&1) d+=mu[s]; if(d!=0) for(size_t k=0;k<NS;k++) yy[k]+=d*xx[k];
   for(auto&b:bs){ bool ha=H>>b.a&1,hb=H>>b.b&1; if(ha&&hb)continue; if(!ha&&!hb){ if(b.J==0)continue; int p=pos(b.a),q=pos(b.b); u32 M=(1u<<p)|(1u<<q); for(size_t k=0;k<NS;k++){u32 s=ss[k],r=s&M; if(r&&r!=M) yy[k]+=-0.5*b.J*xx[k]+0.5*b.J*xx[sid[s^M]];} }
    else { if(b.t==0)continue; int from=ha?b.b:b.a,to=ha?b.a:b.b; u32 H2=(H|(1u<<from))&~(1u<<to); int h2=hid[H2]; if(h2<0)continue; int p=pos(from),q=to-__builtin_popcount(H2&((1u<<to)-1)); double amp=-b.t*(((p>q?p-q:q-p)&1)?-1:1); double*y2=&y[(size_t)h2*NS]; for(size_t k=0;k<NS;k++){u32 s=ss[k],e=s>>p&1,r=(s&((1u<<p)-1))|((s>>(p+1))<<p),lq=(1u<<q)-1,w=(r&lq)|(e<<q)|((r&~lq)<<1); y2[sid[w]]+=amp*xx[k];} } } } };
 mt19937 g(5); normal_distribution<double> nd; vector<double> q0(N,0),q1(N),w(N); double nr=0; for(auto&z:q1){z=nd(g);nr+=z*z;} nr=sqrt(nr); for(auto&z:q1)z/=nr; vector<double> al,be; double e=0,eo=1e9; for(int i=0;i<200&&i<(int)N;i++){ app(q1,w); double a=0; for(size_t k=0;k<N;k++)a+=q1[k]*w[k]; double b0=be.empty()?0:be.back(),b=0; for(size_t k=0;k<N;k++){w[k]-=a*q1[k]+b0*q0[k];b+=w[k]*w[k];} b=sqrt(b); al.push_back(a);
  if(i%5==4||b<1e-9||i==(int)N-1||i==199){ double lo=-300,hi=300; for(int z=0;z<70;z++){double m=(lo+hi)/2,d=1;int cnt=0; for(size_t k=0;k<al.size();k++){double bb=k?be[k-1]*be[k-1]:0; d=al[k]-m-(k?bb/(d==0?1e-300:d):0); if(d<0)cnt++;} if(cnt>=1)hi=m;else lo=m;} e=(lo+hi)/2; if(fabs(e-eo)<1e-10)break; eo=e; } if(b<1e-9)break; be.push_back(b); for(size_t k=0;k<N;k++){double z=w[k]/b;q0[k]=q1[k];q1[k]=z;} }
 printf("%.9f\n",e); fflush(stdout);} }
