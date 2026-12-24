// Certificate 2 for Lemma 4.5, written separately: symmetric basis with matrix elements sqrt(3), 2, sqrt(3), propagation of single vectors, long double.
// usage: energy_2 su3 | u3
#include <cstdio>
#include <cmath>
#include <cstring>
#include <vector>
#include <algorithm>
using namespace std; typedef long double R;
static int q,D,pw[4]; static const R am[4]={sqrtl(3.0L),2.0L,sqrtl(3.0L),0}; static inline int dig(int s,int i){return (s/pw[i])%q;}
struct Ent{int to;R v;}; static vector<vector<Ent>> op;
static void build(R kb,R h){for(int s=0;s<D;s++){op[s].clear();for(int i=0;i<4;i++){int a=dig(s,i);
  if(a<3)op[s].push_back({s+pw[i],h*am[a]/2}); if(a>=1&&a<=3)op[s].push_back({s-pw[i],h*am[a-1]/2});
  int j=(i+1)%4,b=dig(s,j);
  if(a<3&&b>=1&&b<=3)op[s].push_back({s+pw[i]-pw[j],kb*am[a]*am[b-1]/2});
  if(b<3&&a>=1&&a<=3)op[s].push_back({s-pw[i]+pw[j],kb*am[b]*am[a-1]/2});}}}
static void run(R kb,R h,int km,R&z,R&mm,R&rad){build(kb,h);rad=0;for(int s=0;s<D;s++){R t=0;for(auto&e:op[s])t+=e.v;rad=max(rad,t);}
 z=0;mm=0;vector<R>v(D),w(D),acc(D);for(int s=0;s<D;s++){fill(v.begin(),v.end(),0);v[s]=1;acc=v;
  for(int k=1;k<=km;k++){fill(w.begin(),w.end(),0);for(int a=0;a<D;a++)if(v[a]!=0)for(auto&e:op[a])w[e.to]+=v[a]*e.v;for(int a=0;a<D;a++){v[a]=w[a]/k;acc[a]+=v[a];}}
  z+=acc[s]; for(int i=0;i<4;i++){int a=dig(s,i); if(a<3)mm+=acc[s+pw[i]]*am[a]/2; if(a>=1&&a<=3)mm+=acc[s-pw[i]]*am[a-1]/2;}}}
int main(int c,char**g){bool su3=c>1&&!strcmp(g[1],"su3"); q=su3?6:4; pw[0]=1;for(int i=1;i<4;i++)pw[i]=pw[i-1]*q; D=pw[3]*q; op.resize(D);
 R K=su3?1.0L/3:5.0L/18,K0=su3?2.0L/15:1.0L/12,h=su3?1.8L:1.5L,need=su3?0.35669L:0.42685L;
 R z0,m0,r0,z,mm,r;run(3*K0,0,70,z0,m0,r0);run(K,h,90,z,mm,r);
 R t0=D*expl(71*logl(r0)-lgammal(72))*2,t=D*expl(91*logl(r)-lgammal(92))*2,m=mm/z/4,eps=1e-12L;
 R up=logl((z0+t0)*(1+eps))/4,dm=eps+6*t/z,low=(logl(z*(1-eps))-4*h*(m+dm)+8*K*(m-dm)*(m-dm))/4,E=(low-up)/(6*(K-K0));
 printf("Tr exp(3 K_0 H_4) %.9Lf Z_4 %.7Lf mu %.12Lf tails %.2Le %.2Le upper %.12Lf lower %.12Lf\n",z0,z,m,t0,t,up,low);
 printf("RESULT program 2 %s E* = %.7Lf >= %.5Lf %s\n",su3?"su3":"u3",E,need,E>=need?"PASS":"FAIL"); return E<need;}
