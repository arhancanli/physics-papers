// Test (4) of Appendix A.2: the two bounds of Theorem 2.2 in the three phases of the 4D Villain Z_N gauge theory (the model at J=0, Q=0, with one Gaussian per cell).
// B(h) = <F^2>/(L^3 M), F = sum over time-like plaquettes h_l * lifted angle; units: beta*B. usage: mc N beta L sweeps seed
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
using namespace std;
int main(int c,char**v){int N=atoi(v[1]);double be=atof(v[2]);int L=atoi(v[3]),S=atoi(v[4]);mt19937_64 g(atoi(v[5]));uniform_real_distribution<double>U(0,1);
 const double w=2*M_PI/N;vector<double>W(N),m1(N),m2(N);
 for(int q=0;q<N;q++){double a=0,b=0,d=0;for(int m=-30;m<=30;m++){double x=w*(q+N*m),e=exp(-be*x*x/2);a+=e;b+=e*x;d+=e*x*x;}W[q]=a;m1[q]=b/a;m2[q]=d/a-(b/a)*(b/a);}
 int V=L*L*L*L;int st[4]={1,L,L*L,L*L*L};auto up=[&](int s,int d){int x=(s/st[d])%L;return x==L-1?s-(L-1)*st[d]:s+st[d];};auto dn=[&](int s,int d){int x=(s/st[d])%L;return x==0?s+(L-1)*st[d]:s-st[d];};
 vector<int>a(4*V,0),u(4*V),D(4*V);for(int s=0;s<V;s++)for(int d=0;d<4;d++){u[4*s+d]=up(s,d);D[4*s+d]=dn(s,d);}
 auto md=[&](int x){x%=N;return x<0?x+N:x;};
 // direction 3 = time. static fields on links of direction 1: transverse cos(2 pi x0/L), longitudinal cos(2 pi (x1+1/2)/L)
 vector<double>hT(V),hL(V);for(int s=0;s<V;s++){hT[s]=sqrt(2.)*cos(2*M_PI*(s%L)/L);hL[s]=sqrt(2.)*cos(2*M_PI*((s/L)%L+.5)/L);}
 int th=S/5;const int nb=20;vector<double>bT(nb,0),bL(nb,0);vector<int>cnt(nb,0);
 for(int t=0;t<S+th;t++){
  for(int s=0;s<V;s++)for(int d=0;d<4;d++){int old=a[4*s+d];int nw=md(old+(U(g)<.5?1:-1)*(U(g)<.8?1:1+(int)(U(g)*(N/2))));double r=1;
   for(int e=0;e<4;e++)if(e!=d){int A=a[4*u[4*s+d]+e]-a[4*u[4*s+e]+d]-a[4*s+e];int s2=D[4*s+e];int B=-a[4*s2+d]-a[4*u[4*s2+d]+e]+a[4*s2+e];
     r*=W[md(nw+A)]/W[md(old+A)]*W[md(nw+B)]/W[md(old+B)];}
   if(U(g)<r)a[4*s+d]=nw;}
  if(t>=th){double fT=0,fL=0,vT=0,vL=0;for(int s=0;s<V;s++){int q=md(a[4*s+1]+a[4*u[4*s+1]+3]-a[4*u[4*s+3]+1]-a[4*s+3]);fT+=hT[s]*m1[q];fL+=hL[s]*m1[q];vT+=hT[s]*hT[s]*m2[q];vL+=hL[s]*hL[s]*m2[q];}
   int k=(long)(t-th)*nb/S;bT[k]+=fT*fT+vT;bL[k]+=fL*fL+vL;cnt[k]++;}}
 double T=0,T2=0,l=0,l2=0;for(int k=0;k<nb;k++){double x=be*bT[k]/cnt[k]/V,y=be*bL[k]/cnt[k]/V;T+=x;T2+=x*x;l+=y;l2+=y*y;}
 T/=nb;l/=nb;double kap2=4*pow(sin(M_PI/L),2);printf("N %d beta %.2f L %d  beta*B_T %.4f(%.4f)  beta*B_L %.4f(%.4f)  jump %.4f  jump/kappa^2 %.4f\n",N,be,L,T,sqrt((T2/nb-T*T)/(nb-1)),l,sqrt((l2/nb-l*l)/(nb-1)),l-T,(l-T)/kap2);}
