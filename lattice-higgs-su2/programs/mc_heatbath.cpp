// SU(2) lattice gauge theory with a doublet of fixed length, d = 4, unitary gauge, torus L^3 x T.
// Weight exp(-beta[sum_p s(W_p) + m2 sum_b s(W_b)]), s(W) = 1 - Re W, W a unit quaternion.
// Heat bath (Kennedy-Pendleton).  Measures the zero-momentum correlation of W^a_b, the a-th imaginary component of W_b.
// Floating point, statistical errors: an illustration, not a part of the proofs.
// usage: mc_heatbath beta m2 L T sweeps seed
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
using namespace std; typedef double D; struct Q{D a,b,c,d;};
static inline Q mul(const Q&x,const Q&y){return{x.a*y.a-x.b*y.b-x.c*y.c-x.d*y.d,x.a*y.b+x.b*y.a+x.c*y.d-x.d*y.c,x.a*y.c-x.b*y.d+x.c*y.a+x.d*y.b,x.a*y.d+x.b*y.c-x.c*y.b+x.d*y.a};}
static inline Q cj(const Q&x){return{x.a,-x.b,-x.c,-x.d};}
int L,T,V; vector<Q>U; vector<int>up,dn; mt19937_64 R; uniform_real_distribution<D> u01(0,1); static inline D r(){return 1-u01(R);}
int main(int c,char**v){D be=atof(v[1]),m2=atof(v[2]);L=atoi(v[3]);T=atoi(v[4]);int N=atoi(v[5]);R.seed(atoi(v[6]));V=L*L*L*T;U.assign(4*V,Q{1,0,0,0});up.resize(4*V);dn.resize(4*V);
 int dim[4]={T,L,L,L},st[4]={L*L*L,L*L,L,1};
 for(int x=0;x<V;x++)for(int m=0;m<4;m++){int xm=(x/st[m])%dim[m];up[4*x+m]=x+((xm+1)%dim[m]-xm)*st[m];dn[4*x+m]=x+((xm+dim[m]-1)%dim[m]-xm)*st[m];}
 int th=N/10,nb=20;vector<vector<D>>G(nb,vector<D>(T/2+1,0));vector<D>cnt(nb,0);D s1=0,sp=0,mn=1;long ns=0,big=0;
 for(int s=0;s<N;s++){
  for(int x=0;x<V;x++)for(int m=0;m<4;m++){Q A{m2,0,0,0};
   for(int n=0;n<4;n++)if(n!=m){int xn=up[4*x+n],xm=up[4*x+m],y=dn[4*x+n];
    Q f=mul(U[4*x+n],mul(U[4*xn+m],cj(U[4*xm+n])));Q g=mul(cj(U[4*y+n]),mul(U[4*y+m],U[4*up[4*y+m]+n]));
    A.a+=f.a+g.a;A.b+=f.b+g.b;A.c+=f.c+g.c;A.d+=f.d+g.d;}
   D k=sqrt(A.a*A.a+A.b*A.b+A.c*A.c+A.d*A.d);Q An{A.a/k,A.b/k,A.c/k,A.d/k};D al=be*k,x0;
   for(;;){D cs=cos(2*M_PI*r());D del=-(log(r())+log(r())*cs*cs)/al;D q=r();if(q*q<=1-del/2){x0=1-del;break;}}
   D ct=2*r()-1,ph=2*M_PI*r(),rr=sqrt(max(0.,1-x0*x0)),sth=sqrt(max(0.,1-ct*ct));
   U[4*x+m]=mul(Q{x0,rr*sth*cos(ph),rr*sth*sin(ph),rr*ct},An);}
  if(s<th)continue;int b=min(nb-1,(int)((long)(s-th)*nb/(N-th)));cnt[b]++;
  vector<D>W(T*9,0);
  for(int x=0;x<V;x++){int t=x/st[0];for(int m=0;m<4;m++){Q&q=U[4*x+m];s1+=1-q.a;ns++;if(q.a<0.5)big++;mn=min(mn,q.a);if(m){W[t*9+3*(m-1)]+=q.b;W[t*9+3*(m-1)+1]+=q.c;W[t*9+3*(m-1)+2]+=q.d;}}}
  for(int d=0;d<=T/2;d++){D z=0;for(int t=0;t<T;t++)for(int a=0;a<9;a++)z+=W[t*9+a]*W[((t+d)%T)*9+a];G[b][d]+=z/(9.*T*L*L*L);}
 }
 D M0=2*asinh(sqrt(m2)/2);printf("beta %g m2 %g L %d T %d sweeps %d  M0 %.4f  beta<s(U_b)> %.4f  P(ReU<1/2) %.2e min ReU %.3f\n",be,m2,L,T,N,M0,be*s1/ns,(D)big/ns,mn);
 // periodic tree-level correlator
 auto g0=[&](int d){D z=0;for(int w=-6;w<=6;w++)z+=exp(-M0*fabs(d+w*T));return z/(2*sinh(M0));};
 // jackknife on correlator and on effective mass from cosh with period T
 auto meff=[&](D a,D b,int d){D lo=1e-4,hi=8;for(int i=0;i<80;i++){D M=(lo+hi)/2;D q=cosh(M*(T/2.-d-1))/cosh(M*(T/2.-d));(q>b/a?lo:hi)=M;}return(lo+hi)/2;};
 for(int d=0;d<=min(5,T/2);d++){vector<D>j(nb),je(nb);D S=0,C=0,Sn=0;for(int b=0;b<nb;b++){S+=G[b][d];C+=cnt[b];if(d<T/2)Sn+=G[b][d+1];}
  D mu=0,me=0;for(int b=0;b<nb;b++){j[b]=be*(S-G[b][d])/(C-cnt[b]);mu+=j[b]/nb;if(d<T/2){je[b]=meff(S-G[b][d],Sn-G[b][d+1],d);me+=je[b]/nb;}}
  D e=0,ee=0;for(int b=0;b<nb;b++){e+=(j[b]-mu)*(j[b]-mu);ee+=(je[b]-me)*(je[b]-me);}
  printf(" t %d beta*g %.5f +- %.5f tree %.5f",d,mu,sqrt(e*(nb-1)/nb),g0(d));if(d<T/2)printf("  M_eff(t,t+1) %.4f +- %.4f",me,sqrt(ee*(nb-1)/nb));puts("");}
}
