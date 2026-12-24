// Third, separately written program: SU(2) lattice gauge theory with a doublet of VARIABLE length, d = 4, unitary gauge, torus L^3 x T.
// Variables: rho_x = |phi_x| > 0 and W_b in SU(2).  Weight exp(-beta E) prod_x rho_x^3, E as in (8.1) of the paper:
//   E = sum_p s(W_p) + sum_{(x,y)} [ (m2/2)(rho_x-rho_y)^2 + m2 rho_x rho_y s(W_b) ] + lam sum_x (rho_x^2-1)^2 .
// Heat bath (Kennedy-Pendleton) for W, Metropolis for rho.
// "W"        zero-momentum correlation of rho_x rho_y W^a_b (the vector part of phi_x^* U_b phi_y)
// "H"        of rho_x^2, connected with the mean over the whole run (correct)
// "H old"    of rho_x^2, connected with the mean of each single configuration (biased, see Section 10.2 of the paper)
// Floating point, statistical errors (jackknife, 30 blocks): an illustration, not a part of the proofs.
// usage: mc_unitary_quartic beta m2 lam L T sweeps seed
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
using namespace std; typedef double D; struct Q{D a,b,c,d;};
static Q mul(Q x,Q y){return{x.a*y.a-x.b*y.b-x.c*y.c-x.d*y.d,x.a*y.b+x.b*y.a+x.c*y.d-x.d*y.c,x.a*y.c-x.b*y.d+x.c*y.a+x.d*y.b,x.a*y.d+x.b*y.c-x.c*y.b+x.d*y.a};}
static Q cj(Q x){return{x.a,-x.b,-x.c,-x.d};}
int main(int c,char**v){
 if(c<8){puts("usage: mc_unitary_quartic beta m2 lam L T sweeps seed");return 1;}
 D be=atof(v[1]),m2=atof(v[2]),lam=atof(v[3]);int L=atoi(v[4]),T=atoi(v[5]),N=atoi(v[6]);
 mt19937_64 R(atoi(v[7]));uniform_real_distribution<D>u(0,1);auto r=[&]{return 1-u(R);};
 int dim[4]={T,L,L,L},st[4]={L*L*L,L*L,L,1},V=T*L*L*L;vector<int>up(4*V),dn(4*V);
 for(int x=0;x<V;x++)for(int m=0;m<4;m++){int k=(x/st[m])%dim[m];up[4*x+m]=x+((k+1)%dim[m]-k)*st[m];dn[4*x+m]=x+((k+dim[m]-1)%dim[m]-k)*st[m];}
 vector<Q>U(4*V,Q{1,0,0,0});vector<D>h(V,1.);int th=N/10,nb=30,H2=T/2+1;
 vector<vector<D>>GW(nb,vector<D>(H2,0)),GH=GW,GO=GW;vector<D>cn(nb,0),mb(nb,0);D step=1.3/sqrt(be*(4*m2+8*lam)+1),acc=0,tot=0;
 for(int s=0;s<N;s++){
  for(int x=0;x<V;x++)for(int m=0;m<4;m++){D w=m2*h[x]*h[up[4*x+m]];Q A{w,0,0,0};
   for(int n=0;n<4;n++)if(n!=m){int xn=up[4*x+n],xm=up[4*x+m],y=dn[4*x+n];
    Q f=mul(U[4*x+n],mul(U[4*xn+m],cj(U[4*xm+n]))),g=mul(cj(U[4*y+n]),mul(U[4*y+m],U[4*up[4*y+m]+n]));A.a+=f.a+g.a;A.b+=f.b+g.b;A.c+=f.c+g.c;A.d+=f.d+g.d;}
   D k=sqrt(A.a*A.a+A.b*A.b+A.c*A.c+A.d*A.d),al=be*k,x0;
   for(;;){D cs=cos(2*M_PI*r());D de=-(log(r())+log(r())*cs*cs)/al,q=r();if(q*q<=1-de/2){x0=1-de;break;}}
   D ct=2*r()-1,ph=2*M_PI*r(),rr=sqrt(max(0.,1-x0*x0)),si=sqrt(max(0.,1-ct*ct));
   U[4*x+m]=mul(Q{x0,rr*si*cos(ph),rr*si*sin(ph),rr*ct},Q{A.a/k,A.b/k,A.c/k,A.d/k});}
  for(int rep=0;rep<3;rep++)for(int x=0;x<V;x++){D j=0;for(int m=0;m<4;m++){int y=dn[4*x+m];j+=h[up[4*x+m]]*U[4*x+m].a+h[y]*U[4*y+m].a;}
   auto E=[&](D p){return be*(4*m2*p*p-m2*p*j+lam*(p*p-1)*(p*p-1))-3*log(p);};
   D p=h[x]+step*(2*r()-1);tot++;if(p>0){D de=E(p)-E(h[x]);if(de<=0||r()<exp(-de)){h[x]=p;acc++;}}}
  if(s<th)continue;
  int b=min(nb-1,(int)((long)(s-th)*nb/(N-th)));cn[b]++;vector<D>W(T*9,0),O(T,0);
  for(int x=0;x<V;x++){int t=x/st[0];O[t]+=h[x]*h[x];for(int m=1;m<4;m++){Q q=U[4*x+m];D f=h[x]*h[up[4*x+m]];W[9*t+3*m-3]+=f*q.b;W[9*t+3*m-2]+=f*q.c;W[9*t+3*m-1]+=f*q.d;}}
  D mo=0;for(D z:O)mo+=z/T;mb[b]+=mo;
  for(int d=0;d<H2;d++){D a=0,z=0,y=0;for(int t=0;t<T;t++){int q=(t+d)%T;for(int k=0;k<9;k++)a+=W[9*t+k]*W[9*q+k];z+=(O[t]-1.*st[0])*(O[q]-1.*st[0]);y+=(O[t]-mo)*(O[q]-mo);}
   GW[b][d]+=a/(9.*V);GH[b][d]+=z/V;GO[b][d]+=y/V;}}
 auto me=[&](D a,D b,int d){D lo=1e-4,hi=8;for(int i=0;i<80;i++){D M=(lo+hi)/2;(cosh(M*(T/2.-d-1))/cosh(M*(T/2.-d))>b/a?lo:hi)=M;}return(lo+hi)/2;};
 printf("beta %g m2 %g lam %g L %d T %d sweeps %d seed %s | acc rho %.2f | tree M_W %.4f M_H %.4f\n",be,m2,lam,L,T,N,v[7],acc/tot,2*asinh(sqrt(m2)/2),2*asinh(sqrt(8*lam/m2)/2));
 const char*nm[3]={"W","H","H old"};
 for(int q=0;q<3;q++){auto&G=q==0?GW:q==1?GH:GO;printf(" %-6s",nm[q]);
  for(int d=0;d<3;d++){D A=0,B=0,C=0,S=0;for(int b=0;b<nb;b++){A+=G[b][d];B+=G[b][d+1];C+=cn[b];S+=mb[b]-cn[b]*st[0];}
   D mu=0,e=0,g0=0;vector<D>j(nb);bool bad=false;
   for(int b=0;b<nb;b++){D cc=C-cn[b],x=(A-G[b][d])/cc,y=(B-G[b][d+1])/cc;if(q==1){D z=(S-(mb[b]-cn[b]*st[0]))/cc;x-=z*z/st[0];y-=z*z/st[0];}
    if(!(x>0&&y>0&&y<x))bad=true;j[b]=bad?0:me(x,y,d);mu+=j[b]/nb;g0+=x/nb;}
   for(D x:j)e+=(x-mu)*(x-mu);
   if(bad)printf("  M(%d,%d) unusable",d,d+1);else printf("  M(%d,%d) %.4f(%.4f)",d,d+1,mu,sqrt(e*(nb-1)/nb));
   printf(" beta*g(%d) %.4f",d,be*g0);}
  puts("");}
 puts("RESULT ok");}
