// Search for the boxes of program B in plain doubles.  No part of the proof.  usage: search_b 21.5 0.0125 W|F
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <vector>
#include <array>
#include <functional>
#include <algorithm>
using namespace std; typedef double D; static D US,Y0=17./64; static bool isF; static const int NG=16; static D gx[NG],gw[NG];
static void gl(){for(int i=0;i<NG;i++){D x=cos(M_PI*(i+.75)/(NG+.5)),pp;for(int it=0;it<60;it++){D p0=1,p1=x;for(int k=2;k<=NG;k++){D p2=((2*k-1)*x*p1-(k-1)*p0)/k;p0=p1;p1=p2;}pp=NG*(x*p1-p0)/(x*x-1);x-=p1/pp;}gx[i]=.5*(1-x);gw[i]=1/((1-x*x)*pp*pp);}}
struct Bx{D r1,r2,y1,y2;};
static D val(const Bx&b,D e0,D la,D nu,D v){ // lower estimate of T/e0 on the box
 bool sc=b.r1==0; D f=sc?cbrt(b.r2):1,t=f*f,R=b.r2,M0=-1e9,Mw=-1e9,z1=1,z2=1,cst=1e9,kb=6*b.y2*R*R/US; 
 if(!(e0>0&&la>0&&v>0&&v<=1)||(sc?e0*t>.66:e0>1)||(!isF&&!(nu>e0*1.0001)))return -9;
 for(int i=0;i<=8;i++){D r=b.r1+(b.r2-b.r1)*i/8.;if(r==0)continue;D s=sc?pow(r,2./3):1,y=b.y2;
  if(isF)M0=max(M0,r*(y/v-Y0*(1-v)*(1-v)/v-2+v+US/3)/s),Mw=1;
  else{D k=6*y*r*r/US,B=1+r*(y/v-2+v),G=r-r*r*(1-y),m=min(4*G*G+9*k,4*r*r);M0=max(M0,((1-2*r)*r*(v+y/v)+3*k*B+2*G+m)/s);Mw=max(Mw,(1-2*r)*(1-2*r)-m);}}
 if(sc)Mw=1; if(!isF){z1=1-2*b.r2;z2=1-2*b.r1+3*kb;}
 for(D r:{b.r1,b.r2})for(D y:{b.y1,b.y2}){D s=sc?cbrt(r):r;cst=min(cst,e0-(1-y)*s-.75*la*(1-r*(1-y))-(isF?0:2*nu*6*y*r/US));}
 D P; if(sc){D a=1-3*t*e0;P=(a>-1?acos(a)/f:M_PI/f);}else P=(1-3*e0>-1?acos(1-3*e0):M_PI);
 D X[NG],Wt[NG],o[NG],q[NG],w[NG];for(int i=0;i<NG;i++){D u=gx[i];X[i]=P*u*u;Wt[i]=gw[i]*2*u*P;o[i]=(1-cos(f*X[i]))/(3*t);q[i]=sc?X[i]*X[i]/6:o[i];w[i]=pow(sin(f*X[i])/f,2);}
 D J[2]={0,0};for(int i=0;i<NG;i++)for(int j=i;j<NG;j++)for(int k=j;k<NG;k++){D e=e0-o[i]-o[j]-o[k];if(e<=0)continue;D M=6*(M0+Mw*(q[i]+q[j]+q[k])),a=la*(w[i]+w[j]+w[k])/max(M,1e-9);D mu=(i==j&&j==k)?1:((i==j||j==k)?3:6);
  D W3=Wt[i]*Wt[j]*Wt[k]*mu/(M_PI*M_PI*M_PI);
  for(int zz=0;zz<2;zz++){D z=zz?z2:z1; if(zz&&z2==z1){J[1]=J[0];continue;} auto F=[&](D b0){D kk=2*sqrt(b0*a),l=isF?e+b0:2*nu-2*sqrt((nu-e)*(nu-b0)),x=l-kk*z;return b0*z+(x>0?x*x/(4*kk):0);};
   D lo=log(e*1e-3),hi=log(isF?e*300:min(nu*.999,e*300)),bs=1e300,bb=0;for(int r=0;r<3;r++){D st=(hi-lo)/6;for(int c=0;c<=6;c++){D x=lo+c*st,vv=F(exp(x));if(vv<bs)bs=vv,bb=x;}lo=bb-st;hi=bb+st;if(!isF)hi=min(hi,log(nu*.999));}
   J[zz]+=W3*bs;}}
 return (cst-max(J[0],J[1])/(sc?1:b.r1))/e0;}
typedef array<D,4> A4; static D ev(const Bx&b,const A4&a){D s=1;if(b.r1>0)s=1;D e0=exp(a[0]);if(b.r1>0)e0=min(e0,1.);return val(b,e0,exp(a[1]),e0*(1+exp(a[2])),1/(1+exp(-a[3])));}
static A4 nm(const Bx&b,A4 x0,D&best,int maxit){int n=isF?3:4;int id[4]={0,1,2,3};if(isF)id[2]=3;vector<A4>s(n+1,x0);vector<D>f(n+1);for(int i=0;i<n;i++)s[i+1][id[i]]+=.25;for(int i=0;i<=n;i++)f[i]=-ev(b,s[i]);
 for(int it=0;it<maxit;it++){vector<int>o(n+1);for(int i=0;i<=n;i++)o[i]=i;sort(o.begin(),o.end(),[&](int p,int q){return f[p]<f[q];});int w=o[n];if(f[w]-f[o[0]]<1e-5)break;A4 c{};for(int i=0;i<n;i++)for(int j=0;j<4;j++)c[j]+=s[o[i]][j]/n;auto pt=[&](D t){A4 r;for(int j=0;j<4;j++)r[j]=c[j]+t*(s[w][j]-c[j]);return r;};
  A4 r=pt(-1);D fr=-ev(b,r);if(fr<f[o[0]]){A4 e=pt(-2);D fe=-ev(b,e);if(fe<fr)s[w]=e,f[w]=fe;else s[w]=r,f[w]=fr;}else if(fr<f[o[n-1]])s[w]=r,f[w]=fr;else{A4 k=pt(.5);D fk=-ev(b,k);if(fk<f[w])s[w]=k,f[w]=fk;else for(int i=1;i<=n;i++){for(int j=0;j<4;j++)s[o[i]][j]=.5*(s[o[i]][j]+s[o[0]][j]);f[o[i]]=-ev(b,s[o[i]]);}}}
 int m=0;for(int i=0;i<=n;i++)if(f[i]<f[m])m=i;best=-f[m];return s[m];}
static D target;static long nb=0;
static void rec(Bx b,A4 x,int dep){D f0=ev(b,x),f;A4 y=x;f=f0;if(f0<target*1.3){y=nm(b,x,f,f0<-.3?90:60);}
 if(f>=target){D e0=exp(y[0]);if(b.r1>0)e0=min(e0,1.);printf("%c %.17g %.17g %.17g %.17g %.9g %.9g %.9g %.9g %.5f\n",isF?'F':'W',b.r1,b.r2,b.y1,b.y2,e0,exp(y[1]),e0*(1+exp(y[2])),1/(1+exp(-y[3])),f);nb++;fflush(stdout);return;}
 if(dep>30){printf("FAIL %g %g %g %g %g\n",b.r1,b.r2,b.y1,b.y2,f);fflush(stdout);return;}
 D rm=(b.r1+b.r2)/2,ym=(b.y1+b.y2)/2;Bx r1=b,r2=b,y1=b,y2=b;r1.r2=rm;r2.r1=rm;y1.y2=ym;y2.y1=ym;
 D gr=ev(r1,y)+ev(r2,y),gy=ev(y1,y)+ev(y2,y); if(b.r1==0)gr=-1,gy=0;
 if(gr>=gy){rec(r1,y,dep+1);rec(r2,y,dep+1);}else{rec(y1,y,dep+1);rec(y2,y,dep+1);}}
int main(int c,char**v){US=atof(v[1]);target=atof(v[2]);isF=v[3][0]=='F';gl();D ylo=isF?Y0:0; A4 x0={log(.8),log(.08),log(4.),1.};
 // own first box [0,1/1024] in scaled variables, then a geometric start grid
 D g[]={0,1./1024,1./512,1./256,1./128,1./64,3./128,1./32,3./64,1./16,3./32,1./8,3./16,1./4,5./16,3./8,7./16,1./2};int n=sizeof(g)/sizeof(D);
 for(int i=0;i+1<n;i++){A4 x=x0;D t=pow(g[i+1],2./3);if(i>0){x[0]=min(log(.9*t*1.),log(.95));x[1]=log(.08*t);}
  Bx b{g[i],g[i+1],ylo,1};D f;A4 y=nm(b,x,f,250);rec(b,y,0);fprintf(stderr,"%c rho<=%g boxes %ld start value %.4f\n",isF?'F':'W',g[i+1],nb,f);}}
