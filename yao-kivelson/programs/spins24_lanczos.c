// 2x2 star-lattice torus, 24 spins, straight from the spin Hamiltonian (1.1) with real vectors of length 2^24. Lanczos.
// argv: J J' mode ; mode 0 = whole space, 1 = all chirality products chi_0 chi_t = +1 and every twelve-gon operator prod K = sgn (argv[4])
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
#include <string.h>
#define N 24
#define D (1u<<N)
typedef unsigned u; static int nb,bj[36],bk[36],bc[36]; static double J,Jp,bv[36];
static int c(int i,int j){return ((i%2+2)%2)*2+(j%2+2)%2;}
static void Hm(const double*x,double*y){ memset(y,0,8ul*D);
 for(int b=0;b<36;b++){u m=(1u<<bj[b])|(1u<<bk[b]);int J1=bj[b],K1=bk[b];double v=bv[b];
  for(u s=0;s<D;s++){int d=((s>>J1)^(s>>K1))&1; if(bc[b]==2) y[s]+=v*(d?-1:1)*x[s]; else if(bc[b]==0) y[s]+=v*x[s^m]; else y[s]+=v*(d?1:-1)*x[s^m];}}}
typedef struct{u fx,z;double complex ph;}P;                               // operator ph * X^fx Z^z  (Z first)
static P one(int site,int col){P p={0,0,1}; if(col==0)p.fx=1u<<site; else if(col==2)p.z=1u<<site; else {p.fx=p.z=1u<<site;p.ph=I;} return p;}   // sigma^y = i X Z
static P mul(P a,P b){P r; r.fx=a.fx^b.fx; r.z=a.z^b.z; r.ph=a.ph*b.ph*(__builtin_popcount(a.z&b.fx)&1?-1:1); return r;}
static void proj(P p,int sg,double*x,double*t){double ph=creal(p.ph); if(fabs(cimag(p.ph))>1e-9){puts("imaginary operator");exit(1);}
 for(u s=0;s<D;s++) t[s^p.fx]=ph*(__builtin_popcount(s&p.z)&1?-1:1)*x[s]; for(u s=0;s<D;s++) x[s]=.5*(x[s]+sg*t[s]);}
static int neg(int n,double*a,double*b,double e){int c=0;double q=1;for(int i=0;i<n;i++){q=a[i]-e-(i?b[i-1]*b[i-1]/q:0); if(q==0)q=1e-300; if(q<0)c++;}return c;}
int main(int ac,char**av){J=atof(av[1]);Jp=atof(av[2]);int mode=atoi(av[3]),sg=ac>4?atoi(av[4]):1;
 for(int q=0;q<4;q++)for(int o=0;o<6;o+=3){int a=6*q+o; int e[3][3]={{a,a+2,1},{a+2,a+1,0},{a+1,a,2}}; for(int r=0;r<3;r++){bj[nb]=e[r][0];bk[nb]=e[r][1];bc[nb]=e[r][2];bv[nb++]=J;}}
 for(int i=0;i<2;i++)for(int j=0;j<2;j++){int q=c(i,j); int e[3][2]={{6*q,6*c(i,j-1)+3},{6*q+1,6*c(i-1,j)+4},{6*q+2,6*q+5}}; for(int r=0;r<3;r++){bj[nb]=e[r][0];bk[nb]=e[r][1];bc[nb]=r;bv[nb++]=Jp;}}
 P chi[8],W[4]; for(int t=0;t<8;t++) chi[t]=mul(mul(one(3*t,0),one(3*t+2,2)),one(3*t+1,1));       // counterclockwise colours 1,3,2 = x,z,y
 for(int i=0;i<2;i++)for(int j=0;j<2;j++){ // walk around the twelve-gon p=(i,j): product of K over its bonds as a spin operator (all K commute with W)
   int T[6][3]={{6*c(i,j)+0,0,1},{6*c(i-1,j)+0,0,2},{6*c(i,j-1)+0,1,2},{6*c(i-1,j)+3,1,2},{6*c(i-1,j-1)+3,0,1},{6*c(i,j-1)+3,0,2}}; P w={0,0,1};
   // W = product over the twelve sites of the component of the bond that leaves the twelve-gon = colour of the third site of its triangle's opposite bond
   for(int t=0;t<6;t++)for(int r=1;r<3;r++){int s=T[t][0]+T[t][r], other=T[t][3-r]; w=mul(w,one(s,other));} W[2*i+j]=w; }
 double*x=malloc(8ul*D),*y=malloc(8ul*D),*z=malloc(8ul*D),*t=malloc(8ul*D); srand48(1); for(u s=0;s<D;s++)x[s]=drand48()-.5,z[s]=0;
 #define PR if(mode){for(int q=1;q<8;q++)proj(mul(chi[0],chi[q]),1,x,t); for(int q=0;q<4;q++)proj(W[q],sg,x,t);}
 PR double al[400],be[400],n=0; for(u s=0;s<D;s++)n+=x[s]*x[s]; if(n<1e-9){puts("empty");return 0;} n=sqrt(n); for(u s=0;s<D;s++)x[s]/=n; double last=0;int it;
 for(it=0;it<300;it++){Hm(x,y);double a=0;for(u s=0;s<D;s++)a+=x[s]*y[s];al[it]=a;double b=0;for(u s=0;s<D;s++){y[s]-=a*x[s]+(it?be[it-1]:0)*z[s];}
  double*h=z;z=x;x=y;y=h; PR for(u s=0;s<D;s++)b+=x[s]*x[s]; b=sqrt(b);be[it]=b; for(u s=0;s<D;s++)x[s]/=b;
  double lo=-60,hi=0; for(int k=0;k<60;k++){double m=.5*(lo+hi); if(neg(it+1,al,be,m)>0)hi=m;else lo=m;} if(it>20&&fabs(hi-last)<1e-10)break; last=hi;}
 printf("RESULT 24 spins J=%g J'=%g mode %d sign %d: lowest energy %.7f after %d steps\n",J,Jp,mode,sg,last,it); return 0;}
