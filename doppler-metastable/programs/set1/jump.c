/* momentum jump process of a two-level atom in weak light, d axes of beam pairs (d<=3), isotropic recoil. hbar=k=1.
   rate of beam nu: 1/((p.nu+a)^2+b^2), a = M|delta|+1/2, b = M Gamma/2; jump p -> p + nu - kappa.  Event driven, exact.
   usage: mc d a b N T0 factor nT seed L maxsec   : prints at times T0*factor^k */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <time.h>
static uint64_t s[4];
static inline uint64_t rl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t nx(void){uint64_t r=rl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rl(s[3],45);return r;}
static inline double U(void){return ((nx()>>11)+0.5)*(1.0/9007199254740992.0);}
int main(int c,char**v){
 int d=atoi(v[1]);double a=atof(v[2]),b=atof(v[3]);long N=atol(v[4]);double T0=atof(v[5]),fa=atof(v[6]);int nT=atoi(v[7]);uint64_t sd=atoll(v[8]);double L=atof(v[9]);double mx=atof(v[10]);
 uint64_t z=sd;for(int i=0;i<4;i++){z+=0x9e3779b97f4a7c15ULL;uint64_t y=z;y=(y^(y>>30))*0xbf58476d1ce4e5b9ULL;y=(y^(y>>27))*0x94d049bb133111ebULL;s[i]=y^(y>>31);}
 double (*st)[8]=calloc(nT,sizeof *st);double *T=malloc(nT*sizeof(double));for(int k=0;k<nT;k++)T[k]=T0*pow(fa,k);
 clock_t c0=clock();
 for(long n=0;n<N;n++){double p[3]={0,0,0},t=0;int k=0;
  while(k<nT){double r[6],R=0;for(int i=0;i<d;i++){double u=p[i]+a,w=p[i]-a;r[2*i]=1/(u*u+b*b);r[2*i+1]=1/(w*w+b*b);R+=r[2*i]+r[2*i+1];}
   t-=log(U())/R;
   while(k<nT&&t>T[k]){int big=0;double e=0;for(int i=0;i<d;i++){e+=p[i]*p[i];if(fabs(p[i])>L)big++;}st[k][big]+=1;st[k][4]+=e;st[k][5]+=e*e;if(big==0)st[k][6]+=e;k++;}
   double q=U()*R;int j=0;while(j<2*d-1&&q>=r[j]){q-=r[j];j++;}
   p[j/2]+=(j&1)?-1.0:1.0;
   double cz=2*U()-1,sz=sqrt(1-cz*cz),ph=6.283185307179586*U();double kp[3]={cz,sz*cos(ph),sz*sin(ph)};for(int i=0;i<d;i++)p[i]-=kp[i];}
  if((n&15)==0&&(double)(clock()-c0)/CLOCKS_PER_SEC>mx){printf("STOPPED unfinished at atom %ld: NO RESULT\n",n);return 1;}
 }
 printf("d=%d a=%g b=%g N=%ld L=%g sec=%.1f\n#      T   f(0 large) f(1) f(2) f(3)   <p2>  err  <p2|all small>/d\n",d,a,b,N,L,(double)(clock()-c0)/CLOCKS_PER_SEC);
 for(int k=0;k<nT;k++){double m=st[k][4]/N;printf("%9.3g %.4f %.4f %.4f %.4f  %.5g %.2g %.4g\n",T[k],st[k][0]/N,st[k][1]/N,st[k][2]/N,st[k][3]/N,m,sqrt((st[k][5]/N-m*m)/N),st[k][0]?st[k][6]/st[k][0]/d:0.);}
 printf("RESULT ok\n");return 0;}
