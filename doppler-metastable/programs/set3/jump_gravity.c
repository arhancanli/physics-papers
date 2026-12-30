/* Third set: weak-light jump process with constant force -G on axis 3 (thinning with the bound 1/b^2 per beam); tests the prediction for a real atom.
   usage: grav d a b G N L t1 fac nt seed ; cold = all |p_i|<=L */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <time.h>
static uint64_t S0,S1;static double rnd(void){uint64_t x=S0,y=S1;S0=y;x^=x<<23;S1=x^y^(x>>17)^(y>>26);return ((S1+y)>>11)*0x1p-53+0x1p-54;}
int main(int c,char**v){int d=atoi(v[1]);double a=atof(v[2]),b=atof(v[3]),G=atof(v[4]);long N=atol(v[5]);double L=atof(v[6]),t1=atof(v[7]),fa=atof(v[8]);int nt=atoi(v[9]);S0=atoll(v[10])*0x9E3779B97F4A7C15ULL+7;S1=S0^0xABCDEF;for(int i=0;i<60;i++)rnd();
 double*A=calloc(4*nt,8);clock_t c0=clock();double B=2*d/(b*b);
 for(long n=0;n<N;n++){double p[3]={0,0,0},t=0,T=t1;int k=0;while(k<nt){double dt=-log(rnd())/B;while(k<nt&&t+dt>T){double q[3]={p[0],p[1],p[2]};q[d-1]-=G*(T-t);double e=0;int ok=1;for(int i=0;i<d;i++){e+=q[i]*q[i];if(fabs(q[i])>L)ok=0;}A[4*k]+=e/d;A[4*k+1]+=ok;if(ok)A[4*k+2]+=e/d;k++;T*=fa;}
   t+=dt;p[d-1]-=G*dt;int j=(int)(rnd()*2*d);int i=j/2,s=(j&1)?-1:1;double u=p[i]+s*a;if(rnd()*(u*u+b*b)<b*b){p[i]+=s;double x,y,z;do{x=2*rnd()-1;y=2*rnd()-1;z=x*x+y*y;}while(z>=1);double g=2*sqrt(1-z);double kk[3]={x*g,y*g,1-2*z};for(int m=0;m<d;m++)p[m]+=kk[m];}}
  if((n&7)==0&&(double)(clock()-c0)/CLOCKS_PER_SEC>100){printf("STOPPED\n");return 1;}}
 for(int k=0;k<nt;k++)printf(" %.3f/%.3g/%.3g",A[4*k+1]/N,A[4*k]/N,A[4*k+1]>0?A[4*k+2]/A[4*k+1]:0);printf("\n");return 0;}
