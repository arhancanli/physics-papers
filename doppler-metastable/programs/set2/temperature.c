// Second set, written separately: event simulation of the jump process, d=3 (time-weighted average of |p|^2 in the metastable state). usage: mc theta eps jumps seed
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
static uint64_t s[4];static inline uint64_t rl(uint64_t x,int k){return(x<<k)|(x>>(64-k));}
static inline double U(void){uint64_t r=rl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rl(s[3],45);return(r>>11)*0x1.0p-53;}
int main(int c,char**v){double th=atof(v[1]),eps=atof(v[2]);long n=(long)atof(v[3]);uint64_t z=atol(v[4]);for(int i=0;i<4;i++){z+=0x9e3779b97f4a7c15ULL;uint64_t x=z;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;s[i]=x^(x>>31);}
 double b=.5/eps,a=2*th*b+.5,p[3]={0,0,0};int nb=200;long bl=n/nb;double S=0,S2=0;long burn=(long)(200*b*(1+th+1/th));
 for(long i=0;i<burn+0;i++)U();
 for(int B=-1;B<nb;B++){double w=0,y=0;for(long j=0;j<(B<0?burn:bl);j++){double r[6],t=0;for(int i=0;i<3;i++){r[2*i]=1/((p[i]+a)*(p[i]+a)+b*b);r[2*i+1]=1/((p[i]-a)*(p[i]-a)+b*b);t+=r[2*i]+r[2*i+1];}
   w+=1/t;y+=(p[0]*p[0]+p[1]*p[1]+p[2]*p[2])/t;double u=U()*t;int k=0;while(k<5&&u>=r[k]){u-=r[k];k++;}
   p[k/2]+=(k&1)?-1:1;double cz=2*U()-1,sn=sqrt(1-cz*cz),x1,x2,q;do{x1=2*U()-1;x2=2*U()-1;q=x1*x1+x2*x2;}while(q>=1||q==0);q=sn/sqrt(q);p[0]-=x1*q;p[1]-=x2*q;p[2]-=cz;}
  if(B>=0){double T=y/w/3;S+=T;S2+=T*T;}}
 S/=nb;S2=sqrt((S2/nb-S*S)/(nb-1));double TD=(4*th*th+1)*b/(4*th);/* M kT_D = M(delta^2+Gamma^2/4)/(2|delta|) */
 double c1=(2-4*th*th)/(th*(1+4*th*th));printf("theta=%g eps=%g  kT/kT_D-1 = %.5f +- %.5f   /eps = %.3f +- %.3f   predicted slope %.3f\n",th,eps,S/TD-1,S2/TD,(S/TD-1)/eps,S2/TD/eps,c1);return 0;}
