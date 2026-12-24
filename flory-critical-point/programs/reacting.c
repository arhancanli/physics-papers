/* Two kinds of ideal coils in full equilibrium: positions, shapes and numbers react to the repulsion chi per unlike contact.
   Given the B-coils the A-coils are a Poisson cloud with intensity zeta*exp(-chi*w(y,B)) and conversely; the program samples them in turn.
   Torus (Z/L)^3; chi = Gamma/(6*N*zeta), Flory's point of the mean-field equations is Gamma = e.
   usage: reacting N L zeta seed sweeps Gamma1 Gamma2 ...            (illustration in floating point; no part of a proof) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
static uint64_t s0,s1;
static uint64_t rn(void){uint64_t a=s0,b=s1;s0=b;a^=a<<23;s1=a^b^(a>>17)^(b>>26);return s1+b;}
static double ru(void){return (rn()>>11)*(1.0/9007199254740992.0);}
static int poisson(double m){int k=0;while(m>20){double q=exp(-20.),t=1;while((t*=ru())>q)k++;m-=20;}double q=exp(-m),t=1;while((t*=ru())>q)k++;return k;}
int main(int c,char**v){
  if(c<7)return 1;
  int N=atoi(v[1]),L=atoi(v[2]);double zeta=atof(v[3]);s0=atoi(v[4])*7919ULL+777;s1=88172645463325252ULL;for(int i=0;i<100;i++)rn();
  int sw=atoi(v[5]),B=10;long V=(long)L*L*L;int*m[2]={malloc(V*4),malloc(V*4)},*f=malloc(V*4),*p=malloc(N*4);
  for(int l=6;l<c;l++){double G=atof(v[l]),chi=G/(6*N*zeta);long n[2]={0,0};memset(m[0],0,V*4);memset(m[1],0,V*4);
    double b2[10]={0},b4[10]={0},br[10]={0};int per=sw/B;
    for(int t=0;t<2*(sw+sw/5);t++){int k=t&1;int*o=m[1-k],*a=m[k];
      for(int x=0;x<L;x++)for(int y=0;y<L;y++){long b=((long)x*L+y)*L,b1=((long)((x+1)%L)*L+y)*L,b2_=((long)((x+L-1)%L)*L+y)*L,b3=((long)x*L+(y+1)%L)*L,b4_=((long)x*L+(y+L-1)%L)*L;
        for(int w=0;w<L;w++)f[b+w]=o[b1+w]+o[b2_+w]+o[b3+w]+o[b4_+w]+o[b+(w+1)%L]+o[b+(w+L-1)%L];}
      memset(a,0,V*4);n[k]=0;int M=poisson(zeta*V/N);
      for(int j=0;j<M;j++){int x=rn()%L,y=rn()%L,w=rn()%L;long W=0;
        for(int i=0;i<N;i++){p[i]=(x*L+y)*L+w;W+=f[p[i]];
          switch(rn()%6){case 0:x=(x+1)%L;break;case 1:x=(x+L-1)%L;break;case 2:y=(y+1)%L;break;case 3:y=(y+L-1)%L;break;case 4:w=(w+1)%L;break;default:w=(w+L-1)%L;}}
        if(ru()<exp(-chi*W)){n[k]++;for(int i=0;i<N;i++)a[p[i]]++;}}
      int u=t/2-sw/5;if(k==1&&u>=0&&u<per*B){double r=(double)(n[0]-n[1])/(n[0]+n[1]);b2[u/per]+=r*r/per;b4[u/per]+=r*r*r*r/per;br[u/per]+=(double)(n[0]+n[1])*N/V/per;}}
    double A2=0,A4=0,R=0;for(int i=0;i<B;i++){A2+=b2[i]/B;A4+=b4[i]/B;R+=br[i]/B;}
    double Q=A2*A2/A4,e=0;for(int i=0;i<B;i++){double x2=(A2*B-b2[i])/(B-1),x4=(A4*B-b4[i])/(B-1),d=x2*x2/x4-Q;e+=d*d*(B-1)/B;}
    double al=1;for(int i=0;i<300;i++)al-=(al*exp(al)-G)/((1+al)*exp(al));
    printf("N=%d L=%d Gamma=%.4f rho=%.4f chi_F*N=%.4f 2*alpha0=%.4f rms m=%.4f Q=%.4f +- %.4f\n",N,L,G,R,G/zeta*R,2*al,sqrt(A2),Q,sqrt(e));fflush(stdout);}
  printf("RESULT reacting done N=%d\n",N);return 0;}
