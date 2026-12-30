/* Third set, written separately: weak-light momentum jump process (hbar=k=1, time in 1/gamma), photon by photon, d=1..3, isotropic recoil.
   mode T: esc T d a b N t1 fac nt seed         -> second moment per axis and share with all |p_i|<=Lc=a+5b at times t1*fac^k
   mode F: esc F d a b N X seed maxsec          -> direct mean passage time to max|p_i|>=X : time and photons
   mode S: esc S d a b N X nl seed maxsec       -> the same by splitting (forward flux) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <stdint.h>
static uint64_t S0,S1;                                   /* splitmix-seeded xorshift128+ */
static double rnd(void){uint64_t x=S0,y=S1;S0=y;x^=x<<23;S1=x^y^(x>>17)^(y>>26);return ((S1+y)>>11)*0x1p-53+0x1p-54;}
static void seed(uint64_t s){S0=s*0x9E3779B97F4A7C15ULL+12345;S1=s^0xD1B54A32D192ED03ULL;for(int i=0;i<50;i++)rnd();}
static int d;static double a,b,b2;static uint64_t ph=0;static int dip=0;
static double step(double*p){                            /* one photon; returns waiting time */
  double lo[3],hi[3],R=0;for(int i=0;i<d;i++){double m=p[i]-a,q=p[i]+a;hi[i]=1/(m*m+b2);lo[i]=1/(q*q+b2);R+=hi[i]+lo[i];}
  double dt=-log(rnd())/R,u=rnd()*R;ph++;
  int i=0,s=0;for(i=0;i<d;i++){if(u<hi[i]){s=-1;break;}u-=hi[i];if(u<lo[i]){s=1;break;}u-=lo[i];}if(s==0){i=d-1;s=1;}
  /* rate 1/((p+a)^2+b^2) belongs to the beam +e_i, 1/((p-a)^2+b^2) to -e_i */
  double x,y,z;do{x=2*rnd()-1;y=2*rnd()-1;z=x*x+y*y;}while(z>=1);double g=2*sqrt(1-z);double k[3]={x*g,y*g,1-2*z};if(dip){int ax=(i+1)%3;while(rnd()>1-k[ax]*k[ax]){do{x=2*rnd()-1;y=2*rnd()-1;z=x*x+y*y;}while(z>=1);g=2*sqrt(1-z);k[0]=x*g;k[1]=y*g;k[2]=1-2*z;}}
  p[i]+=s;for(int j=0;j<d;j++)p[j]+=k[j];return dt;}
static double mx(double*p){double m=0;for(int i=0;i<d;i++)if(fabs(p[i])>m)m=fabs(p[i]);return m;}
int main(int c,char**v){dip=getenv("DIP")!=NULL;char mo=v[1][0];d=atoi(v[2]);a=atof(v[3]);b=atof(v[4]);b2=b*b;long N=atol(v[5]);clock_t c0=clock();
#define SEC ((double)(clock()-c0)/CLOCKS_PER_SEC)
 if(mo=='T'){double t1=atof(v[6]),fa=atof(v[7]);int nt=atoi(v[8]);seed(atoll(v[9]));double Lc=a+5*b;double*A=calloc(nt*4,8);
  for(long n=0;n<N;n++){double p[3]={0,0,0},t=0,T=t1;int k=0;while(k<nt){double q[3]={p[0],p[1],p[2]};t+=step(p);while(k<nt&&t>T){double e=0;for(int i=0;i<d;i++)e+=q[i]*q[i];A[4*k]+=e;A[4*k+1]+=e*e;if(mx(q)<=Lc){A[4*k+2]++;A[4*k+3]+=e;}k++;T*=fa;}}
   if((n&7)==0&&SEC>280){printf("STOPPED at %ld NO RESULT\n",n);return 1;}}
  double T=t1;for(int k=0;k<nt;k++,T*=fa){double m=A[4*k]/N/d,e=sqrt((A[4*k+1]/N/d/d-m*m)/N);printf("t=%.4g <p_i^2>=%.4f +- %.4f  share(all|p_i|<=%.1f)=%.4f  <p_i^2|cold>=%.4f\n",T,m,e,Lc,A[4*k+2]/N,A[4*k+2]>0?A[4*k+3]/A[4*k+2]/d:0);}
  printf("RESULT T d=%d a=%g b=%g N=%ld c0/2a=%.4f sec=%.0f photons=%.3g\n",d,a,b,N,(a*a+b2)/2/a,SEC,(double)ph);return 0;}
 double X=atof(v[6]);
 if(mo=='F'){seed(atoll(v[7]));double ms=atof(v[8]);double s=0,s2=0;long n;for(n=0;n<N;n++){double p[3]={0,0,0},t=0;while(mx(p)<X)t+=step(p);s+=t;s2+=t*t;if(SEC>ms){n++;break;}}
  double m=s/n;printf("RESULT F d=%d a=%g b=%g X=%g: escapes=%ld mean time=%.4g +- %.2g  photons per escape=%.4g  scatter rate at 0=%.4g sec=%.0f\n",d,a,b,X,n,m,sqrt((s2/n-m*m)/n),(double)ph/n,2*d/(a*a+b2),SEC);return 0;}
 int nl=atoi(v[7]);seed(atoll(v[8]));double ms=atof(v[9]);double sg=sqrt((a*a+b2)/2/a),r0=1.0*sg,L1=2.2*sg;
 double*st=malloc(N*24),*nw=malloc(N*24);double p[3]={0,0,0},t=0;for(int i=0;i<2000;i++)step(p);t=0;ph=0;
 for(long n=0;n<N;n++){while(mx(p)>=r0){t+=step(p);if(mx(p)>=X){p[0]=p[1]=p[2]=0;}}while(mx(p)<L1)t+=step(p);memcpy(st+3*n,p,24);if(SEC>ms){printf("STOPPED\n");return 1;}}
 double rate=N/t,pps=ph/t,lg=log(rate),var=0;
 for(int k=1;k<=nl;k++){double L=L1+(X-L1)*k/nl;long ok=0,tr=0;while(ok<N){double q[3];memcpy(q,st+3*(long)(rnd()*N),24);tr++;double m;while((m=mx(q))<L&&m>=r0)step(q);if(m>=L){memcpy(nw+3*ok,q,24);ok++;}if(SEC>ms){printf("STOPPED level %d ok=%ld of %ld\n",k,ok,tr);return 1;}}
  double pr=(double)N/tr;lg+=log(pr);var+=(1-pr)/N;double*w=st;st=nw;nw=w;}
 printf("RESULT S d=%d a=%g b=%g X=%g levels=%d N=%ld: mean time=%.4g (rel err >= %.3f)  photons per escape=%.4g  ln(photons)=%.3f sec=%.0f\n",d,a,b,X,nl,N,exp(-lg),sqrt(var+1./N),pps*exp(-lg),log(pps)-lg,SEC);return 0;}
