/* Monte Carlo simulation of the charge gas; an illustration, not part of any proof.
   Integer charges q_x on N = L/eps time slices, sum q = 0, weight  prod I_{|q_x|}(g eps) exp(-q.C q/2),
   C = covariance of the free phase for (alpha, M, wc) on a circle of length L.  Exact identity: P(w) = C(w) - C(w)^2 S(w).
   Moves: add +1 at x and -1 at y, distance chosen log-uniformly.
   Usage:  cc -O3 -o charge_gas charge_gas.c -lm ;  ./charge_gas alpha g M L eps sweeps start [wc]
           start = 0: empty; start = 1: random charges.   Output: frequency w : Z(iw)/R (statistical error in units of 0.001);
           l : <D_l^2>/<D_l^2>_free.  E_J/E_C = 8 g M. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
static uint64_t s[2]; static inline uint64_t nx(void){uint64_t a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;}
static inline double U(void){return (nx()>>11)*(1.0/9007199254740992.0);}
#define NM 4096
static double C[2*NM],h[NM],lI[64]; static int q[NM];
static double bes(int m,double x){double t=1,sum=0;for(int j=1;j<=m;j++)t*=x/2/j;for(int j=0;j<60;j++){sum+=t;t*=(x/2)*(x/2)/((j+1.)*(j+1.+m));}return sum;}
int main(int c,char**v){
  double al=atof(v[1]),g=atof(v[2]),M=atof(v[3]),L=atof(v[4]),eps=atof(v[5]); double sweeps=atof(v[6]); int hot=atoi(v[7]); double wc=c>8?atof(v[8]):1e300; s[0]=88172645463325252ull+hot*977; s[1]=1234567891ull+(uint64_t)(al*1e4)+(uint64_t)L;
  int N=(int)(L/eps+.5); if(N>NM) return 1; double tp=2*M_PI;
  for(int x=0;x<N;x++){double t=0;for(int n=1;n<=40*N;n++){double w=tp*n/L;t+=2*cos(tp*((long)n*x%N)/N)/(al/tp*w/(1+w/wc)+M*w*w);}C[x]=C[x+N]=t/L;}
  for(int m=0;m<64;m++)lI[m]=log(bes(m,g*eps));
  if(hot)for(int i=0;i<N;i++){int a=nx()%N,b=nx()%N;q[a]++;q[b]--;}
  for(int x=0;x<N;x++){h[x]=0;for(int y=0;y<N;y++)h[x]+=C[(x-y+N)%N]*q[y];}
  int nk=0,kk[16];for(int k=1;k<N/4&&nk<16;k*=2)kk[nk++]=k; int nl=0,ll[16];for(int l=N/4;l>=4&&nl<16;l/=2)ll[nl++]=l;
  double Ck[16],S[16]={0},S2[16]={0},D[16]={0},Df[16],D2[16]={0}; long nb=0; const int B=20; double bs[16]={0},bd[16]={0}; long inb=0;
  for(int i=0;i<nk;i++){Ck[i]=0;for(int x=0;x<N;x++)Ck[i]+=eps*C[x]*cos(tp*((long)kk[i]*x%N)/N);}
  for(int i=0;i<nl;i++){int l=ll[i];double t=0;for(int a=0;a<2*l;a++)for(int b=0;b<2*l;b++)t+=((a<l)==(b<l)?1.:-1.)*C[(a-b+N)%N];Df[i]=t/l/l;}
  long T=(long)sweeps,th=T/5; double lr=log(N/2.); long acc=0,tot=0;
  for(long t=0;t<T+th;t++){
    for(int j=0;j<N;j++){int x=nx()%N,r=(int)exp(U()*lr);if(r<1)r=1;int y=(nx()&1)?(x+r)%N:(x-r+N)%N;int sg=(nx()&1)?1:-1;
      int a=abs(q[x]),b=abs(q[y]),a1=abs(q[x]+sg),b1=abs(q[y]-sg);if(a1>60||b1>60)continue;
      double dE=sg*(h[x]-h[y])+(C[0]-C[(x-y+N)%N]); double lw=lI[a1]+lI[b1]-lI[a]-lI[b]-dE; tot++;
      if(lw>=0||U()<exp(lw)){q[x]+=sg;q[y]-=sg;acc++;const double*p=C+N-x,*o=C+N-y;if(x==0)p=C;if(y==0)o=C;
        /* C has period N: index (z-x) mod N */ for(int z=0;z<x;z++)h[z]+=sg*C[z-x+N];for(int z=x;z<N;z++)h[z]+=sg*C[z-x];
        for(int z=0;z<y;z++)h[z]-=sg*C[z-y+N];for(int z=y;z<N;z++)h[z]-=sg*C[z-y];(void)p;(void)o;}}
    if(t<th)continue;
    for(int i=0;i<nk;i++){double re=0,im=0;for(int x=0;x<N;x++)if(q[x]){double f=tp*((long)kk[i]*x%N)/N;re+=q[x]*cos(f);im+=q[x]*sin(f);}bs[i]+=(re*re+im*im)/L;}
    for(int i=0;i<nl;i++){int l=ll[i];double e=0;int st=8;for(int a0=0;a0<N;a0+=N/st){double t2=0;for(int a=0;a<l;a++)t2+=h[(a0+a)%N]-h[(a0+l+a)%N];t2/=l;e+=t2*t2/st;}bd[i]+=e;}
    if(++inb==T/B){for(int i=0;i<nk;i++){double z=bs[i]/inb;S[i]+=z;S2[i]+=z*z;bs[i]=0;}for(int i=0;i<nl;i++){double z=bd[i]/inb;D[i]+=z;D2[i]+=z*z;bd[i]=0;}nb++;inb=0;}
  }
  printf("wc %.3g al %.2f g %.2f M %.2f L %.0f start %d acc %.3f | w:Z/R",wc,al,g,M,L,hot,(double)acc/tot);
  for(int i=0;i<nk;i+=(nk>6?2:1)){double m=S[i]/nb,e=sqrt(fabs(S2[i]/nb-m*m)/(nb-1)),w=tp*kk[i]/L,f=al/tp*w;printf(" %.3f:%.3f(%.0f)",w,f*(Ck[i]-Ck[i]*Ck[i]*m),1000*f*Ck[i]*Ck[i]*e);}
  printf(" | l:share");for(int i=0;i<nl;i+=(nl>5?2:1)){double m=D[i]/nb,e=sqrt(fabs(D2[i]/nb-m*m)/(nb-1));printf(" %.0f:%.3f(%.0f)",ll[i]*eps,1-m/Df[i],1000*e/Df[i]);}printf("\n");return 0;}
