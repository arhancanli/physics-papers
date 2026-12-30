/* FULL master equation of a two-level atom in four beams (d = 2), light polarised orthogonally to the plane, dipole recoil law (3/8pi)(1-kz^2):
   quantum trajectories, no adiabatic elimination, all coherences in a momentum window of (2n+1)^2 points that follows the atom. Gamma = 1.
   Omega = 0: the momentum jump process of the weak-light limit with the same recoil law. theta = relative phase of the two standing waves.
   Output: share of atoms that have never had max|<p_i>| > Lim up to jump-process time t (= gamma * time).
   usage: traj2d a b Omega theta N tmax seed Lim maxsec */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
typedef double complex C; static uint64_t s[4];
static inline uint64_t rl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static uint64_t nx(void){uint64_t r=rl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rl(s[3],45);return r;}
static double U(void){return ((nx()>>11)+0.5)/9007199254740992.0;}
static void kick(double*k){double z,ph;do z=2*U()-1;while(U()>1-z*z);ph=2*M_PI*U();k[0]=sqrt(1-z*z)*cos(ph);k[1]=sqrt(1-z*z)*sin(ph);}
#define n 5
#define W (2*n+1)
static double Eg[W][W],Ee[W][W],h,c0E;static C ph2,ph2c;
static void F(C g[W][W],C e[W][W],C dg[W][W],C de[W][W]){
 for(int i=0;i<W;i++)for(int j=0;j<W;j++){C sg=0,se=0;
  if(i){sg+=g[i-1][j];se+=e[i-1][j];}if(i<W-1){sg+=g[i+1][j];se+=e[i+1][j];}
  C tg=0,te=0;if(j){tg+=g[i][j-1];te+=e[i][j-1];}if(j<W-1){tg+=g[i][j+1];te+=e[i][j+1];}
  dg[i][j]=-I*(Eg[i][j]*g[i][j]+h*(se+ph2c*te));de[i][j]=-I*(Ee[i][j]*e[i][j]+h*(sg+ph2*tg))-0.5*e[i][j];}}
int main(int ac,char**v){double a=atof(v[1]),b=atof(v[2]),Om=atof(v[3]),th=atof(v[4]);long N=atol(v[5]);double tm=atof(v[6]);uint64_t z=atoll(v[7]);double Lim=atof(v[8]),mx=atof(v[9]);
 for(int i=0;i<4;i++){z+=0x9e3779b97f4a7c15ULL;uint64_t y=z;y=(y^(y>>30))*0xbf58476d1ce4e5b9ULL;y=(y^(y>>27))*0x94d049bb133111ebULL;s[i]=y^(y>>31);}
 double M=2*b,del=-(a-.5)/M,gam=Om*Om*M*M/4;h=Om/2;ph2=cexp(I*th);ph2c=conj(ph2);long alive[5]={0};double phot=0,exc=0,tt=0;clock_t t0=clock();
 for(long q=0;q<N;q++){double P[2]={0,0},t=0,tout=tm;
  if(Om==0){while(t<tm){double r[4],R=0;for(int i=0;i<2;i++){r[2*i]=1/((P[i]+a)*(P[i]+a)+b*b);r[2*i+1]=1/((P[i]-a)*(P[i]-a)+b*b);R+=r[2*i]+r[2*i+1];}
    t-=log(U())/R;if(t>tm)break;double x=U()*R;int j=0;while(j<3&&x>=r[j])x-=r[j++];double k[2];kick(k);P[j/2]+=(j&1)?-1:1;P[0]-=k[0];P[1]-=k[1];phot++;
    if(fabs(P[0])>Lim||fabs(P[1])>Lim){tout=t;break;}}}
  else{C g[W][W]={0},e[W][W]={0};g[n][n]=1;double u=U(),T=0;int set=1;double dt=0;
   while(T*gam<tm){
    if(set){double c=0;double pm=fmax(fabs(P[0]),fabs(P[1]))+1;dt=0.9/((pm*2*n+n*n)/(2*M)*1.5+1+fabs(del));if(dt>.1)dt=.1;
     c=(P[0]*P[0]+P[1]*P[1])/(2*M);for(int i=0;i<W;i++)for(int j=0;j<W;j++){double x=P[0]+i-n,y=P[1]+j-n;Eg[i][j]=(x*x+y*y)/(2*M)-c;Ee[i][j]=Eg[i][j]-del;}set=0;}
    C k1g[W][W],k1e[W][W],k2g[W][W],k2e[W][W],k3g[W][W],k3e[W][W],k4g[W][W],k4e[W][W],x[W][W],y[W][W];
    #define ALL for(int i=0;i<W*W;i++)
    #define Q(A) ((C*)A)[i]
    F(g,e,k1g,k1e);ALL{Q(x)=Q(g)+dt/2*Q(k1g);Q(y)=Q(e)+dt/2*Q(k1e);}F(x,y,k2g,k2e);ALL{Q(x)=Q(g)+dt/2*Q(k2g);Q(y)=Q(e)+dt/2*Q(k2e);}F(x,y,k3g,k3e);
    ALL{Q(x)=Q(g)+dt*Q(k3g);Q(y)=Q(e)+dt*Q(k3e);}F(x,y,k4g,k4e);double nn=0,ne=0;
    ALL{Q(g)+=dt/6*(Q(k1g)+2*Q(k2g)+2*Q(k3g)+Q(k4g));Q(e)+=dt/6*(Q(k1e)+2*Q(k2e)+2*Q(k3e)+Q(k4e));double ae=creal(Q(e)*conj(Q(e)));ne+=ae;nn+=ae+creal(Q(g)*conj(Q(g)));}
    T+=dt;exc+=ne/nn*dt;tt+=dt;
    if(nn<u){double k[2];kick(k);phot++;double mxx=0,m0=0,m1=0;ALL{double ae=creal(Q(e)*conj(Q(e)));mxx+=ae;m0+=ae*(i/W-n);m1+=ae*(i%W-n);}
     int c0=(int)lround(m0/mxx),c1=(int)lround(m1/mxx);C ng[W][W]={0};double nr=0;for(int i=0;i<W;i++)for(int j=0;j<W;j++){int i2=i+c0,j2=j+c1;if(i2>=0&&i2<W&&j2>=0&&j2<W){ng[i][j]=e[i2][j2];nr+=creal(ng[i][j]*conj(ng[i][j]));}}
     nr=1/sqrt(nr);for(int i=0;i<W*W;i++){((C*)g)[i]=((C*)ng)[i]*nr;((C*)e)[i]=0;}
     P[0]+=c0-k[0];P[1]+=c1-k[1];set=1;u=U();double q0=P[0]+(m0/mxx-c0),q1=P[1]+(m1/mxx-c1);if(fabs(q0)>Lim||fabs(q1)>Lim){tout=T*gam;break;}}
   }}
  for(int k=0;k<5;k++)if(tout>=tm*pow(2,k-4)*(1-1e-12))alive[k]++;
  if((double)(clock()-t0)/CLOCKS_PER_SEC>mx){printf("a=%g Omega=%g STOPPED at %ld atoms: NO RESULT\n",a,Om,q+1);return 1;}}
 printf("a=%g b=%g Omega=%g theta=%.2f N=%ld excited=%.4f photons/atom=%.0f sec=%.0f | not escaped at t:",a,b,Om,th,N,tt>0?exc/tt:0.,phot/N,(double)(clock()-t0)/CLOCKS_PER_SEC);
 for(int k=0;k<5;k++)printf(" %.4g:%.3f(%.3f)",tm*pow(2,k-4),(double)alive[k]/N,sqrt(alive[k]*(double)(N-alive[k])/N)/N);printf("\n");return 0;}
