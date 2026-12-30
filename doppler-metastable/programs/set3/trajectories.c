/* Third set: quantum trajectories of the FULL master equation (two-level atom, coherent standing waves on d=1,2 axes, all coherences), hbar=k=1, Gamma=1.
   state: amplitudes on a moving window (2W+1)^d around the most probable momentum. Strang splitting, jump times by norm.
   usage: qt d a b Omega ntraj Tmax(gamma units) nT seed maxsec ; M=2b, delta=-(a-1/2)/M ; also prints the weak-light jump process for the same start and times */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
typedef double complex Z;
static uint64_t S0,S1;static double rnd(void){uint64_t x=S0,y=S1;S0=y;x^=x<<23;S1=x^y^(x>>17)^(y>>26);return ((S1+y)>>11)*0x1p-53+0x1p-54;}
static void sph(double*k){double x,y,z;do{x=2*rnd()-1;y=2*rnd()-1;z=x*x+y*y;}while(z>=1);double g=2*sqrt(1-z);k[0]=x*g;k[1]=y*g;k[2]=1-2*z;}
#define W 6
#define S (2*W+1)
static int d;static double a,b,M,de,Om;
static Z g[S*S],e[S*S],tg[S*S],te[S*S],pg[S*S],pe[S*S];
static int ny;
static inline Z at(Z*v,int i,int j){return (i<0||i>=S||j<0||j>=ny)?0:v[i+S*j];}
static void coup(Z*gg,Z*ee,Z*og,Z*oe){for(int j=0;j<ny;j++)for(int i=0;i<S;i++){Z x=at(gg,i-1,j)+at(gg,i+1,j),y=at(ee,i-1,j)+at(ee,i+1,j);if(d>1){x+=at(gg,i,j-1)+at(gg,i,j+1);y+=at(ee,i,j-1)+at(ee,i,j+1);}oe[i+S*j]=x;og[i+S*j]=y;}}
int main(int c,char**v){d=atoi(v[1]);a=atof(v[2]);b=atof(v[3]);Om=atof(v[4]);int N=atoi(v[5]);double Tm=atof(v[6]);int nT=atoi(v[7]);uint64_t s=atoll(v[8]);double ms=atof(v[9]);
 S0=s*0x9E3779B97F4A7C15ULL+1;S1=s^0xD1B54A32D192ED03ULL;for(int i=0;i<50;i++)rnd();M=2*b;de=-(a-.5)/M;double gam=Om*Om*M*M/4;ny=d>1?S:1;int n=S*ny,wy=d>1?W:0;double dt=.04;
 double*A=calloc(nT*8,8);clock_t c0=clock();double sg=sqrt((a*a+b*b)/2/a),Lc=a+3*b;double exc=0,ext=0,edge=0;long phot=0;int tr;
 for(tr=0;tr<N;tr++){double p0[2]={0,0};/* momentum of the centre */ 
  double k[3];sph(k);p0[0]=k[0]*sg*0+ (rnd()-.5);p0[1]=d>1?(rnd()-.5):0;double st[2]={p0[0],p0[1]};
  memset(g,0,sizeof g);memset(e,0,sizeof e);g[W+S*wy]=1;double t=0,u=rnd();int kT=0;double tn;int fresh=1;
  while(kT<nT){if(fresh){for(int j=0;j<ny;j++)for(int i=0;i<S;i++){double x=p0[0]+i-W,y=d>1?p0[1]+j-W:0,E=(x*x+y*y)/2/M;pg[i+S*j]=cexp(-I*E*dt/2);pe[i+S*j]=cexp(-I*(E-de)*dt/2-dt/4);}fresh=0;}
   for(int i=0;i<n;i++){g[i]*=pg[i];e[i]*=pe[i];}
   {Z z=-I*Om/2*dt;Z g1[S*S],e1[S*S],g2[S*S],e2[S*S];memcpy(g1,g,n*sizeof(Z));memcpy(e1,e,n*sizeof(Z));Z f=1;for(int o=1;o<=4;o++){f=z/o;coup(g1,e1,g2,e2);for(int i=0;i<n;i++){g1[i]=f*g2[i];e1[i]=f*e2[i];g[i]+=g1[i];e[i]+=e1[i];}}}
   for(int i=0;i<n;i++){g[i]*=pg[i];e[i]*=pe[i];}
   t+=dt;double nn=0,ne=0;for(int i=0;i<n;i++){nn+=creal(g[i]*conj(g[i]));ne+=creal(e[i]*conj(e[i]));}nn+=ne;exc+=ne/nn*dt;ext+=dt;
   tn=t*gam;if(tn>=Tm*(kT+1)/nT){double e2=0,cs=0;for(int j=0;j<ny;j++)for(int i=0;i<S;i++){double x=p0[0]+i-W,y=d>1?p0[1]+j-W:0,w=(creal(g[i+S*j]*conj(g[i+S*j]))+creal(e[i+S*j]*conj(e[i+S*j])))/nn;e2+=w*(x*x+y*y)/d;if(fabs(x)<=Lc&&fabs(y)<=Lc)cs+=w;}A[8*kT]+=e2;A[8*kT+1]+=e2*e2;A[8*kT+2]+=cs;kT++;}
   if(nn<u){phot++;/* emission: momentum -> momentum - k */ sph(k);double be=0;int bi=0;for(int i=0;i<n;i++){double w=creal(e[i]*conj(e[i]));if(w>be){be=w;bi=i;}}
     int si=bi%S-W,sj=d>1?bi/S-W:0;double ed=0;for(int j=0;j<ny;j++)for(int i=0;i<S;i++)tg[i+S*j]=at(e,i+si,j+sj);double m=0;for(int i=0;i<n;i++)m+=creal(tg[i]*conj(tg[i]));ed=1-m/ne;edge+=ed;
     m=1/sqrt(m);for(int i=0;i<n;i++){g[i]=tg[i]*m;e[i]=0;}p0[0]+=si-k[0];p0[1]+=d>1?sj-k[1]:0;u=rnd();fresh=1;}
  }
  /* jump process, same start, 20 copies */
  for(int q=0;q<20;q++){double p[2]={st[0],st[1]},T=0;int kk=0;while(kk<nT){double r[4],R=0;for(int i=0;i<d;i++){r[2*i]=1/((p[i]+a)*(p[i]+a)+b*b);r[2*i+1]=1/((p[i]-a)*(p[i]-a)+b*b);R+=r[2*i]+r[2*i+1];}
    T-=log(rnd())/R;while(kk<nT&&T>=Tm*(kk+1)/nT){double e2=0;int ok=1;for(int i=0;i<d;i++){e2+=p[i]*p[i]/d;if(fabs(p[i])>Lc)ok=0;}A[8*kk+4]+=e2;A[8*kk+5]+=e2*e2;A[8*kk+6]+=ok;kk++;}
    double x=rnd()*R;int j=0;while(j<2*d-1&&x>=r[j]){x-=r[j];j++;}p[j/2]+=(j&1)?-1:1;sph(k);for(int i=0;i<d;i++)p[i]-=k[i];}}
  if((double)(clock()-c0)/CLOCKS_PER_SEC>ms){tr++;break;}}
 N=tr;printf("d=%d a=%g b=%g (eps=%.3g delta/Gamma=%.3g) Omega=%g traj=%d photons/traj=%.0f mean excited=%.4f window loss/photon=%.1e sec=%.0f\n",d,a,b,1/(2*b),de,Om,N,(double)phot/N,exc/ext,edge/(phot+1),(double)(clock()-c0)/CLOCKS_PER_SEC);
 for(int k=0;k<nT;k++){double m=A[8*k]/N,q=A[8*k+4]/N/20;printf("  t=%8.5g FULL <p_i^2>=%8.4f +- %.3f cold=%.4f | JUMP <p_i^2>=%8.4f +- %.3f cold=%.4f\n",Tm*(k+1)/nT,m,sqrt((A[8*k+1]/N-m*m)/N),A[8*k+2]/N,q,sqrt((A[8*k+5]/N/20-q*q)/N/20),A[8*k+6]/N/20);}
 printf("RESULT ok\n");return 0;}
