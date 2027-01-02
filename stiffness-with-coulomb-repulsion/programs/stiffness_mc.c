/* Energy of a twist for hard-core bosons (hopping 1, half filling) with Ewald's repulsion r/|z| on a torus Lx x Ly x Lz with at most 216 sites.
   Projection in continuous time with branching walkers and the guiding function exp(-1/2 sum u(x-y) rho_x rho_y). Each walker carries the sum D of its
   displacements; E(psi)-E(0) = -d/dt ln <exp(i psi D_x/Lx)> at late times. Floating point, statistical errors from 10 groups; a comparison, no proof.
   cc -O3 -o stiffness_mc stiffness_mc.c -lm
   ./stiffness_mc r Lx Ly Lz 4 walkers time_before blocks seed      e.g.  ./stiffness_mc 1 4 2 2 4 2000 5 150 3   (compare with stiffness.py)
   used for the paper: r 4 4 4 4 2000 5 60 7  (half a minute each) and  r 6 6 6 4 700 5 45 9  (one to two minutes each); a few MB.
   Output: [E(psi)-E(0)]/(psi^2 M/Lx^2), four windows of time; values that are lost in the noise are printed as nan. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
static uint64_t s0=88172645463325252ULL; static double U(){s0^=s0<<13;s0^=s0>>7;s0^=s0<<17;return (s0>>11)*(1./9007199254740992.);}
int L[3],M; double *V,*u; int *nb; /* nb[6*x+k] */
static int id(int a,int b,int c){return ((a%L[0]+L[0])%L[0])+L[0]*(((b%L[1]+L[1])%L[1])+L[1]*((c%L[2]+L[2])%L[2]));}
int *dif; /* dif[x*M+y] = index of x-y */
typedef struct{char n[216];double J[216],P[216];double w;double D[3];double W;}Wk;
static double rep(Wk*k){double s=0;for(int x=0;x<M;x++)s+=.5*(k->n[x]-.5)*k->P[x];return s;}
int main(int c,char**v){double r=atof(v[1]);for(int i=0;i<3;i++)L[i]=atoi(v[2+i]);double cj=atof(v[5]);int NW=atoi(v[6]);double Teq=atof(v[7]);int nbl=atoi(v[8]);s0^=(uint64_t)atoll(v[9])*2654435761ULL;
 M=L[0]*L[1]*L[2];V=calloc(M,8);u=calloc(M,8);nb=malloc(6*M*4);dif=malloc(M*M*4);
 double al=.9; double pi=M_PI; int K=14;
 for(int a=0;a<L[0];a++)for(int b=0;b<L[1];b++)for(int d=0;d<L[2];d++){int x=id(a,b,d);double s=0; /* Ewald */
  for(int i=-K;i<=K;i++)for(int j=-K;j<=K;j++)for(int k=-K;k<=K;k++){double X=a+i*L[0],Y=b+j*L[1],Z=d+k*L[2],t=sqrt(X*X+Y*Y+Z*Z);if(t>1e-9){if(al*t<7)s+=erfc(al*t)/t;}else s-=2*al/sqrt(pi);
   if(i||j||k){double p=2*pi*i/L[0],q=2*pi*j/L[1],g=2*pi*k/L[2],k2=p*p+q*q+g*g;if(k2/(4*al*al)<45)s+=4*pi/k2*exp(-k2/(4*al*al))*cos(p*a+q*b+g*d)/M;}}
  V[x]=s-pi/(al*al*M);}
 for(int x=0;x<M;x++){int a=x%L[0],b=x/L[0]%L[1],d=x/L[0]/L[1];nb[6*x]=id(a+1,b,d);nb[6*x+1]=id(a,b+1,d);nb[6*x+2]=id(a,b,d+1);nb[6*x+3]=id(a-1,b,d);nb[6*x+4]=id(a,b-1,d);nb[6*x+5]=id(a,b,d-1);
  for(int y=0;y<M;y++){int A=y%L[0],B=y/L[0]%L[1],Dd=y/L[0]/L[1];dif[x*M+y]=id(a-A,b-B,d-Dd);}}
 double vQ=0;for(int x=0;x<M;x++){int a=x%L[0],b=x/L[0]%L[1],d=x/L[0]/L[1];vQ+=V[x]*((a+b+d)%2?-1:1);}
 for(int x=0;x<M;x++){int a=x%L[0],b=x/L[0]%L[1],d=x/L[0]/L[1];double s=0;
  for(int i=0;i<L[0];i++)for(int j=0;j<L[1];j++)for(int k=0;k<L[2];k++)if(i||j||k){double p=2*pi*i/L[0],q=2*pi*j/L[1],g=2*pi*k/L[2],E=6-2*cos(p)-2*cos(q)-2*cos(g),vp=0;
   for(int y=0;y<M;y++){int A=y%L[0],B=y/L[0]%L[1],Dd=y/L[0]/L[1];vp+=V[y]*cos(p*A+q*B+g*Dd);}
   /* density wave: kinetic weight E/2, coupling r v plus the short-range part that hard cores bring (cj) */
   s+=.5*(sqrt(1+fmax(-.9,(4*r*vp+cj)/E))-1)*cos(p*a+q*b+g*d)*2/M;}
  u[x]=s;}
 Wk*w=malloc(sizeof(Wk)*NW),*w2=malloc(sizeof(Wk)*NW);
 for(int i=0;i<NW;i++){memset(&w[i],0,sizeof(Wk));int N=0;while(N<M/2){int x=U()*M;if(!w[i].n[x]){w[i].n[x]=1;N++;}}
  for(int x=0;x<M;x++){for(int y=0;y<M;y++){w[i].J[x]+=u[dif[x*M+y]]*(w[i].n[y]-.5);w[i].P[x]+=r*V[dif[x*M+y]]*(w[i].n[y]-.5);}}w[i].W=rep(&w[i]);}
 double ET=-1.5*M,tau=.05;int nst=Teq/tau,NL=40; /* NL steps of tau in a block, D reset at its start */
 double *a1=calloc((nbl+1)*(NL+1)*4,8);double Eb=0,Eb2=0;int ne=0;double rate[6*216];
 int tot=nst+nbl*NL;double Eac=0,Wac=0;
 for(int st=0;st<tot;st++){int bl=(st-nst)/NL,is=(st-nst)%NL;if(st<nst)is=-1;if(is==0)for(int i=0;i<NW;i++)w[i].D[0]=w[i].D[1]=w[i].D[2]=0;
  double sw=0,se=0;
  for(int i=0;i<NW;i++){Wk*k=&w[i];double t=0,lw=0,El;
   for(;;){double R=0;int m=0;static int fx[1296],ty[1296],kd[1296];
    for(int x=0;x<M;x++)if(k->n[x])for(int q=0;q<6;q++){int y=nb[6*x+q];if(!k->n[y]){ /* move x->y: d(1/2 rho u rho)=J_y-J_x+u0-u(x-y) */
      double e=exp(-(k->J[y]-k->J[x]+u[0]-u[dif[x*M+y]]));R+=e;fx[m]=x;ty[m]=y;kd[m]=q;rate[m]=e;m++;}}
    El=k->W-R;double dt=-log(1-U())/R;if(t+dt>tau){lw-=(El-ET)*(tau-t);break;}lw-=(El-ET)*dt;t+=dt;
    double z=U()*R;int j=0;while(j<m-1&&(z-=rate[j])>0)j++;int x=fx[j],y=ty[j];k->W+=k->P[y]-k->P[x]+r*(V[0]-V[dif[x*M+y]]);k->n[x]=0;k->n[y]=1;
    for(int q=0;q<M;q++){int p1=dif[y*M+q],p2=dif[x*M+q];k->J[q]+=u[p1]-u[p2];k->P[q]+=r*(V[p1]-V[p2]);}
    k->D[kd[j]%3]+=kd[j]<3?1:-1;}
   k->w=exp(lw);sw+=k->w;se+=k->w*El;}
  double E=se/sw;ET+=.1*(E-ET); if(st>=nst){Eac+=E;Wac+=1;ne++;}
  /* systematic resampling */
  double cs=0,off=U();int o=0;for(int i=0;i<NW;i++){cs+=w[i].w/sw*NW;while(o<NW&&o+off<cs){w2[o++]=w[i];}}while(o<NW)w2[o++]=w[NW-1];Wk*h=w;w=w2;w2=h;
  if(is>=0){double*a=a1+(bl*(NL+1)+is+1)*4;for(int i=0;i<NW;i++)for(int d=0;d<3;d++)if(L[d]==L[0]){double D=w[i].D[d]/L[d];int cnt=(L[0]==L[1])+(L[0]==L[2])+1;a[0]+=D*D/cnt/NW;a[1]+=cos(pi/2*D)/cnt/NW;a[2]+=cos(pi/4*D)/cnt/NW;a[3]+=cos(pi*D)/cnt/NW;}}
 }
 printf("r=%.2f %dx%dx%d cj=%.1f  E/M=%.5f (without mode zero, with self term)\n",r,L[0],L[1],L[2],cj,Eac/Wac/M);
 /* slopes between steps i1 and i2, error from 10 groups of blocks */
 int pr[4][2]={{2,8},{6,14},{10,24},{20,40}};
 for(int p=0;p<4;p++){int i1=pr[p][0],i2=pr[p][1];double dt=(i2-i1)*tau;double S[4]={0},Q[4]={0};int G=10;double A[11][4][2]={{{0}}};
  for(int b=0;b<nbl;b++)for(int k=0;k<4;k++){A[b%G][k][0]+=a1[(b*(NL+1)+i1)*4+k];A[b%G][k][1]+=a1[(b*(NL+1)+i2)*4+k];A[10][k][0]+=a1[(b*(NL+1)+i1)*4+k];A[10][k][1]+=a1[(b*(NL+1)+i2)*4+k];}
  double psi[4]={0,pi/2,pi/4,pi};
  for(int g=0;g<=G;g++)for(int k=0;k<4;k++){double x0=A[g][k][0],x1=A[g][k][1],f;if(g<G){x0=A[10][k][0]-x0;x1=A[10][k][1]-x1;}double nn=(g<G)?nbl*(G-1.)/G:nbl;
    if(k==0)f=(x1-x0)/nn/dt/2/L[0];else f=-log(x1/x0)/dt/psi[k]/psi[k]/L[0];
    f*=(double)L[0]*L[0]/ (M/L[0]) ; if(g==G)S[k]=f;else {Q[k]+=f*f;A[g][k][0]=f;}}
  for(int k=0;k<4;k++){double m=0,q=0;for(int g=0;g<G;g++)m+=A[g][k][0]/G;for(int g=0;g<G;g++)q+=pow(A[g][k][0]-m,2);Q[k]=sqrt(q*(G-1.)/G);}
  printf("  t %.2f..%.2f: [E(psi)-E(0)]/(psi^2 M/Lx^2): psi->0 %.4f(%.4f)  pi/4 %.4f(%.4f)  pi/2 %.4f(%.4f)  pi %.4f(%.4f)\n",i1*tau,i2*tau,S[0],Q[0],S[2],Q[2],S[1],Q[1],S[3],Q[3]);}
 return 0;}
