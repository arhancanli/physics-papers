// Floating-point test, not part of any proof. Hydrogen in three dimensions, i psi_t = (p^2/2 - 1/r - F f(w t) z) psi, m=0,
// psi = sum_l u_l(r)/r Y_l0, w = gamma F. Prints the probability to have left the ground state after the pulse.
// Lattice Coulomb potential chosen so that r e^{-r} is the EXACT lattice ground state with E=-1/2.
// Unitary split step (pair rotations in l, Crank-Nicolson in r) + absorbing mask far outside the exit 1/(2F).
// usage: hydrogen3d F gamma pulse dr dt R L [nmax]; with nmax the population of the levels 4..nmax is printed.
// pulse 0: cos(s)exp(-(s/1.5)^2), 1: (1-2s^2)exp(-s^2), 2: sech(s)^4
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
typedef double complex C;
static double pulse(int k,double s){if(k==0)return cos(s)*exp(-s*s/2.25);if(k==1)return (1-2*s*s)*exp(-s*s);double c=1/cosh(s);return c*c*c*c;}
int main(int a,char**v){double F=atof(v[1]),g=atof(v[2]);int k=atoi(v[3]);double dr=atof(v[4]),dt=atof(v[5]),R=atof(v[6]);int L=atoi(v[7]);
 int N=(int)(R/dr);double w=g*F;
 C*u=calloc((size_t)N*L,16),*cp=malloc((size_t)N*L*16),*dn=malloc((size_t)N*L*16),*r=malloc(N*16);double*V=malloc(N*8),*x=malloc(N*8),*g0=malloc(N*8),*mask=malloc(N*8);
 double nn=0;for(int i=0;i<N;i++){x[i]=(i+1)*dr;V[i]=-0.5+(cosh(dr)-1)/(dr*dr)-sinh(dr)/(dr*x[i]);g0[i]=x[i]*exp(-x[i]);nn+=g0[i]*g0[i];double e=(x[i]-0.7*R)/(0.3*R);mask[i]=e>0?exp(-e*e*e*dt*1.5):1;}
 for(int i=0;i<N;i++){g0[i]/=sqrt(nn);u[i]=g0[i];}
 double od=-0.5/(dr*dr);C io=I*dt/2*od;
 #define D(l,i) (1/(dr*dr)+V[i]+0.5*(l)*((l)+1.0)/(x[i]*x[i]))
 for(int l=0;l<L;l++){C*c=cp+(size_t)l*N,*d=dn+(size_t)l*N;for(int i=0;i<N;i++){C den=1+I*dt/2*D(l,i)-(i?io*c[i-1]:0);d[i]=1/den;c[i]=io*d[i];}}
 double S=k==0?4.8:(k==1?4.2:5.0);long T=(long)(2*S/w/dt);long extra=(long)(60/dt);double pk=0;
 for(long n=0;n<T+extra;n++){double s=-S+w*(n+0.5)*dt;double f=n<T?pulse(k,s):0;double q0=0.5*(dt/2)*F*f; // half of the half step angle
  for(int h=0;h<2;h++){
   if(f!=0)for(int o=0;o<2;o++){int par=h==0?o:1-o;for(int l=par;l+1<L;l+=2){double cl=(l+1)/sqrt((2*l+1.0)*(2*l+3.0));C*A=u+(size_t)l*N,*B=A+N;
     for(int i=0;i<N;i++){double q=q0*x[i]*cl,z=1/(1+q*q),co=(1-q*q)*z,si=2*q*z;C y=A[i],t=B[i];A[i]=co*y+I*si*t;B[i]=co*t+I*si*y;}}}
   if(h==0)for(int l=0;l<L;l++){C*p=u+(size_t)l*N,*c=cp+(size_t)l*N,*d=dn+(size_t)l*N;
     for(int i=0;i<N;i++){C y=D(l,i)*p[i];if(i)y+=od*p[i-1];if(i<N-1)y+=od*p[i+1];r[i]=p[i]-I*dt/2*y;}
     r[0]*=d[0];for(int i=1;i<N;i++)r[i]=(r[i]-io*r[i-1])*d[i];p[N-1]=r[N-1];for(int i=N-2;i>=0;i--)p[i]=r[i]-c[i]*p[i+1];
     for(int i=(int)(0.7*N);i<N;i++)p[i]*=mask[i];}}
 }
 C am=0;for(int i=0;i<N;i++)am+=g0[i]*u[i];double loss=1-creal(am*conj(am)),tot=0,top=0;for(size_t j=0;j<(size_t)N*L;j++){double y=creal(u[j]*conj(u[j]));tot+=y;if(j/N>=(size_t)L-3)top+=y;}
 // levels n=2,3 with lattice eigenvectors by inverse iteration
 double Pn[4]={0};for(int nq=2;nq<4;nq++)for(int l=0;l<nq;l++){double E=-0.5/nq/nq-1e-5;double*e=malloc(N*8),*cc=malloc(N*8);for(int i=0;i<N;i++)e[i]=pow(x[i],l+1)*exp(-x[i]/nq)*(nq==2&&l==0?1-x[i]/2:nq==3&&l==0?1-2*x[i]/3+2*x[i]*x[i]/27:nq==3&&l==1?1-x[i]/6:1);
  for(int it=0;it<6;it++){double b=D(l,0)-E;cc[0]=od/b;e[0]/=b;for(int i=1;i<N;i++){b=D(l,i)-E-od*cc[i-1];cc[i]=od/b;e[i]=(e[i]-od*e[i-1])/b;}for(int i=N-2;i>=0;i--)e[i]-=cc[i]*e[i+1];double z=0;for(int i=0;i<N;i++)z+=e[i]*e[i];z=1/sqrt(z);for(int i=0;i<N;i++)e[i]*=z;}
  C o=0;for(int i=0;i<N;i++)o+=e[i]*u[(size_t)l*N+i];Pn[nq]+=creal(o*conj(o));free(e);free(cc);}
 if(a>8){int nm=atoi(v[8]);double tot2=0;for(int nq=4;nq<=nm;nq++){double sn=0;for(int l=0;l<nq&&l<L;l++){double E=-0.5/nq/nq*(1+1e-4);double*e=malloc(N*8),*cc=malloc(N*8);srand(7);for(int i=0;i<N;i++)e[i]=rand()/(double)RAND_MAX-0.5;
  for(int it=0;it<8;it++){double b=D(l,0)-E;cc[0]=od/b;e[0]/=b;for(int i=1;i<N;i++){b=D(l,i)-E-od*cc[i-1];cc[i]=od/b;e[i]=(e[i]-od*e[i-1])/b;}for(int i=N-2;i>=0;i--)e[i]-=cc[i]*e[i+1];double z=0;for(int i=0;i<N;i++)z+=e[i]*e[i];z=1/sqrt(z);for(int i=0;i<N;i++)e[i]*=z;}
  C o=0;for(int i=0;i<N;i++)o+=e[i]*u[(size_t)l*N+i];sn+=creal(o*conj(o));free(e);free(cc);}tot2+=sn;}
  printf("RYDBERG pulse=%d F=%.3f gamma=%.3f P(n=4..%d)=%.4e fraction of loss=%.4e\n",k,F,g,nm,tot2,tot2/loss);}
 // quasi-static loss: int Gamma dt, Gamma=(4/F)exp(-2/3F) and with the known leading correction exp(-(107/12)F)
 double Q=0,Q1=0;int K=400000;for(int j=0;j<K;j++){double s=-S+2*S*(j+0.5)/K,f=fabs(pulse(k,s))*F;if(f>1e-3){double G=4/f*exp(-2/(3*f));Q+=G*2*S/K/w;Q1+=G*exp(-107*f/12)*2*S/K/w;}}
 printf("H3D pulse=%d F=%.4f gamma=%.3f loss=%.5e absorbed=%.4e box_rest=%.4e P2=%.3e P3=%.3e topl=%.1e Q=%.4e Qcorr=%.4e loss/Qcorr=%.4f -F*log(loss)=%.4f [2/3=0.6667]\n",k,F,g,loss,1-tot,tot-(1-loss),Pn[2],Pn[3],top,Q,Q1,loss/Q1,-F*log(loss));return 0;}
