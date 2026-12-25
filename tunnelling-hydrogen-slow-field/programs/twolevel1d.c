// Floating-point test, not part of any proof. One-dimensional well -0.75 sech^2(x/2): exactly two levels, -1/2 and -1/8 (gap 3/8 as in hydrogen).
// One half cycle of F cos(s) x, s = gamma F t, dressed states D_n as in (1.5). Prints the loss and the population of the excited level.
// usage: twolevel1d F gamma dx dt box vfac
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
typedef double complex C; int n,m;double dx,*x,*V;C *c1,*d1;
double Y(double y){double a=fabs(y);double r=a<=1?a:(a>=3?2:1+ (a-1) - (a-1)*(a-1)/4);return y>0?r:-r;} // smooth enough, <=|y|, constant 2 for a>=3
void st(C*p,C tau,C fz,double F,int cut){double o=-.5/(dx*dx);C io=tau/2*o,den=0;for(int j=0;j<n;j++){double f=F*x[j];C D=1/(dx*dx)+V[j]+.5-fz*(cut?Y(f):f);C h=D*p[j]+(j?o*p[j-1]:0)+(j<n-1?o*p[j+1]:0);d1[j]=p[j]-tau/2*h;C dg=1+tau/2*D;if(j){den=dg-io*c1[j-1];d1[j]=(d1[j]-io*d1[j-1])/den;}else{den=dg;d1[j]/=den;}c1[j]=io/den;}
 p[n-1]=d1[n-1];for(int j=n-2;j>=0;j--)p[j]=d1[j]-c1[j]*p[j+1];}
int main(int ac,char**av){double F=atof(av[1]),g=atof(av[2]);dx=atof(av[3]);double dt=atof(av[4]),box=atof(av[5]),vf=atof(av[6]);m=box/dx;n=2*m+1;x=malloc(8*n);V=malloc(8*n);c1=malloc(16*n);d1=malloc(16*n);C*p=malloc(16*n),*D0=malloc(16*n),*q=malloc(16*n);
 for(int j=0;j<n;j++){x[j]=(j-m)*dx;double s=1/cosh(x[j]/2);V[j]=-.75*s*s;p[j]=s*s;}
 // discrete ground state: relax with field 0
 for(int k=0;k<400;k++){st(p,0.2,0,F,1);double s=0;for(int j=0;j<n;j++)s+=creal(p[j]*conj(p[j]))*dx;s=1/sqrt(s);for(int j=0;j<n;j++)p[j]*=s;}
 double vs=vf*asinh(2*g)/g;long K=vs/F/dt+1;double h=vs/F/K;for(long k=0;k<K;k++)st(p,h,I*sinh(g*F*(vs/F-(k+.5)*h)),F,1);double s=0;for(int j=0;j<n;j++)s+=creal(p[j]*conj(p[j]))*dx;s=1/sqrt(s);for(int j=0;j<n;j++){p[j]*=s;D0[j]=conj(p[j]);}
 long N=M_PI/(g*F)/dt+1;double ht=M_PI/(g*F)/N;for(long k=0;k<N;k++)st(p,I*ht,cos(-M_PI/2+M_PI*(k+.5)/N),F,0);
 C a=0;for(int j=0;j<n;j++)a+=conj(D0[j])*p[j]*dx;double L=0,nn=0;C e=0;for(int j=0;j<n;j++){C r=p[j]-a*D0[j];L+=creal(r*conj(r))*dx;double z=tanh(x[j]/2)/cosh(x[j]/2);nn+=z*z*dx;e+=z*r*dx;}
 double edge=cabs(p[0])+cabs(p[n-1]);printf("%g %g L=%.6e exc=%.3e edge=%.1e\n",F,g,L,creal(e*conj(e))/nn,edge);}
