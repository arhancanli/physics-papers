// Floating-point test, not part of any proof. One-dimensional zero-range atom, field F cos(s), s = gamma F t, ONE half cycle s in [-pi/2,pi/2].
// Dressed states D_n by the imaginary-time flow (1.5) from height v* = vfac*asinh(2 gamma)/gamma; here the cut field is Y(y)=y (|y|<=1), +-1 outside.
// Crank-Nicolson, complex tridiagonal. Prints W1 = 1-|<D1,psi>|^2.  usage: halfcycle1d F gamma dx dt box vfac
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
typedef double complex C; static int n,m; static double dx,*x,*V,*mask; static C*cp,*r;
static void step(C*p,C tau,C fld,double F,int cut){ // p <- (1+tau/2 H)^-1 (1-tau/2 H) p, H=-d2/2+V-fld*Y+1/2
 double od=-0.5/(dx*dx);C io=tau/2*od;
 #define DG(j) (1/(dx*dx)+V[j]+0.5-fld*(cut&&fabs(F*x[j])>1?(x[j]>0?1:-1):F*x[j]))
 for(int j=0;j<n;j++){C h=DG(j)*p[j];if(j)h+=od*p[j-1];if(j<n-1)h+=od*p[j+1];r[j]=p[j]-tau/2*h;}
 C den=1+tau/2*DG(0);cp[0]=io/den;r[0]/=den;
 for(int j=1;j<n;j++){den=1+tau/2*DG(j)-io*cp[j-1];cp[j]=io/den;r[j]=(r[j]-io*r[j-1])/den;}
 p[n-1]=r[n-1];for(int j=n-2;j>=0;j--){r[j]-=cp[j]*r[j+1];p[j]=r[j];}}
static void norm(C*p){double s=0;for(int j=0;j<n;j++)s+=creal(p[j]*conj(p[j]))*dx;s=sqrt(s);for(int j=0;j<n;j++)p[j]/=s;}
int main(int c,char**v){double F=atof(v[1]),g=atof(v[2]);dx=atof(v[3]);double dt=atof(v[4]),box=atof(v[5]),vf=atof(v[6]);m=(int)(box/dx);n=2*m+1;
 x=malloc(n*8);V=malloc(n*8);cp=malloc(n*16);r=malloc(n*16);C*p=malloc(n*16),*D=malloc(n*16);double b=1+dx*dx/2,q=b-sqrt(b*b-1);
 for(int j=0;j<n;j++){x[j]=(j-m)*dx;V[j]=j==m?-(1/q-q)/(2*dx*dx):0;p[j]=pow(q,abs(j-m));}
 double vs=vf*asinh(2*g)/g;long K=(long)(vs/F/dt)+1;double h=vs/F/K;
 for(long k=0;k<K;k++){double sg=g*F*(vs/F-(k+0.5)*h);step(p,h,I*sinh(sg),F,1);}norm(p);for(int j=0;j<n;j++)D[j]=conj(p[j]);
 long N=(long)(M_PI/(g*F)/dt)+1;double ht=M_PI/(g*F)/N;for(long k=0;k<N;k++)step(p,I*ht,cos(-M_PI/2+M_PI*(k+0.5)/N),F,0);
 C a=0;for(int j=0;j<n;j++)a+=conj(D[j])*p[j]*dx;double L=0;for(int j=0;j<n;j++){C e=p[j]-a*D[j];L+=creal(e*conj(e))*dx;}
 double G=1.5/g*((1+0.5/g/g)*asinh(g)-sqrt(1+g*g)/(2*g));printf("%g %g W1=%.6e  exp(-(2/3)g/F)=%.4e  F*log=%.5f 2g/3=%.5f\n",F,g,L,exp(-2*G/3/F),F*log(L),2*G/3);}
