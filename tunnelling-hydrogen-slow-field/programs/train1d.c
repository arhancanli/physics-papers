// Floating-point test, not part of any proof. One-dimensional zero-range atom (attractive delta potential, energy -1/2).
// Field F f(s), s = gamma F t, f(s) = cos(s) times a window with smooth ramps: n full peaks, the outer peaks of the ramps stay below 0.72.
// The loss is measured from the free ground state long before to long after the pulse: no dressed state is needed.
// usage: train1d F gamma n dx dt box
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
typedef double complex C;
int main(int a,char**v){double F=atof(v[1]),g=atof(v[2]);int np=atoi(v[3]);double dx=atof(v[4]),dt=atof(v[5]),box=atof(v[6]);int M=(int)(box/dx),n=2*M+1;
 double w=g*F,sw=0.35,s1=-M_PI,s2=np*M_PI;C*p=malloc(n*16),*r=malloc(n*16),*c=malloc(n*16);double*x=malloc(n*8),*g0=malloc(n*8),*mask=malloc(n*8);
 double ch=1+dx*dx/2,q=ch-sqrt(ch*ch-1),V0=-(1/q-q)/(2*dx*dx),z=0;for(int j=0;j<n;j++){x[j]=(j-M)*dx;g0[j]=pow(q,abs(j-M));z+=g0[j]*g0[j];double e=(fabs(x[j])-0.8*box)/(0.2*box);mask[j]=e>0?exp(-3*e*e*e*dt):1;}
 z=1/sqrt(z);for(int j=0;j<n;j++){g0[j]*=z;p[j]=g0[j];}double sa=s1-13*sw,sb=s2+13*sw;long T=(long)((sb-sa)/w/dt);double od=-0.5/(dx*dx),mx=0;C io=I*dt/2*od;
 for(long k=0;k<T;k++){double s=sa+w*(k+0.5)*dt,W=0.5*(tanh((s-s1)/(2*sw))-tanh((s-s2)/(2*sw))),f=cos(s)*W;if((s<-M_PI/2||s>np*M_PI-M_PI/2)&&fabs(f)>mx)mx=fabs(f);
  for(int j=0;j<n;j++){double d=1/(dx*dx)-F*f*x[j]+(j==M?V0:0);C y=d*p[j];if(j)y+=od*p[j-1];if(j<n-1)y+=od*p[j+1];r[j]=p[j]-I*dt/2*y;}
  C b=1+I*dt/2*(1/(dx*dx)-F*f*x[0]);c[0]=io/b;r[0]/=b;for(int j=1;j<n;j++){b=1+I*dt/2*(1/(dx*dx)-F*f*x[j]+(j==M?V0:0))-io*c[j-1];c[j]=io/b;r[j]=(r[j]-io*r[j-1])/b;}
  p[n-1]=r[n-1];for(int j=n-2;j>=0;j--)p[j]=r[j]-c[j]*p[j+1];for(int j=0;j<n;j++)p[j]*=mask[j];}
 C am=0;for(int j=0;j<n;j++)am+=g0[j]*p[j];double loss=1-creal(am*conj(am));
 printf("TRAIN1D F=%.4f gamma=%.3f n=%d W=%.5e side_max=%.3f -F*log(W)=%.4f bracket: exp(-(2/3+.1)/F)=%.2e exp(-(2/3-.1)/F)=%.2e\n",F,g,np,loss,mx,-F*log(loss),exp(-(2./3+.1)/F),exp(-(2./3-.1)/F));return 0;}
