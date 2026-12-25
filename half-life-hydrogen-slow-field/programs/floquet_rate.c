// Decay rate of ONE-dimensional atoms in the field F cos(w t) x (not hydrogen). Floating point, no error bounds, no part of the proofs.
// pot 0: soft Coulomb -Z/sqrt(x^2+2) (E=-1/2 at Z=1, infinitely many excited levels); pot 1: -1.125 Z sech^2(x/0.8) (one level, E=-1/2 at Z=1).
// Field F cos(w t) x, smooth switch-on over nr half cycles, then constant. Strang splitting with FFT (Accelerate), absorber beyond 0.75 L.
// a_n = <psi0,psi(t_n)> at zeros of the field; loss per half cycle from ln|a_n|^2 in window A = [n0,n1], window B = [n1,nh]; H = whole [n0,nh].
// rest/loss = (probability in the box but not in psi0) / (loss per half cycle) at the end: about how many half cycles a lost electron stays in the box.
// usage: floquet_rate pot F Z nhalf dx dt nr gamma1 gamma2 ... ; cc -O3 -ffast-math floquet_rate.c -framework Accelerate   (macOS; the FFT is the one of vDSP)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
#include <Accelerate/Accelerate.h>
int main(int c,char**v){ int pot=atoi(v[1]);double F=atof(v[2]),Z=atof(v[3]);int nh=atoi(v[4]);double dx=atof(v[5]),dt0=atof(v[6]);int nr=atoi(v[7]);
 for(int g=8;g<c;g++){
  double gam=atof(v[g]),w=gam*F,al=F/w/w,L=2.5*al+60; int lg=1;while((1<<lg)*dx<2*L)lg++; int n=1<<lg; L=n*dx/2; if(lg>16){printf("REFUSED size\n");return 75;}
  FFTSetupD fs=vDSP_create_fftsetupD(lg,kFFTRadix2);
  double*a=malloc(n*8),*b=malloc(n*8),*vr=malloc(n*8),*vi=malloc(n*8),*kr=malloc(n*8),*ki=malloc(n*8),*V=malloc(n*8),*ab=malloc(n*8),*p0=malloc(n*8),*fr=malloc(n*8),*fi=malloc(n*8),*ek=malloc(n*8);
  DSPDoubleSplitComplex P={a,b}; double T=M_PI/w;int ns=(int)ceil(T/dt0);double h=T/ns;
  for(int i=0;i<n;i++){double x=(i-n/2)*dx,s=1/cosh(x/0.8);V[i]=pot?-1.125*Z*s*s:-Z/sqrt(x*x+2);double q=(fabs(x)-0.75*L)/(0.25*L);ab[i]=q>0?exp(-h*w*4*q*q*q):1;
   int j=i<n/2?i:i-n;double k=2*M_PI*j/(n*dx);ek[i]=0.5*k*k;p0[i]=exp(-fabs(x));vr[i]=cos(0.5*h*V[i]);vi[i]=-sin(0.5*h*V[i]);}
  // ground state by imaginary time with shrinking step, then the bound state of the split operator is close to it
  for(int st=0;st<4;st++){double d=0.2/pow(4,st);for(int it=0;it<(st?600:400);it++){for(int i=0;i<n;i++){a[i]=p0[i]*exp(-0.5*d*(V[i]+0.5));b[i]=0;}vDSP_fft_zipD(fs,&P,1,lg,1);for(int i=0;i<n;i++){double e=exp(-d*ek[i])/n;a[i]*=e;b[i]*=e;}vDSP_fft_zipD(fs,&P,1,lg,-1);double nn=0;for(int i=0;i<n;i++){p0[i]=a[i]*exp(-0.5*d*(V[i]+0.5));nn+=p0[i]*p0[i]*dx;}nn=1/sqrt(nn);for(int i=0;i<n;i++)p0[i]*=nn;}}
  double E=0;for(int i=0;i<n;i++){a[i]=p0[i];b[i]=0;E+=V[i]*p0[i]*p0[i]*dx;}vDSP_fft_zipD(fs,&P,1,lg,1);for(int i=0;i<n;i++)E+=ek[i]*(a[i]*a[i]+b[i]*b[i])*dx/n;
  for(int i=0;i<n;i++){a[i]=p0[i];b[i]=0;kr[i]=cos(h*ek[i])/n;ki[i]=-sin(h*ek[i])/n;}
  double*A=malloc((nh+1)*8);double t=-T/2,Tr=nr*T;A[0]=0;
  for(int j=1;j<=nh;j++){ for(int s=0;s<ns;s++){ double tm=t+h/2,e=tm+T/2<Tr?pow(sin(0.5*M_PI*(tm+T/2)/Tr),2):1,f=0.5*h*F*e*cos(w*tm);
     for(int i=0;i<n;i++)fr[i]=f*((i-n/2)*dx); int nn=n; vvsincos(fi,fr,fr,&nn);
     for(int i=0;i<n;i++){double cr=vr[i]*fr[i]-vi[i]*fi[i],ci=vr[i]*fi[i]+vi[i]*fr[i],r=a[i]*cr-b[i]*ci;b[i]=a[i]*ci+b[i]*cr;a[i]=r;fr[i]=cr;fi[i]=ci;}
     vDSP_fft_zipD(fs,&P,1,lg,1);for(int i=0;i<n;i++){double r=a[i]*kr[i]-b[i]*ki[i];b[i]=a[i]*ki[i]+b[i]*kr[i];a[i]=r;}vDSP_fft_zipD(fs,&P,1,lg,-1);
     for(int i=0;i<n;i++){double r=(a[i]*fr[i]-b[i]*fi[i])*ab[i];b[i]=(a[i]*fi[i]+b[i]*fr[i])*ab[i];a[i]=r;} t+=h;}
   double o1=0,o2=0;for(int i=0;i<n;i++){o1+=p0[i]*a[i]*dx;o2+=p0[i]*b[i]*dx;}A[j]=log(o1*o1+o2*o2);}
  double nrm=0;for(int i=0;i<n;i++)nrm+=(a[i]*a[i]+b[i]*b[i])*dx;
  int n0=nr+(nh-nr)/3,n1=nr+2*(nh-nr)/3;double rA=-(A[n1]-A[n0])/(n1-n0),rB=-(A[nh]-A[n1])/(nh-n1),R=-(A[nh]-A[n0])/(nh-n0);
  printf("RESULT pot %d F %.4f Z %.4f gamma %.5f E0 %.5f lossHC %.5e A %.4e B %.4e lnP %.4f FlnGamma %.4f n %d rest/loss %.2f\n",pot,F,Z,gam,E,R,rA,rB,A[nh],R>0?F*log(R/T):9.99,n,(nrm-exp(A[nh]))/R);fflush(stdout);
  free(a);free(b);free(vr);free(vi);free(kr);free(ki);free(V);free(ab);free(p0);free(fr);free(fi);free(ek);free(A);vDSP_destroy_fftsetupD(fs);} return 0;}
