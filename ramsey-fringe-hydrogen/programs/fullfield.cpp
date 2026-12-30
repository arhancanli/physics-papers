// Test in floating point, not part of the proofs: the four spin levels of hydrogen along a classical path, full oscillating field (no rotating wave approximation).
// usage: fullfield B0[T] bz[T] bperp[T] speed[m/s] w[m] L[m] rho[m] phi(phase) mode(0 full, 1 rotating wave model) steps_per_cycle [vx]
// prints P at the two servo points, the shift of the servo centre minus the quadratic Zeeman shift, relative to w0
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <complex>
#include <vector>
#include <fstream>
typedef std::complex<double> C; const C I(0,1);
const double muB=9.2740100657e-24, muN=5.0507837393e-27, hb=1.054571817e-34, c=299792458, w0=2*M_PI*1420405751.768;
const double mue=1.00115965218*muB, mup=2.7928473446*muN, p=(mue+mup)/hb, m=(mue-mup)/hb;
struct V3{double x,y,z;};
double B0,bz,bp,v,w,L,rho,phi,vx,b1,k; int mode,spc;
static V3 mic(double x,double y,double z){ double r2=x*x+y*y, r=sqrt(r2); double S=0,Sr=0; for(int j=0;j<2;j++){ double u=(z-j*L)/w; if(fabs(u)>12) continue; double g=b1*exp(-u*u/2),g1=-u*g/w,g2=(u*u-1)*g/w/w,g3=-(u*u*u-3*u)*g/w/w/w; S+=g-r2/4*(g2+k*k*g); Sr+=-0.5*(g1-r2/8*(g3+k*k*g1)); } return {x*Sr,y*Sr,S}; }
static V3 sta(double x,double y,double z){ double l=0.05; return {bp*cos(z/l), 0, B0+bz*cos(z/(2*l)+0.3)}; }   // transverse gradients of the static field left out here
// state: s, ux, uy, uz ; i u' = -d u + i m B x u + p e^{i th} B s ; i s' = p e^{-i th} B.u
static void rhs(double t,double d,double om,const C*a,C*o){ double x=rho+vx*(t-(6*w+L/2)/v), z=v*t-6*w; V3 g=mic(x,0,z), s=sta(x,0,z); C F[3],G[3];
  double th=fmod(om*t,2*M_PI)+phi, ct=cos(th), st=sin(th); double bx,by,bzz;
  if(mode==0){ bx=s.x+g.x*ct; by=s.y+g.y*ct; bzz=s.z+g.z*ct; C e(ct,st); F[0]=p*bx*e;F[1]=p*by*e;F[2]=p*bzz*e; }
  else { bx=s.x;by=s.y;bzz=s.z; F[0]=p*g.x/2;F[1]=p*g.y/2;F[2]=p*g.z/2; }
  for(int j=0;j<3;j++)G[j]=conj(F[j]);
  const C S=a[0],*u=a+1; o[0]=-I*(G[0]*u[0]+G[1]*u[1]+G[2]*u[2]);
  o[1]=-I*(-d*u[0]+F[0]*S)+m*(by*u[2]-bzz*u[1]); o[2]=-I*(-d*u[1]+F[1]*S)+m*(bzz*u[0]-bx*u[2]); o[3]=-I*(-d*u[2]+F[2]*S)+m*(bx*u[1]-by*u[0]); }
static double P(double d){ double om=w0+d, T=(L+12*w)/v; long n=(mode==0)?(long)(T*om/(2*M_PI)*spc):200000; double h=T/n; double al=0.5*atan(2*p*B0/w0); if(mode) al=0;
  C a[4],k1[4],k2[4],k3[4],k4[4],b[4]; a[0]=cos(al);a[1]=a[2]=0;a[3]=-sin(al)*exp(I*phi);
  for(long i=0;i<n;i++){ double t=i*h; rhs(t,d,om,a,k1); for(int j=0;j<4;j++)b[j]=a[j]+h/2*k1[j]; rhs(t+h/2,d,om,b,k2); for(int j=0;j<4;j++)b[j]=a[j]+h/2*k2[j]; rhs(t+h/2,d,om,b,k3); for(int j=0;j<4;j++)b[j]=a[j]+h*k3[j]; rhs(t+h,d,om,b,k4); for(int j=0;j<4;j++)a[j]+=h/6*(k1[j]+2.*k2[j]+2.*k3[j]+k4[j]); }
  C z=cos(al)*a[3]+sin(al)*exp(I*(fmod(om*T,2*M_PI)+phi))*a[0]; double N=0; for(int j=0;j<4;j++)N+=norm(a[j]); if(fabs(N-1)>1e-7)printf("  norm error %.1e\n",N-1); return norm(z)/N; }
int main(int n,char**q){ if(n<11){puts("args");return 1;} B0=atof(q[1]);bz=atof(q[2]);bp=atof(q[3]);v=atof(q[4]);w=atof(q[5]);L=atof(q[6]);rho=atof(q[7]);phi=atof(q[8]);mode=atoi(q[9]);spc=atoi(q[10]);vx=n>11?atof(q[11]):0;
  k=w0/c; b1=(M_PI/2)*1000/(sqrt(2*M_PI)*w)/p; double T=L/v, D=M_PI/2*1000/L, Z=mode?0:2*p*p*B0*B0/w0;
  double P1=P(Z+D),P2=P(Z-D), h=0.02*D, P3=P(Z+D+h),P4=P(Z-D+h); double sl=((P3-P4)-(P1-P2))/h, x=-(P1-P2)/sl;
  double Om=p*b1, bs=-Om*Om/(4*w0)*sqrt(M_PI)*w/v*2;     // integral of the Bloch-Siegert shift of the detuning over both zones (rad), for comparison
  printf("P %.9f %.9f  odd %.3e slope/T %.4f  centre-Z %.4e rad/s = %.3e of w0 ; Z %.4f rad/s ; BS phase %.3e -> naive %.3e\n",P1,P2,P1-P2,sl/T,x,x/w0,Z,bs,-bs/T/w0); }
