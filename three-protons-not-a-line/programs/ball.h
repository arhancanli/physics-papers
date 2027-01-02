// midpoint-radius arithmetic in double precision. Every result r encloses the exact value for all points of the operands.
// Rounding: |fl(x)-x| <= 2^-53|x| (or 2^-1075 near zero). U=2^-52 doubles this bound, G=1+2^-49 covers the rounding of the radius itself, TINY the underflow.
#pragma once
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include "boystab.h"
#ifdef __FAST_MATH__
#error "no -ffast-math"
#endif
static const double U_=0x1p-52,G_=1+0x1p-49,TI=1e-290;
struct B{double m,r;B():m(0),r(0){}B(double x):m(x),r(0){}B(double x,double y):m(x),r(y){}
 double hi()const{return m+r+(fabs(m)+r)*U_*2;}double lo()const{return m-r-(fabs(m)+r)*U_*2;}double mag()const{return (fabs(m)+r)*G_;}};
static inline B operator+(B a,B b){double m=a.m+b.m;return B(m,(a.r+b.r+fabs(m)*U_)*G_+TI);}
static inline B operator-(B a,B b){double m=a.m-b.m;return B(m,(a.r+b.r+fabs(m)*U_)*G_+TI);}
static inline B operator-(B a){return B(-a.m,a.r);}
static inline B operator*(B a,B b){double m=a.m*b.m;return B(m,(fabs(a.m)*b.r+a.r*(fabs(b.m)+b.r)+fabs(m)*U_)*G_+TI);}
static inline void bad(const char*s){fprintf(stderr,"BALL FAIL %s\n",s);printf("RESULT FAIL %s\n",s);exit(3);}
static inline B inv(B b){double a=fabs(b.m),d=(a-b.r)*(1-0x1p-50);if(!(d>0))bad("inv");double m=1/b.m;return B(m,(b.r/(a*d)+fabs(m)*U_)*G_+TI);}
static inline B operator/(B a,B b){return a*inv(b);}
static inline B sqr(B a){double m=a.m*a.m;return B(m,(2*fabs(a.m)*a.r+a.r*a.r+m*U_)*G_+TI);}
static inline B bsqrt(B a){if(!(a.m-a.r*G_>0))bad("sqrt");double m=std::sqrt(a.m);return B(m,(a.r/m+m*U_)*G_+TI);}  // |sqrt x-sqrt m|<=|x-m|/sqrt m
static inline B half(B a){return B(a.m*.5,a.r*.5);} static inline B dbl(B a){return B(a.m*2,a.r*2);}
// exp of a double, relative error below 4e-15 for |x|<=700: argument reduction with a two-part ln 2, Taylor degree 14 on |t|<=.3466 (remainder<1e-18)
static inline double expd(double x){double k=std::floor(x*1.4426950408889634+.5);double t=(x-k*0x1.62e42fee00000p-1)-k*0x1.a39ef35793c76p-33;
 double p=1+t*(1+t*(1./2+t*(1./6+t*(1./24+t*(1./120+t*(1./720+t*(1./5040+t*(1./40320+t*(1./362880+t*(1./3628800+t*(1./39916800+t*(1./479001600+t*(1./6227020800.+t*(1./87178291200.))))))))))))));
 return std::ldexp(p,(int)k);}
static inline B bexp(B a){if(a.m+a.r>690)bad("exp");if(a.m<-690){return B(0,a.r<1?1e-290*3e0:(a.m+a.r<-690?1e-290:(bad("exp2"),1.)));}
 double e=expd(a.m);double g=a.r<.5?a.r*(1+a.r):expd(a.r)*(1+1e-14)-1;return B(e,(e*(g+4e-15*(1+g)))*G_+TI);}
static const B PI_(3.141592653589793,1.3e-16),SPI(1.7724538509055161,2e-16),C2P(0.79788456080286541,2e-16); // pi, sqrt(pi), sqrt(2/pi)
static const double IFK[10]={1,1,1./2,1./6,1./24,1./120,1./720,1./5040,1./40320,1./362880};
// Boys functions F_0..F_nmax (nmax<=4) of a ball X>=0
static inline void boys(B X,int nmax,B*F){double x=X.m;if(!(x>=0)){if(x+X.r<0)bad("boys");x=0;X.r=X.r+fabs(X.m);X.m=0;}
 if(x<39.9){int i=(int)std::floor(x*8+.5);double d=x-i*.125;const double*T=FT[i];
  double g=X.r<.5?X.r*(1+X.r):-1;if(g<0)g=expd(X.r)*(1+1e-14)-1;  // F(X-r)<=F(X)e^r, F decreasing
  double pw[9];pw[0]=1;for(int k=1;k<9;k++)pw[k]=pw[k-1]*(-d);
  for(int n=0;n<=nmax;n++){double s=0;for(int k=8;k>=0;k--)s+=T[n+k]*pw[k]*IFK[k];F[n]=B(s,(s*(6e-15*(1+g)+g)+1e-17)*G_);}  // remainder (1/16)^9/9!/19<1e-17
 }else{if(x-X.r<39.8){double lo=x-X.r;if(lo<0)lo=0;F[0]=B(.5*(1+0),.5);for(int n=0;n<=nmax;n++)F[n]=B(.5/(2*n+1),.5/(2*n+1)*G_);(void)lo;return;}
  B i=inv(X);F[0]=half(SPI*bsqrt(i));for(int n=0;n<nmax;n++)F[n+1]=F[n]*i*B(n+.5);for(int n=0;n<=nmax;n++)F[n].r=(F[n].r+2e-19)*G_;}} // upper tail <= e^-X/(X-4)<=e^-39.8/35.8<2e-19
