// Polynomials in (s,m), |s|<=1, |m|<=1, with one error bound: a value stands for every function f with |f-p|<=e on the square.
// m is the scaled mass (M=M0+tau*m), s the scaled place inside one piece of the star.  Written for this program only (no library).
#pragma once
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <vector>
#include <string>
#include <algorithm>
#include <stdexcept>
#ifndef NS
#define NS 18
#endif
#ifndef NM
#define NM 8
#endif
using std::vector; using std::min; using std::max;
static int CS=NS, CM=NM;        // degrees in use
static double VLIM=.8;            // largest relative variation of the base of a power (smaller while the mesh is built)
static bool RIG=true;           // false: no error bounds (only for the search of the approximate star)
static const double UU=1.2e-16, GR=1+1e-10; // UU> 2^-53; GR covers the rounding of sums of less than 1e5 non-negative terms
struct Err:std::runtime_error{Err(const char*s):std::runtime_error(s){}};
struct P{ int ds,dm; double e; double c[NM+1][NS+1];
  P(){ds=dm=0;e=0;memset(c,0,sizeof c);} P(double a){ds=dm=0;e=0;memset(c,0,sizeof c);c[0][0]=a;} P(double a,double er):P(a){e=er;}
  bool zero()const{ if(e!=0)return false; for(int j=0;j<=dm;j++)for(int i=0;i<=ds;i++)if(c[j][i]!=0)return false; return true; } };
struct Nrm{ double n,w,S[NS+1],M[NM+1]; };   // sum |c|, sum (i+1)(j+1)|c|, sums by degree
static void norms(const P&a,Nrm&r){ r.n=r.w=0; for(int i=0;i<=a.ds;i++)r.S[i]=0; for(int j=0;j<=a.dm;j++){double q=0,w=0;for(int i=0;i<=a.ds;i++){double x=fabs(a.c[j][i]);r.S[i]+=x;q+=x;w+=x*(i+1);}r.M[j]=q;r.n+=q;r.w+=w*(j+1);} }
static double nrm(const P&a){double q=0;for(int j=0;j<=a.dm;j++)for(int i=0;i<=a.ds;i++)q+=fabs(a.c[j][i]);return q*GR;}
static double sup(const P&a){return (nrm(a)+a.e)*GR;}           // sup |f| over the square
static P operator+(const P&a,const P&b){ P r; r.ds=max(a.ds,b.ds);r.dm=max(a.dm,b.dm); double q=0; for(int j=0;j<=r.dm;j++)for(int i=0;i<=r.ds;i++){r.c[j][i]=a.c[j][i]+b.c[j][i];q+=fabs(r.c[j][i]);} if(RIG)r.e=(a.e+b.e+UU*q)*GR; return r; }
static P operator-(const P&a){ P r=a; for(int j=0;j<=r.dm;j++)for(int i=0;i<=r.ds;i++)r.c[j][i]=-r.c[j][i]; return r; }
static P operator-(const P&a,const P&b){return a+(-b);}
static P operator*(const P&a,double b){ P r=a; double q=0; for(int j=0;j<=r.dm;j++)for(int i=0;i<=r.ds;i++){r.c[j][i]*=b;q+=fabs(r.c[j][i]);} if(RIG)r.e=(a.e*fabs(b)+UU*q)*GR; return r; }
// product: a coefficient of degree (i,j) is a sum of at most (i+1)(j+1) products, so all rounding errors together are <= 2 UU w(a) w(b)
static P operator*(const P&a,const P&b){ P r; if(a.zero()||b.zero())return r; int fs=a.ds+b.ds,fm=a.dm+b.dm; r.ds=min(CS,fs);r.dm=min(CM,fm);
  for(int j=0;j<=min(a.dm,r.dm);j++)for(int i=0;i<=min(a.ds,r.ds);i++){ double x=a.c[j][i]; if(x==0)continue; int n=min(b.ds,r.ds-i); for(int k=0;k<=min(b.dm,r.dm-j);k++){ double*o=&r.c[j+k][i]; const double*y=b.c[k]; for(int l=0;l<=n;l++)o[l]+=x*y[l]; } }
  if(RIG){ Nrm A,B;norms(a,A);norms(b,B); double dr=0; if(fs>r.ds)for(int i=0;i<=a.ds;i++)for(int l=max(0,r.ds-i+1);l<=b.ds;l++)dr+=A.S[i]*B.S[l]; if(fm>r.dm)for(int j=0;j<=a.dm;j++)for(int l=max(0,r.dm-j+1);l<=b.dm;l++)dr+=A.M[j]*B.M[l];
    r.e=(A.n*b.e+B.n*a.e+a.e*b.e+dr+2*UU*A.w*B.w+1e-300)*GR; } return r; }
// exp of a number: k ln2 removed with a 32-bit head, Taylor sum; relative error below 2e-15 (reduction 5e-17, sum 4 units)
static const double RE=2e-15;
static double expd(double x){ if(!(x<700))throw Err("exp range"); if(x<-690)return 0; double k=nearbyint(x*1.4426950408889634),r=(x-k*6.93147180369123816490e-01)-k*1.90821492927058770002e-10,s=1; for(int n=22;n>=1;n--)s=1+s*r/n; return ldexp(s,(int)k); }
static double expup(double x){return x<-690?1e-299:expd(x)*(1+1e-14);}
static P wid(P a,double e){a.e=(a.e+e)*GR;return a;}
static P Pexp(const P&a){ double c0=a.c[0][0]; P d=a; d.c[0][0]=0; double q=sup(d); int k=0; while(q>0.7){q*=.5;k++;} if(k>12)throw Err("exp: argument varies too much"); if(k)d=d*ldexp(1.0,-k); int m=1; double t=q; while(t>1e-18&&m<40){m++;t*=q/m;} // remainder sum_{n>m} q^n/n! <= t*q/(m+1)*2
  P s(1.0); for(int n=m;n>=1;n--)s=P(1.0)+s*(d*(1.0/n)); /* 1/n rounded: relative UU, covered below */ if(RIG)s.e=(s.e+2*t*q+(m*2*UU)*2*q*exp(q))*GR; for(int i=0;i<k;i++)s=s*s; double E=expd(c0); s=s*E; if(RIG){double b=nrm(s); s.e=(s.e+RE*b+(E==0?1e-299*expup(sup(d)*ldexp(1.0,k)):0))*GR;} return s; }
static double lnd(double x,double&er){ if(!(x>0))throw Err("log<=0"); double y=log(x); double r=x*expd(-y)-1; er=6e-15+2*r*r+2*UU*fabs(y); return y+r; }  // x e^{-y}=1+r, |error of r|<4e-15
static P binser(const P&a,double al,double&c0){ // (1+d)^al with a=c0(1+d), |al|<=1: |binomial|<=1, remainder q^{m+1}/(1-q)
  c0=a.c[0][0]; if(!(c0>0))throw Err("power of <=0"); P d=a*(1/c0); d.c[0][0]=0; if(RIG)d.e=(d.e+3*UU)*GR; double q=sup(d); if(!(q<VLIM))throw Err("power: argument varies too much"); int m=1;double t=q;while(t>1e-18*(1-q)&&m<160){m++;t*=q;} P s(1.0); for(int n=m;n>=1;n--)s=P(1.0)+s*(d*((al-n+1)/n)); if(RIG)s.e=(s.e+t*q/(1-q)*1.01+(m*4*UU)*q/(1-q)/(1-q))*GR; return s; }
static P Pinv(const P&a){ if(a.c[0][0]<0)return -Pinv(-a); double c0; P s=binser(a,-1,c0); s=s*(1/c0); if(RIG)s.e=(s.e+UU*nrm(s))*GR; return s; }
static P Ppow(const P&a,double al,double der=0){ double c0; P s=binser(a,al,c0); double er; double l=lnd(c0,er); double x=al*l; s=s*expd(x); if(RIG)s.e=(s.e+nrm(s)*(RE+fabs(al)*er+2*UU*fabs(x)+der*fabs(l)*1.01))*GR; return s; } // der: |al - intended exponent|
static P Plog(const P&a){ double c0=a.c[0][0]; if(!(c0>0))throw Err("log<=0"); P d=a*(1/c0); d.c[0][0]=0; if(RIG)d.e=(d.e+3*UU)*GR; double q=sup(d); if(!(q<VLIM))throw Err("log: argument varies too much"); int m=1;double t=q;while(t>1e-18*(1-q)&&m<160){m++;t*=q;} P s; for(int n=m;n>=1;n--)s=(P(1.0/n)-s)*d; if(RIG)s.e=(s.e+t*q/(1-q)*1.01+(m*4*UU)*q/(1-q)/(1-q))*GR; double er,l=lnd(c0,er); s=s+P(l,er); return s; }
// integral from s=-1 (lo=-1) or s=0 (lo=0); mean 1/2 int_0^1 f(s w) w^(1/2) dw
static P integ(const P&a,int lo){ P r; r.dm=a.dm; r.ds=min(CS,a.ds+1); double q=0,dr=0; for(int j=0;j<=a.dm;j++)for(int i=0;i<=a.ds;i++){double x=a.c[j][i]/(i+1); if(i+1<=r.ds)r.c[j][i+1]=x;else dr+=fabs(x); q+=fabs(x);} if(RIG)r.e=(a.e+dr+2*UU*q)*GR; if(lo){ double z=0; for(int j=0;j<=r.dm;j++){double v=0;for(int i=r.ds;i>=1;i--)v=-(v+r.c[j][i]);r.c[j][0]=-v;z+=fabs(v);} if(RIG)r.e=(r.e+a.e+(dr+(NS+3)*UU*q)+2*UU*z)*GR; } return r; }
static P mean(const P&a){ P r=a; double q=0; for(int j=0;j<=a.dm;j++)for(int i=0;i<=a.ds;i++){r.c[j][i]=a.c[j][i]/(2*i+3);q+=fabs(r.c[j][i]);} if(RIG)r.e=(a.e/3+2*UU*q)*GR; return r; }
static P at(const P&a,double s){ P r; r.dm=a.dm; double q=0; for(int j=0;j<=a.dm;j++){double v=0;for(int i=a.ds;i>=0;i--){v=v*s+a.c[j][i];q+=fabs(a.c[j][i]);}r.c[j][0]=v;} if(RIG)r.e=(a.e+2*(NS+2)*UU*q)*GR; return r; }   // |s|<=1
static double val(const P&a,double s,double m){double v=0;for(int j=a.dm;j>=0;j--){double w=0;for(int i=a.ds;i>=0;i--)w=w*s+a.c[j][i];v=v*m+w;}return v;}
static P linS(double a,double b){P r(a);r.c[0][1]=b;r.ds=1;return r;}   // a+b s
static P linM(double a,double b){P r(a);if(CM>0){r.c[1][0]=b;r.dm=1;}return r;}   // a+b m
static P noerr(P a){a.e=0;return a;}
// bounds of f on s in [a,b], all m: subdivision in s, mean value form
static void range(const P&f,double a,double b,double&lo,double&hi,int n=16){ lo=1e300;hi=-1e300; double q=nrm(f); for(int k=0;k<n;k++){ double x=a+(b-a)*k/n,y=a+(b-a)*(k+1)/n,m=.5*(x+y),w=.5*(y-x)*(1+1e-12),t=max(fabs(x),fabs(y)); double v=0;for(int i=f.ds;i>=0;i--)v=v*m+f.c[0][i]; double r=0,p=1; for(int i=0;i<=f.ds;i++){ if(i>0)r+=w*i*fabs(f.c[0][i])*(i>1?p/t:1); for(int j=1;j<=f.dm;j++)r+=fabs(f.c[j][i])*p; p*=t; if(t==0)break; } r=(r+f.e+1e-14*q)*GR; if(!(r<1e300&&fabs(v)<1e300))throw Err("range: not finite"); lo=min(lo,v-r);hi=max(hi,v+r); } }
