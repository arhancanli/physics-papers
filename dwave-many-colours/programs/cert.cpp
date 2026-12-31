// Certificate for condition (C) in Theorem 2, Section 5 of the paper. Units tau = 1: m = -mu/tau, y = d/tau, T = temperature/tau, j = J/t, G = c1-c2.
// Solutions of the gap equations: de := <xi theta> = delta;  K := <theta G^2> = 2 delta/j (y > 0) or K <= 2 delta/j (y = 0).
// Claim for every solution with delta in [d0,d1] and every 0 < T <= j/(4 delta):  M = <theta (c1^2+c2^2-1-c1c2)> > 0 and B = <theta c1c2> < 0.
// The box of parameters (m,y,T) is split until each part is excluded (no solution in it) or certified. Double precision; every sum is widened by SL = 1e-6,
// which is far above the rounding error (Section 5.3: sums are taken row by row, smallest T of a grid is printed).
// T > 0: midpoint rule, error from the width of analyticity (Lemma 5.3(a)). Box that touches T = 0: theta_T = theta_Tu + Delta, 0 <= Delta <= 2/(E(e^{E/Tu}+1)) (Lemma 5.3(b)).
// usage: cert J/t d0 d1 [limit of points]
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std; const double PI=3.14159265358979323846; struct Box{double ml,mu,yl,yu,Tl,Tu;}; struct Sum{double l[4],u[4];}; long pts=0,cells=0; const double SL=1e-6; double Tmin=9;
static double g(double E,double T){double x=E/(2*T);return x<1e-6?(1-x*x/3)/(2*T):tanh(x)/E;}
static double p(double x,double D,double T){return x==0?0:x*g(sqrt(x*x+D*D),T);}
static Sum grid(const Box&b,double Tl,double Tu){ double a=asinh(PI*Tl/(2*sqrt(2.)*sqrt(1+b.yu*b.yu))); int n=(int)ceil(21/a/2)+1; vector<double> c(n); for(int i=0;i<n;i++)c[i]=cos(PI*(i+.5)/n);
  Sum s; for(int i=0;i<4;i++)s.l[i]=s.u[i]=0; Tmin=min(Tmin,Tl); Sum S0=s; for(int i=0;i<n;i++){ s=Sum(); for(int j=i;j<n;j++){ double c1=c[i],c2=c[j],w=i==j?1:2,G=c1-c2,S=2*(c1+c2),xl=b.ml-S,xu=b.mu-S,Dl=2*b.yl*G,Du=2*b.yu*G; // G>=0
    double xa=xl>0?xl:(xu<0?-xu:0),xb=max(fabs(xl),fabs(xu)); double tl=g(sqrt(xb*xb+Du*Du),Tu),tu=g(sqrt(xa*xa+Dl*Dl),Tl);
    s.u[0]+=w*(xu>=0?p(xu,Dl,Tl):p(xu,Du,Tu)); s.l[0]+=w*(xl>=0?p(xl,Du,Tu):p(xl,Dl,Tl)); double q=G*G; s.l[1]+=w*q*tl;s.u[1]+=w*q*tu;
    q=c1*c1+c2*c2-1-c1*c2; s.l[2]+=w*q*(q>=0?tl:tu);s.u[2]+=w*q*(q>=0?tu:tl); q=c1*c2; s.l[3]+=w*q*(q>=0?tl:tu);s.u[3]+=w*q*(q>=0?tu:tl);} for(int r=0;r<4;r++){S0.l[r]+=s.l[r];S0.u[r]+=s.u[r];} } s=S0;
  pts+=(long)n*n/2; double e=2*2*(8/Tl)/(exp(2*n*a)-1)+SL,N=(double)n*n; for(int i=0;i<4;i++){s.l[i]=s.l[i]/N-e;s.u[i]=s.u[i]/N+e;} return s;}
static void ext(const Box&b,double k1,double k2,double h,bool dg,double*I){ double T=b.Tu,c1u=cos(k1),c1l=cos(k1+h),c2u=cos(k2),c2l=cos(k2+h); double xl=b.ml-2*(c1u+c2u),xu=b.mu-2*(c1l+c2l),gl=max(0.,c1l-c2u),gu=c1u-c2l;
  double xa=xl>0?xl:(xu<0?-xu:0),E=sqrt(xa*xa+4*b.yl*b.yl*gl*gl); if(E>40*T) {E=40*T;} else if(h>T/30&&h*2.9>.2*max(E,T/5)&&E<12*T){double f=h/2;ext(b,k1,k2,f,dg,I);ext(b,k1+f,k2+f,f,dg,I);ext(b,k1,k2+f,f,false,I);if(!dg)ext(b,k1+f,k2,f,false,I);return;}
  cells++; double a=h*h/(PI*PI)*(dg?1:2),F=2/(exp(E/T)+1),D1=E>0?F/E:1e300; if(b.yl>0){double s2=min(min(1-c1u*c1u,1-c1l*c1l),min(1-c2u*c2u,1-c2l*c2l)); if(s2>.1){double dS=c1u-c1l+c2u-c2l;D1=min(D1,sqrt(PI*dS*dS/b.yl)/(2*s2)/(h*h));}}
  I[0]+=a*F; I[1]+=a*D1*gu*gu; I[2]+=a*D1;}
static Sum bounds(const Box&b){ if(b.Tl>0) return grid(b,b.Tl,b.Tu); Sum s=grid(b,b.Tu,b.Tu); double I[3]={0,0,0}; int n=16; double h=PI/n; for(int i=0;i<n;i++)for(int j=i;j<n;j++)ext(b,i*h,j*h,h,i==j,I);
  s.l[0]-=I[0]+SL;s.u[0]+=I[0]+SL;s.u[1]+=I[1]+SL;s.l[2]-=I[2]+SL;s.u[2]+=2*I[2]+SL;s.l[3]-=I[2]+SL;s.u[3]+=I[2]+SL; return s;}
int main(int c,char**v){ double j=atof(v[1]),d0=atof(v[2]),d1=atof(v[3]),lim=c>4?atof(v[4]):1e10; long nex=0,nce=0,nsp=0; double minM=9,maxB=-9,wmin=9,mm=1.3,ym=.2027*j/d0+.01,Tm=j/(4*d0)+1e-6; // K <= <|G|>/(2y) = (8/pi^2)/(2y) gives y <= .2027 j/d0
  if(d1>.3301){puts("not certified: the face m = 1.3 does not cover this doping");return 1;} vector<Box> st; {vector<Box> f; f.push_back({mm,mm,0,ym,0,Tm}); long k=0; while(!f.empty()){Box b=f.back();f.pop_back();if(++k>5000){puts("face failed");return 1;} Sum s=bounds(b);if(s.l[0]>d1)continue; Box a=b,e=b;if(b.yu-b.yl>b.Tu-b.Tl)a.yu=e.yl=(b.yl+b.yu)/2;else a.Tu=e.Tl=(b.Tl+b.Tu)/2;f.push_back(a);f.push_back(e);} printf("face m=%.2f: de > %.3f (%ld boxes) ",mm,d1,k);}
  st.push_back({0,mm,0,ym,0,Tm}); while(!st.empty()){ Box b=st.back();st.pop_back(); double wm=b.mu-b.ml,wy=b.yu-b.yl,wT=b.Tu-b.Tl,w=max(wm,max(wy,wT)); if(pts+cells>lim){printf("not certified: limit of points, %zu open, at m %.4f y %.4f T %.5f..%.5f; excluded %ld certified %ld\n",st.size(),b.ml,b.yl,b.Tl,b.Tu,nex,nce);return 2;}
    bool ok=!(b.Tl==0&&b.Tu>.3); Sum s; if(ok){ s=bounds(b); if(s.u[0]<d0||s.l[0]>d1){nex++;continue;} double dl=max(s.l[0],d0),du=min(s.u[0],d1); if(s.l[1]>2*du/j||(b.yl>0&&s.u[1]<2*dl/j)||b.Tl>j/(4*dl)){nex++;continue;}
      if(s.l[2]>0&&s.u[3]<0){nce++;minM=min(minM,s.l[2]);maxB=max(maxB,s.u[3]);wmin=min(wmin,w);continue;} if(w<1e-4){printf("STUCK m %.5f y %.5f T %.6f %.6f de %.4f %.4f K %.4f %.4f M %.4f %.4f B %.4f %.4f\n",b.ml,b.yl,b.Tl,b.Tu,s.l[0],s.u[0],s.l[1],s.u[1],s.l[2],s.u[2],s.l[3],s.u[3]);return 1;}}
    nsp++; Box a=b,e=b; double sT=wT*(b.Tl==0&&b.Tu>.12*b.yu?6:1.5),sy=wy*1.5; if(sT>=wm&&sT>=sy)a.Tu=e.Tl=(b.Tl+b.Tu)/2; else if(sy>=wm)a.yu=e.yl=(b.yl+b.yu)/2; else a.mu=e.ml=(b.ml+b.mu)/2; st.push_back(e);st.push_back(a);}
  printf("| J/t=%g doping [%g,%g], every T: CERTIFIED; excluded %ld, certified %ld, split %ld, min width %.5f, points %.2e cells %.2e; M >= %.1e, B <= %.1e; smallest T of a grid %.1e\n",j,d0,d1,nex,nce,nsp,wmin,(double)pts,(double)cells,minM,maxB,Tmin);}
