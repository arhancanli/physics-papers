// Second certificate for B < 0 and M = A2 - B > 0 (Theorem 2 of the paper). Interval arithmetic, own quadrature. Method and proofs of all bounds: METHOD.md.
// Units tau = 1. m = -mu >= 0, y = d/tau, T = temperature/tau. u = (k1+k2)/2, v = (k1-k2)/2, C = cos u cos v, S = sin u sin v:
//   xi = m - 4C,  |D| = 4 y S,  z = E^2 = xi^2 + 16 y^2 S^2,  theta(z,T) = tanh(E/2T)/E.
// Mean over the zone = mean over (u,v) in [0,pi/2]^2 and over sg = +1,-1 (C -> sg C). Integrands: 0: xi theta (doping de); 1: 4S^2 theta (K); 2: (C^2+3S^2-1) theta (M); 3: (C^2-S^2) theta (B).
// Solutions: de in [d0,d1] and K = 2 de/j (y > 0) or K <= 2 de/j (y = 0).  Needs IEEE doubles, round to nearest, no fast-math, -ffp-contract=off.
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <algorithm>
#include <sys/resource.h>
using namespace std;
static const double EPS=2.220446049250313e-16, TINY=1e-300;
static inline double dn(double x){return x-(fabs(x)*EPS+TINY);}   // <= x - ulp(x): below the exact value of the last operation
static inline double up(double x){return x+(fabs(x)*EPS+TINY);}
struct I{double l,h;};
static inline I operator+(I a,I b){return {dn(a.l+b.l),up(a.h+b.h)};}
static inline I operator-(I a,I b){return {dn(a.l-b.h),up(a.h-b.l)};}
static inline I operator-(I a){return {-a.h,-a.l};}
static inline I operator*(I a,I b){double p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h;return {dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};}
static inline I operator*(double c,I a){return c>=0?I{dn(c*a.l),up(c*a.h)}:I{dn(c*a.h),up(c*a.l)};}
static inline I mulp(I a,I b){return {max(0.,dn(a.l*b.l)),up(a.h*b.h)};}               // both >= 0
static inline I sq(I a){double p=a.l*a.l,q=a.h*a.h;return {(a.l<=0&&a.h>=0)?0:max(0.,dn(min(p,q))),up(max(p,q))};}
static inline I divp(I a,I b){return {a.l>=0?dn(a.l/b.h):dn(a.l/b.l),a.h>=0?up(a.h/b.l):up(a.h/b.h)};} // b > 0
static const I PI_={3.141592653589793,3.1415926535897936};
static const int LM=15,N=1<<(LM+1); static vector<I> CO; // cos(pi/2 * i/N)
static vector<I> EX; static int DAMAGE=0;
static void tables(){ CO.resize(N+1); for(int i=0;i<=N/2;i++){ I x=((double)i/N/2)*PI_,x2=sq(x),c={1,1},s={1,1}; // Horner; remainders below 1e-20 (x <= pi/4)
    for(int k=11;k>=1;k--){ c=I{1,1}-mulp(c.l>=0?c:I{0,c.h},divp(x2,I{(2.*k-1)*(2.*k),(2.*k-1)*(2.*k)})); s=I{1,1}-mulp(s,divp(x2,I{(2.*k)*(2.*k+1),(2.*k)*(2.*k+1)})); }
    s=mulp(s,x); c.l-=1e-18;c.h+=1e-18;s.l=max(0.,s.l-1e-18);s.h+=1e-18; if(i==0){c={1,1};s={0,0};} CO[i]=c; CO[N-i]=s; }
  EX.resize(1960); I e={1,1}; // exp(-1/32): alternating series, 12 terms
  for(int k=12;k>=1;k--)e=I{1,1}-mulp(e,I{dn(1/(32.*k)),up(1/(32.*k))}); e.l-=1e-18;e.h+=1e-18; EX[0]={1,1}; for(int i=1;i<1960;i++)EX[i]=mulp(EX[i-1],e); }
// exp(-t), t >= 0 a double. r = t - i/32 is exact. Taylor to order 6: remainder in [-r^7/5040,0], |.| < 5.8e-15; Horner rounding < 1e-15.
static inline I ex(double t){ if(t>60)return {0,1e-26}; int i=(int)(t*32); double r=t-i/32.,p=1-r*(1-r/2*(1-r/3*(1-r/4*(1-r/5*(1-r/6))))); return mulp(EX[i],I{p-1e-14,min(1.,p+1e-14)}); }
static double logup(double x){ double U=log(x)+1e-12; for(int k=0;k<20;k++){ if(U>=0&&U<59&&ex(U).h<=dn(1/x))return U; U+=1e-9*(k+1)+(U<0?-U:0);} return 1e6; } // U with exp(-U) <= 1/x, checked
static double asinhup(double x){ return logup(up(x+up(sqrt(up(1+up(x*x)))))); }
// theta and -theta_z, theta_zz at a point (z,T) (doubles): enclosures. g1 = (tanh x - x sech^2 x)/(2E^3), g2 = (3 tanh x - 3x sech^2 x - 2x^2 sech^2 x tanh x)/(4E^5), x = E/2T
struct Th{I t,g1,g2;};
static inline Th th(double z,double T,bool der){ Th r; double e0=sqrt(z); I E={max(0.,dn(e0)),up(e0)}; I t_,xs,x2s;
  if(T==0){ if(E.l<=0){r.t=r.g1=r.g2={0,1e300};return r;} I o={1,1}; r.t=divp(o,E); if(der){I E3=mulp(sq(E),E);r.g1=divp(o,2*E3);r.g2=divp(I{3,3},4*mulp(E3,sq(E)));} return r; }
  I t={max(0.,dn(E.l/T)),up(E.h/T)}; double qh=ex(t.l).h,ql=ex(t.h).l; t_={max(0.,dn(dn(1-qh)/up(1+qh))),min(1.,up(up(1-ql)/dn(1+ql)))};
  double i2T=1/(2*T); I x=0.5*t; double lin=dn(dn(i2T)*dn(1-up(up(x.h*x.h)/3))); // tanh x/x >= 1 - x^2/3
  r.t={max(0.,max(lin,E.h>0?dn(t_.l/E.h):0)),up(i2T)}; if(E.l>0)r.t.h=min(r.t.h,up(t_.h/E.l));
  if(der){ if(t.l>60){xs={0,1e-20};x2s={0,1e-20};} else { I s={dn(4*ql/up(up(1+ql)*up(1+ql))),up(4*qh/dn(dn(1+qh)*dn(1+qh)))}; s.l=max(0.,dn(s.l)); s.h=up(s.h); xs=mulp(x,s); x2s=mulp(x,xs); }
    double T3=T*T*T,T5=T3*T*T; I a={dn(dn(dn(1/(24*T3)))),up(up(up(1/(24*T3))))}, b={dn(dn(dn(dn(dn(1/(120*T5)))))),up(up(up(up(up(1/(120*T5))))))};
    I h1=t_-xs,h2=3*h1-2*mulp(x2s,t_); double zu=up(z*1.0000000001),cu=17/(6720*T5*T*T)*1.000001; // Taylor in z at 0, theta completely monotone in z
    r.g1={max(0.,dn(a.l-up(zu*b.h))),a.h}; r.g2={max(0.,dn(b.l-up(zu*cu))),b.h};
    if(E.l>0){ I E3=mulp(sq(E),E),E5=mulp(E3,sq(E)); I p=divp(h1,2*E3),q=divp(h2,4*E5); r.g1.l=max(r.g1.l,p.l);r.g1.h=min(r.g1.h,max(p.h,0.));r.g2.l=max(r.g2.l,q.l);r.g2.h=min(r.g2.h,max(q.h,0.)); } }
  return r; }
struct Box{double ml,mh,yl,yh,Tl,Th_;}; static Box P; static bool NOUP; static double tolA,KAP; static long NC=0,NDEEP=0; struct Acc{I a[4];bool inf;}; static Acc A; static I Y2,CU[LM+1];
static const double TW[4]={0.2,1,0.4,2};
// xi theta for xi in [x.l,x.h], D^2 in [D.l,D.h], T in [Tl,Th]: increasing in xi; modulus decreasing in D^2 and T
static inline double pmod_h(double x,double D2l){ if(D2l<=0&&P.Tl==0)return 1; double z=max(0.,dn(dn(x*x)+D2l)); return min(1.,up(x*th(z,P.Tl,false).t.h)); }
static inline double pmod_l(double x,double D2h){ double z=up(up(x*x)+D2h); return max(0.,dn(x*th(z,P.Th_,false).t.l)); }
static inline I pran(I x,I D2){ I r; r.h=x.h>=0?pmod_h(x.h,D2.l):-pmod_l(-x.h,D2.h); r.l=x.l>=0?pmod_l(x.l,D2.h):-pmod_h(-x.l,D2.l); return r; }
static inline I tran(I x,I D2,bool&inf){ I z=sq(x)+D2; z.l=max(0.,z.l); I r; r.l=th(z.h,P.Th_,false).t.l; if(z.l<=0&&P.Tl==0){inf=true;r.h=1e300;} else r.h=th(z.l,P.Tl,false).t.h; return r; }
static void cell(int L,int i,int j){ NC++; int s=N>>L,q=s>>1; // u in pi/2*[i,i+1]/2^L, v the same with j <= i
  I Au={CO[(i+1)*s].l,CO[i*s].h},au={CO[N-i*s].l,CO[N-(i+1)*s].h},Bv={CO[(j+1)*s].l,CO[j*s].h},bv={CO[N-j*s].l,CO[N-(j+1)*s].h};
  I C=mulp(Au,Bv),S=mulp(au,bv),e=mulp(au,Bv),g=mulp(Au,bv),C2=mulp(C,C),S2=mulp(S,S),e2=mulp(e,e),g2=mulp(g,g); C2.l=max(0.,C2.l);
  int ic=i*s+q,jc=j*s+q; I Cc=mulp(CO[ic],CO[jc]),Sc=mulp(CO[N-ic],CO[N-jc]),C2c=mulp(Cc,Cc),S2c=mulp(Sc,Sc);
  I m={P.ml,P.mh},D2=16*mulp(Y2,S2),D2c=16*mulp(Y2,S2c); const double k3=DAMAGE==1?2:3; I one={1,1};
  I w[4]={{0,0},4*S2,C2+k3*S2-one,C2-S2},wc[4]={{0,0},4*S2c,C2c+k3*S2c-one,C2c-S2c}; w[1].l=max(0.,w[1].l);wc[1].l=max(0.,wc[1].l); I tot[4]={{0,0},{0,0},{0,0},{0,0}},cen[4]={{0,0},{0,0},{0,0},{0,0}}; bool inf=false,infc=false;
  for(int sg=1;sg>=-1;sg-=2){ I x=m-(4.*sg)*C,xc=m-(4.*sg)*Cc; bool in1=false,in2=false; I f[4],t=tran(x,D2,in1),tc=tran(xc,D2c,in2);
    if(P.Tl==0&&P.yl>0&&i>j){ // node: mean of 1/E over the cell by the image rectangle, see README
      double Jg=dn(mulp(CO[N-i*s],CO[N-i*s]).l-mulp(CO[N-(j+1)*s],CO[N-(j+1)*s]).h); if(Jg>0&&(in1||t.h*P.yl*ldexp(1.,-L)>.3)){ double a=up(4*up(C.h-C.l)),b=up(4*up(P.yl*up(S.h-S.l)));
        if(a>0&&b>0){ double U=up(2*up(up(a*asinhup(up(b/a)))+up(b*asinhup(up(a/b))))),ar=dn(dn(PI_.l*PI_.l)/4)*ldexp(1.,-2*L); U=up(U/dn(dn(16*dn(P.yl*Jg))*ar)); if(in1||U<t.h){t.h=U;in1=false;} } } }
    f[0]=pran(x,D2); for(int k=1;k<4;k++)f[k]=in1?I{k==1?mulp(w[1],t).l:-1e300,1e300}:w[k]*t; I c[4]; c[0]=pran(xc,D2c); for(int k=1;k<4;k++)c[k]=in2?I{k==1?mulp(wc[1],tc).l:-1e300,1e300}:wc[k]*tc;
    I z=sq(x)+D2; bool zok=!(z.l<=1e-12&&P.Tl==0);
    if(zok&&!in2){ Th a=th(z.h,P.Th_,true),b=th(max(0.,z.l),P.Tl,true); I th0={a.t.l,b.t.h},t1={-b.g1.h,-a.g1.l},t2={a.g2.l,b.g2.h}; // monotone in z and T
      I sx=(double)sg*x,zu=8*(sx*e)+32*mulp(Y2,mulp(S,g)),zv=8*(sx*g)+32*mulp(Y2,mulp(S,e)),xC=8*(sx*C),zuu=32*e2+xC+32*(Y2*(g2-S2)),zvv=32*g2+xC+32*(Y2*(e2-S2));
      I tuu=t2*sq(zu)+t1*zuu,tvv=t2*sq(zv)+t1*zvv,Cu=-2*mulp(C,e),Cv=-2*mulp(C,g),Su=2*mulp(S,g),Sv=2*mulp(S,e),Cuu=2*(e2-C2),Cvv=2*(g2-C2),Suu=2*(g2-S2),Svv=2*(e2-S2); // derivatives of C^2, S^2
      for(int k=0;k<4;k++){ I wu,wv,wuu,wvv,W; if(k==0){wu=(4.*sg)*e;wv=(4.*sg)*g;wuu=wvv=(4.*sg)*C;W=x;} else {double cC=k==1?0:1,cS=k==1?4:k==2?k3:-1; wu=cC*Cu+cS*Su;wv=cC*Cv+cS*Sv;wuu=cC*Cuu+cS*Suu;wvv=cC*Cvv+cS*Svv;W=w[k];}
        I du=th0*wuu+2*(t1*(wu*zu))+W*tuu,dv=th0*wvv+2*(t1*(wv*zv))+W*tvv,F=c[k]+ldexp(DAMAGE==2?0.:1.,-2*L)*(CU[0]*(du+dv)); // at different points of the cell: enclosed separately
        f[k].l=max(f[k].l,F.l);f[k].h=min(f[k].h,F.h);} }
    for(int k=0;k<4;k++){tot[k]=tot[k]+0.5*f[k];cen[k]=cen[k]+0.5*c[k];} inf|=in1;infc|=in2; }
  if(L<LM){ bool ref=L<4; double ta=tolA*(L>5?ldexp(1.,L-5):1); if(inf&&!infc&&!NOUP)ref=true; for(int k=0;k<4&&!ref;k++){ double wd=KAP*(cen[k].h-cen[k].l); if(k&&(infc||inf||NOUP)){ if(k==1&&cen[1].l-tot[1].l>ta*TW[1]+.3*cen[1].l*KAP)ref=true; } else if(max(cen[k].l-tot[k].l,tot[k].h-cen[k].h)>ta*TW[k]+wd)ref=true; }
    if(ref){ cell(L+1,2*i,2*j);cell(L+1,2*i+1,2*j);cell(L+1,2*i+1,2*j+1); if(i!=j)cell(L+1,2*i,2*j+1); return; } } else NDEEP++;
  if(inf)A.inf=true; double W=ldexp(i==j?1.:2.,-2*L); for(int k=0;k<4;k++)A.a[k]=A.a[k]+W*tot[k]; }
static Acc eval(const Box&b,double ta,double kap){ P=b;tolA=ta;KAP=kap;NOUP=b.Tl==0&&b.yl==0; Y2={max(0.,dn(b.yl*b.yl)),up(b.yh*b.yh)}; CU[0]=(1/96.)*(PI_*PI_); CU[0].l=dn(CU[0].l);CU[0].h=up(CU[0].h); A.inf=false; for(int k=0;k<4;k++)A.a[k]={0,0}; cell(0,0,0);
  if(A.inf||NOUP){A.a[1].h=1e300;A.a[2]={-1e300,1e300};A.a[3]={-1e300,1e300};} return A; }
static double J,D0,D1; static I J2; // J2 encloses 2/j
static int verdict(const Box&b,const Acc&a){ I d=a.a[0]; if(d.h<D0)return 1; if(d.l>D1)return 2; double dl=max(d.l,D0),dh=min(d.h,D1); if(a.a[1].l>up(J2.h*dh))return 3; if(b.yl>0&&a.a[1].h<dn(J2.l*dl))return 4;
  if(b.Tl>up(up(J/4)/dl))return 5; if(a.a[2].l>0&&a.a[3].h<0)return 6; return 0; }
static double peak(){rusage r;getrusage(RUSAGE_SELF,&r);
#ifdef __APPLE__
  return r.ru_maxrss/1048576.;
#else
  return r.ru_maxrss/1024.;
#endif
}
static double pos(double r,long i,int a){return r*ldexp((double)i,-a);} // equal dyadic numbers give equal doubles
struct Nd{long i[3];int a[3];};
int main(int c,char**v){ tables(); if(getenv("DAMAGE"))DAMAGE=atoi(getenv("DAMAGE")); string mode=v[1];
  if(mode=="at"){ Box b={atof(v[2]),atof(v[2]),atof(v[3]),atof(v[3]),atof(v[4]),atof(v[4])}; Acc a=eval(b,c>5?atof(v[5]):1e-6,0); for(int k=0;k<4;k++)printf("%.12f %.12f  ",a.a[k].l,a.a[k].h); printf("cells %ld deep %ld inf %d\n",NC,NDEEP,a.inf); return 0; }
  if(mode=="solve"){ double j=atof(v[2]),de=atof(v[3]),Tt=atof(v[4]),T=Tt/de,m=c>5?atof(v[5]):.8,y=c>6?atof(v[6]):.15; Acc a; auto F=[&](double m,double y,double&f,double&g){a=eval(Box{m,m,y,y,T,T},2e-6,0);f=(a.a[0].l+a.a[0].h)/2-de;g=(a.a[1].l+a.a[1].h)/2-2*de/j;}; // floating point Newton
    for(int it=0;it<12;it++){ double f,g,f1,g1,f2,g2,h=1e-3; F(m,y,f,g);F(m+h,y,f1,g1);double hy=min(h,.1*y);F(m,y+hy,f2,g2); double a1=(f1-f)/h,b1=(f2-f)/hy,a2=(g1-g)/h,b2=(g2-g)/hy,dt=a1*b2-a2*b1,dm=-(f*b2-g*b1)/dt,dy=-(a1*g-a2*f)/dt; m+=max(-.2,min(.2,dm)); y=max(.3*y,min(3*y,y+dy)); if(fabs(dm)+fabs(dy)<1e-7)break; }
    double f,g;F(m,y,f,g); printf("j %g delta %g T/t %g: m %.6f y %.6f T/tau %.5f | M/t %.6f (+-%.0e) B/t %.6f | tau M %.5f | rest %.0e %.0e\n",j,de,Tt,m,y,T,(a.a[2].l+a.a[2].h)/2/de,(a.a[2].h-a.a[2].l)/2/de,(a.a[3].l+a.a[3].h)/2/de,(a.a[2].l+a.a[2].h)/2,f,g); return 0; }
  // MODE j d0 d1 mm part parts [maxboxes]   (mode "tree": m in mm*[part,part+1]/parts, parts a power of two; mode "face": m = mm)
  J=atof(v[2]);double d0=atof(v[3]),d1=atof(v[4]),mm=atof(v[5]); int part=atoi(v[6]),parts=atoi(v[7]); long lim=c>8?atol(v[8]):200000; D0=dn(d0);D1=up(d1);J2={dn(dn(2/up(J))),up(up(2/dn(J)))}; bool face=mode=="face"; int lp=0;while((1<<lp)<parts)lp++;
  double ym=up(up(up(.2026424*up(J))/D0)),Tm=up(up(up(J)/4)/D0); // y <= (4/pi^2) j/(2 de), 2/pi^2 = 0.20264236..; T <= j/(4 de)
  printf("R %s j %s d0 %s d1 %s mm %s part %d of %d ym %.17g Tm %.17g damage %d\n",mode.c_str(),v[2],v[3],v[4],v[5],part,parts,ym,Tm,DAMAGE); vector<Nd> st; st.push_back(Nd{{part,0,0},{lp,0,0}}); long n[8]={0},ns=0; double mM=1e9,mB=-1e9; 
  while(!st.empty()){ Nd q=st.back();st.pop_back(); double lo[3],hi[3],R[3]={mm,ym,Tm}; for(int k=0;k<3;k++){lo[k]=pos(R[k],q.i[k],q.a[k]);hi[k]=pos(R[k],q.i[k]+1,q.a[k]);} if(face)lo[0]=hi[0]=mm; Box b={lo[0],hi[0],lo[1],hi[1],lo[2],hi[2]}; double wm=b.mh-b.ml,wy=b.yh-b.yl,wT=b.Th_-b.Tl,w=max(wm,max(wy,wT));
    if(n[0]+ns++>lim||peak()>270){printf("STOP limit after %ld boxes, %zu open, m %.5f y %.5f T %.5f peak %.0f\n",ns,st.size(),b.ml,b.yl,b.Tl,peak());return 2;}
    Acc a=eval(b,.3*w,.5); int r=verdict(b,a); if(face&&r!=2)r=0; if(!r&&w<.05){a=eval(b,.03*w,.1);r=verdict(b,a);if(face&&r!=2)r=0;}
    if(r){ n[r]++; printf("L %d %.17g %.17g %.17g %.17g %.17g %.17g\n",r,a.a[0].l,a.a[0].h,a.a[1].l,a.a[1].h,a.a[2].l,a.a[3].h); if(r==6){mM=min(mM,a.a[2].l);mB=max(mB,a.a[3].h);} continue; }
    if(w<2e-5){printf("STOP stuck at m %.6f y %.6f T %.6f\n",b.ml,b.yl,b.Tl);return 1;}
    int s=0; if(b.yl==0&&b.Tl==0){ s=wm>3*max(wy,wT)?0:(wy*2>wT?1:2); } else { double best=1e300; double cc[3]={wm,wy,wT}; for(int k=face?1:0;k<3;k++){ Box e=b; double mid=(lo[k]+hi[k])/2; if(cc[k]<.1*w)continue; if(k==0)e.ml=e.mh=mid;if(k==1)e.yl=e.yh=mid;if(k==2)e.Tl=e.Th_=mid; Acc x=eval(e,.5*w,.7);
        double q=x.inf?1e200:min(1e199,(x.a[1].h-x.a[1].l)+J2.h*(x.a[0].h-x.a[0].l)+4*(x.a[2].h-x.a[2].l)); if(q<best){best=q;s=k;} } if(best>1e100)s=wT>wy?2:1; }
    if(face&&s==0)s=wy>wT?1:2; printf("S %d\n",s); Nd x=q,y=q; x.a[s]++;y.a[s]++;x.i[s]=2*q.i[s];y.i[s]=2*q.i[s]+1; st.push_back(y);st.push_back(x); }
  printf("END leaves: doping low %ld high %ld, gap K> %ld K< %ld, T>J/4 %ld, certified %ld; M >= %.3e B <= %.3e; cells %.3e deepest %ld peak %.0f MB\n",n[1],n[2],n[3],n[4],n[5],n[6],mM,mB,(double)NC,NDEEP,peak()); }
