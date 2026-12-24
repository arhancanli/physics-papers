// PROGRAM B (own interval arithmetic in double precision, no library).  The four equations of stellar structure with r^2 as only
// independent variable, state (ln P, ln T, m/r^3, L/r^3); Taylor method with Lagrange remainder on an a-priori box (Moore), C^1-Lohner sets with QR.
// Shares no code with programs A and C: other variables, other remainder, other arithmetic.
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <algorithm>
#include <vector>
#include <string>
#include <cstring>
#include <stdexcept>
using std::min; using std::max;
static inline double up(double x){return x+(fabs(x)*0x1p-52+0x1p-1040);}
static inline double dn(double x){return x-(fabs(x)*0x1p-52+0x1p-1040);}
struct I{double lo,hi; I(){lo=hi=0;} I(double a){lo=hi=a;} I(double a,double b){lo=a;hi=b;} double mid()const{return .5*(lo+hi);} double rad()const{return up(max(hi-mid(),mid()-lo));} double mag()const{return max(fabs(lo),fabs(hi));}};
static inline I operator+(I a,I b){return I(dn(a.lo+b.lo),up(a.hi+b.hi));}
static inline I operator-(I a,I b){return I(dn(a.lo-b.hi),up(a.hi-b.lo));}
static inline I operator-(I a){return I(-a.hi,-a.lo);}
#ifdef CHK
#define FINI(x) if(!(fabs((x).lo)<1e300&&fabs((x).hi)<1e300)){fprintf(stderr,"INFINITE OPERAND\n");exit(9);}
#else
#define FINI(x)
#endif
// compile once with -DCHK: stops at the first infinite operand (inf*0 would lose a bound); no certified run meets one
static inline I operator*(I a,I b){FINI(a)FINI(b) double p=a.lo*b.lo,q=a.lo*b.hi,r=a.hi*b.lo,s=a.hi*b.hi;return I(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));}
static inline I inv(I a){if(!(a.lo>0||a.hi<0))throw std::runtime_error("div0");return I(dn(1/a.hi),up(1/a.lo));}
static inline I operator/(I a,I b){return a*inv(b);}
static inline I hull(I a,I b){return I(min(a.lo,b.lo),max(a.hi,b.hi));}
static inline bool subset(I a,I b){return a.lo>b.lo&&a.hi<b.hi;}
static inline I sym(double r){return I(-r,r);}
static I dec(const char*s){double x=strtod(s,0);return I(nextafter(x,-1e308),nextafter(x,1e308));}   // strtod is correctly rounded: 1 ulp each side
static const double L2H=6.93147180369123816490e-01; static const I L2L(1.90821492927058e-10,1.90821492927060e-10);
static I expp(double x){ if(x<=-690)return I(0.0,1e-299); if(!(fabs(x)<700))throw std::runtime_error("exp range"); double k=nearbyint(x*1.4426950408889634); double a=x-k*L2H; // exact: k*L2H exact (L2H has 32 trailing zeros), difference exact (Sterbenz-type, widened below)
  I r=I(dn(a),up(a))-I(k)*L2L; I s(1.0); for(int n=22;n>=1;n--) s=I(1.0)+s*r/I((double)n); double m=r.mag(); double t=1; for(int n=1;n<=23;n++)t=up(t*m/n*(1+1e-15)); s=s+sym(2*t); int kk=(int)k; return I(ldexp(s.lo,kk),ldexp(s.hi,kk)); }
static I expi(I x){return I(expp(x.lo).lo,expp(x.hi).hi);}
static double logd(double a,int side){double y=log(a),e=4e-16*(1+fabs(y)); for(int i=0;i<60;i++){double z=y+side*e; I v=expp(z); if(side<0? v.hi<=a : v.lo>=a) return z; e*=1.5;} throw std::runtime_error("log");}
static I logi(I x){ if(!(x.lo>0))throw std::runtime_error("log<=0"); return I(logd(x.lo,-1),logd(x.hi,1));}
static I sqrti(I x){return I(dn(sqrt(x.lo)),up(sqrt(x.hi)));}
template<int n> struct Du{I v,d[n]; Du(){} Du(I a){v=a;} Du(double a){v=I(a);} };
template<int n> static inline Du<n> operator+(const Du<n>&a,const Du<n>&b){Du<n> c;c.v=a.v+b.v;for(int i=0;i<n;i++)c.d[i]=a.d[i]+b.d[i];return c;}
template<int n> static inline Du<n> operator-(const Du<n>&a,const Du<n>&b){Du<n> c;c.v=a.v-b.v;for(int i=0;i<n;i++)c.d[i]=a.d[i]-b.d[i];return c;}
template<int n> static inline Du<n> operator*(const Du<n>&a,const Du<n>&b){Du<n> c;c.v=a.v*b.v;for(int i=0;i<n;i++)c.d[i]=a.d[i]*b.v+a.v*b.d[i];return c;}
template<int n> static inline Du<n> operator*(const Du<n>&a,const I&b){Du<n> c;c.v=a.v*b;for(int i=0;i<n;i++)c.d[i]=a.d[i]*b;return c;}
template<int n> static inline Du<n> inv(const Du<n>&a){Du<n> c;c.v=inv(a.v);I m=-(c.v*c.v);for(int i=0;i<n;i++)c.d[i]=a.d[i]*m;return c;}
template<int n> static inline Du<n> expi(const Du<n>&a){Du<n> c;c.v=expi(a.v);for(int i=0;i<n;i++)c.d[i]=a.d[i]*c.v;return c;}
template<int n> static inline Du<n> logi(const Du<n>&a){Du<n> c;c.v=logi(a.v);I m=inv(a.v);for(int i=0;i<n;i++)c.d[i]=a.d[i]*m;return c;}
template<int n> static inline Du<n> addc(const Du<n>&a,I b){Du<n> c=a;c.v=c.v+b;return c;}
static inline I addc(I a,I b){return a+b;}
template<int n> static inline Du<n> operator*(const I&b,const Du<n>&a){return a*b;}
#define K 20
struct Cst{ I X,Z,mu,kes,Cbf,Cff,Chi,a3,cR,rX,RgMu,Cm,Ce,Cg,Cp,CgCp,CmCe,l6,e1,e2,g[6],sig4pi,Gt,Rs,Ls,Ms, DX,cq,iRg,m0,Cb,Cf,e1n,e2n; bool prof; } C; // composition X(m)=X-DX*exp(-(m/q0)^(4/3)), Z constant, m in solar masses
static const char*DXs=0,*Q0s=0;
static bool SEC=false; static I SIG(0.0); // thermal perturbations growing like exp(SIG t), SIG in 1/s: dL/dm = eps - T ds/dt changes only the tangents
static void setup(const char*Xs,const char*Zs){ I one(1.0); C.X=dec(Xs);C.Z=dec(Zs); I X=C.X,Z=C.Z,Y=one-X-Z; C.mu=one/(I(2)*X+I(0.75)*Y+I(0.5)*Z);
  I pi(0x1.921fb54442d18p+1,0x1.921fb54442d19p+1),G=dec("6.6743e-8"),c=dec("2.99792458e10"),a=dec("7.565733e-15"),Rg=dec("8.314462618e7"),Ms=dec("1.98841e33"),Ls=dec("3.828e33"),Rs=dec("6.957e10");
  C.a3=a/I(3);C.RgMu=Rg/C.mu;C.cR=C.mu/Rg;C.kes=dec("0.2")*(one+X); I lx=logi(one+X); C.Cbf=dec("4.34e25")*Z*(one+X)/dec("2.82")*expi(I(0)-lx/I(5)); C.Cff=dec("3.68e22")*(one-Z)*(one+X); C.Chi=dec("0.02")/(dec("2.5e-31")*Z);
  C.Cm=I(4)*pi*Rs*Rs*Rs/Ms; C.Ce=Ms/Ls; C.Cg=I(3)*Ls/(I(16)*pi*a*c*G*Ms); C.Cp=G*Ms/(I(2)*Rs); C.CgCp=C.Cg*C.Cp; C.CmCe=C.Cm*C.Ce; C.l6=logi(I(1e6)); C.e1=dec("2.38e6")*X*X; C.e2=dec("8.67e27")*X*Z/I(2);
  const char*gs[6]={"0.0123","0.0109","0.0009","0.0027","-0.00778","-0.000149"}; for(int i=0;i<6;i++)C.g[i]=dec(gs[i]); C.sig4pi=I(4)*pi*a*c/I(4)*Rs*Rs/Ls; C.prof=DXs!=0; C.rX=one/X; C.DX=C.prof?dec(DXs):I(0.0); C.cq=C.prof?expi(logi(dec(Q0s))*(I(-4.0)/I(3.0))):I(0.0); C.iRg=one/Rg; C.m0=I(0.75)-I(0.25)*Z; C.Cb=dec("4.34e25")*Z/dec("2.82"); C.Cf=dec("3.68e22")*(one-Z); C.e1n=dec("2.38e6");C.e2n=dec("8.67e27")*Z/I(2); if(C.prof)C.cR=one/(Rg*(C.m0+I(1.25)*(X-C.DX))); C.Gt=I(2)*G*Ms/(I(3)*Rs*Rs); C.Rs=Rs;C.Ls=Ls;C.Ms=Ms; }
// MODE 0: independent variable x=r^2, state (lnP,lnT,m/r^3,L/r^3);  MODE 1: independent variable ln T, state (lnP,r^2,m/r^3,L/r^3)
static int MODE=0;
template<class S> struct Eng{ // Taylor coefficients, order by order
  typedef S A[K+3];
  A P,T4,Ti,rho,z1,z2,t35,t9,t4i,k1,ik1,h,ik,kap,U,u,E1,E2,b1,b2,ep,r2,F,H,q1,q2,dp,a1,a2,Pg,iPg,zz,z3,num,den,ga,r8,w,tmp,a3,a4,th,ix,dtx,jj,dm,dl,xx,mp,qq2,qq4,qe,X,X1,iw,ro,rX,ea,eb;
  static S conv(const A&a,const A&b,int k){S s=a[0]*b[k];for(int j=1;j<=k;j++)s=s+a[j]*b[k-j];return s;}
  static void ex(A&e,const A&y,I c,int k){ if(k==0){e[0]=expi(y[0]*c);return;} S s=(y[1]*e[k-1]);for(int j=2;j<=k;j++)s=s+(y[j]*e[k-j])*I((double)j); e[k]=s*(c/I((double)k)); }
  static void pw(A&z,const A&r,S&ir,I al,int k){ if(k==0){z[0]=expi(logi(r[0])*al);return;} S s=(r[1]*z[k-1])*(al-I((double)(k-1)));for(int j=2;j<=k;j++)s=s+(r[j]*z[k-j])*(al*I((double)j)-I((double)(k-j))); z[k]=(s*ir)*(I(1.0)/I((double)k)); }
  static void iv(A&q,const A&b,int k){ if(k==0){q[0]=inv(b[0]);return;} S s=b[1]*q[k-1];for(int j=2;j<=k;j++)s=s+b[j]*q[k-j]; q[k]=(s*q[0])*I(-1.0); }
  S irho,imu,irX; A lsum; A zs,ipg,fb,c1,c2,TT,sx,dT,dP,dM,dX,bmu,e1_,e2_,e3_,e4_,xb,t1_,t2_;
  static void split(const Du<4>&f,Du<4>&base,Du<4>&tan){ base=f;tan=f;tan.v=I(0.0);for(int i=0;i<4;i++)base.d[i]=I(0.0);} static void split(const Du<1>&f,Du<1>&b,Du<1>&t){b=f;t=f;} static void split(const I&f,I&b,I&t){b=f;t=I(0.0);}
  // extra tangent of H (dl/dx = sqrt(x) H/2): -SIG*Ce*( F*T*ds|_z - T*s_x*(2x dmu + 3 mu dx) ), ds=(Rg/mu)[(5/2+4z) dlnT-(1+z) dlnP], z=Pr(4P+Pg)/Pg^2
  template<class Fn> void thermal(A*y,A&TH,S&dt,I x0,int k,int reg,bool centre,bool tm,Fn&calcdt){ S d; split(TH[k],d,dT[k]);split(y[0][k],d,dP[k]);split(y[2][k],bmu[k],dM[k]); if(tm)split(y[1][k],xb[k],dX[k]);else{xb[k]=S(0.0);dX[k]=S(0.0);if(k==0)xb[0]=S(x0);if(k==1)xb[1]=S(1.0);}
    S pg,pp,t4,f; split(Pg[k],pg,d);split(P[k],pp,d);split(T4[k],t4,d);split(F[k],fb[k],d); t1_[k]=pg; iv(ipg,t1_,k); t2_[k]=t4*C.a3; e1_[k]=conv(t2_,ipg,k); e2_[k]=conv(e1_,e1_,k); zs[k]=e1_[k]*I(5.0)+e2_[k]*I(4.0); // z=5q+4q^2, q=Pr/Pg
    c1[k]=zs[k]*I(4.0);c2[k]=zs[k];if(k==0){c1[0]=addc(c1[0],I(2.5));c2[0]=addc(c2[0],I(1.0));} S tt; ex(TT,TH,I(1.0),k); // TT has tangents: strip
    split(TT[k],e3_[k],d); 
    if(reg==1)sx[k]=S(0.0); else { S db,pb,dd; split(dt,db,dd);split(dp[k],pb,dd); gb[k]=db;hb[k]=pb; sx[k]=conv(c1,gb,k)-conv(c2,hb,k); }
    u1[k]=conv(c1,dT,k)-conv(c2,dP,k); u2[k]=conv(fb,u1,k); u3[k]=conv(xb,dM,k)*I(2.0)+conv(bmu,dX,k)*I(3.0); u4[k]=u2[k]-conv(sx,u3,k); u5[k]=conv(e3_,u4,k)*(-(SIG*C.Ce*C.RgMu));
    H[k]=H[k]+u5[k]; if(centre&&k>0)y[3][k]=H[k]*(I(1.0)/I(3.0+2*k)); if(centre)calcdt(); }
  A gb,hb,u1,u2,u3,u4,u5;
  // y[i][0] given; computes y[i][1..n+1]; reg 0 radiative,1 convective; centre: x0=0 with the averaged equations (y[2][0],y[3][0] given)
  void run(A*y,I x0,int n,int reg,bool centre){
    static const I m35(-3.5),m9(-9.0),m4(-4.0),m1(-1.0),p4(4.0); I third=I(1.0)/I(3.0);
    const bool tm=(MODE==1); if(tm){ for(int k=0;k<=n;k++)th[k]=S(0.0); th[0]=S(x0); if(n>=1)th[1]=S(1.0);} A&TH=tm?th:y[1];
    for(int k=0;k<=n;k++){
      ex(P,y[0],I(1.0),k); ex(T4,TH,p4,k); ex(Ti,TH,m1,k);
      for(int c=0;c<1;c++){ Pg[k]=P[k]-T4[k]*C.a3; }
      if(!C.prof) rho[k]=conv(Pg,Ti,k)*C.cR; else {
        if(!tm){ xx[k]=S(0.0); if(k==0)xx[0]=S(x0); if(k==1)xx[1]=S(1.0); } A&XX=tm?y[1]:xx; if(k==0)imu=inv(y[2][0]); pw(mp,y[2],imu,I(2.0)/I(3.0),k); qq2[k]=conv(XX,mp,k); qq4[k]=conv(qq2,qq2,k); ex(qe,qq4,-C.cq,k);
        X[k]=qe[k]*(-C.DX); if(k==0)X[0]=addc(X[0],C.X); X1[k]=X[k]*I(1.25); if(k==0)X1[0]=addc(X1[0],C.m0); iv(iw,X1,k); ro[k]=conv(Pg,Ti,k)*C.iRg; rho[k]=conv(ro,iw,k); }
      if(k==0) irho=inv(rho[0]);
      // burning
      if(k==0){U[0]=expi(addc(TH[0]*I(-1.0),C.l6)*third);u[0]=expi(addc(TH[0],-C.l6)*third);} else {ex(U,TH,-third,k);ex(u,TH,third,k);}
      ex(E1,U,dec("-33.80"),k); ex(E2,U,dec("-152.28"),k); S U2=conv(U,U,k);
      b1[k]=(U2+U[k]*C.g[0]+u[k]*C.g[2])*C.e1; b2[k]=(U2+U[k]*C.g[3]+u[k]*C.g[5])*C.e2; if(k==0){b1[0]=addc(b1[0],C.g[1]*C.e1);b2[0]=addc(b2[0],C.g[4]*C.e2);}
      if(!C.prof) ep[k]=conv(b1,E1,k)+conv(b2,E2,k); else { // the constants e1,e2 contain X^2 and X of the homogeneous star: divided out
        ea[k]=conv(b1,E1,k); eb[k]=conv(X,ea,k)*(C.rX*C.rX)+conv(b2,E2,k)*C.rX; ep[k]=conv(X,eb,k); } r2[k]=conv(rho,rho,k); F[k]=rho[k]*C.Cm; H[k]=conv(r2,ep,k)*C.CmCe;
      if(centre&&k>0){ y[2][k]=F[k]*(I(1.0)/I(3.0+2*k)); y[3][k]=H[k]*(I(1.0)/I(3.0+2*k)); }
      iv(q1,P,k); a1[k]=conv(y[2],rho,k); dp[k]=conv(a1,q1,k)*(-C.Cp);
      S dt; double kk=k+1; auto calcdt=[&](){
      if(reg==0){
        if(C.prof){rX[k]=rho[k]+conv(rho,X,k);if(k==0)irX=inv(rX[0]);pw(z1,rX,irX,dec("-0.2"),k);}else pw(z1,rho,irho,dec("-0.2"),k); pw(z2,rho,irho,I(-0.5),k); ex(t35,TH,m35,k); ex(t9,TH,m9,k); ex(t4i,TH,m4,k);
        if(C.prof){r8[k]=conv(rX,z1,k)*C.Cb+rX[k]*C.Cf;}else r8[k]=conv(rho,z1,k)*C.Cbf+rho[k]*C.Cff; k1[k]=conv(t35,r8,k); if(C.prof)k1[k]=k1[k]+X[k]*dec("0.2"); if(k==0)k1[0]=addc(k1[0],C.prof?dec("0.2"):C.kes); iv(ik1,k1,k); ik[k]=ik1[k]+conv(z2,t9,k)*C.Chi; iv(kap,ik,k);
        a2[k]=conv(y[3],rho,k); a3[k]=conv(kap,t4i,k); dt=conv(a2,a3,k)*(-C.CgCp);
      } else {
        iv(iPg,Pg,k); a2[k]=conv(iPg,iPg,k); a3[k]=(P[k]*I(4.0)+Pg[k]); a4[k]=conv(T4,a3,k)*C.a3; zz[k]=conv(a4,a2,k); num[k]=zz[k]; den[k]=zz[k]*I(4.0); if(k==0){num[0]=addc(num[0],I(1.0));den[0]=addc(den[0],I(2.5));} iv(z3,den,k); ga[k]=conv(num,z3,k); dt=conv(ga,dp,k);
      }
      }; calcdt();
      if(SEC) thermal(y,TH,dt,x0,k,reg,centre,tm,calcdt);
      if(tm){ iv(ix,y[1],k); dtx[k]=dt; iv(jj,dtx,k); tmp[k]=(F[k]-y[2][k]*I(3.0))*I(0.5); w[k]=(H[k]-y[3][k]*I(3.0))*I(0.5); dm[k]=conv(tmp,ix,k);dl[k]=conv(w,ix,k); I kj=I(1.0)/I(kk); y[0][k+1]=conv(dp,jj,k)*kj;y[1][k+1]=jj[k]*kj;y[2][k+1]=conv(dm,jj,k)*kj;y[3][k+1]=conv(dl,jj,k)*kj; continue; }
      I ki=I(1.0)/I(kk); y[0][k+1]=dp[k]*ki; y[1][k+1]=dt*ki;
      if(!centre){ I d=ki/(I(2.0)*x0); y[2][k+1]=(F[k]-y[2][k]*I(3.0+2*k))*d; y[3][k+1]=(H[k]-y[3][k]*I(3.0+2*k))*d; }
    }
  }
};
template<class S> static S powp(const S&a,I e){return expi(logi(a)*e);}
template<class S> static S gfun(const S*y,I*gr=0,const S*xp=0){ // gradrad/gradad-1 ; y=(lnP,lnT,m/r^3,L/r^3), x=r^2 needed only with a composition profile
  S P=expi(y[0]),T4=expi(y[1]*I(4.0)),Pg=P-T4*C.a3; S X(C.X),rho; if(C.prof){ if(!xp)throw std::runtime_error("gfun x"); S q=(*xp)*powp(y[2],I(2.0)/I(3.0)); X=addc(expi((q*q)*(-C.cq))*(-C.DX),C.X); rho=(Pg*expi(y[1]*I(-1.0)))*inv(addc(X*I(1.25),C.m0))*C.iRg; } else rho=(Pg*expi(y[1]*I(-1.0)))*C.cR; S lr=logi(rho);
  if(C.prof){ S X1=addc(X,I(1.0)),rx=rho*X1,k1=addc(expi(y[1]*I(-3.5))*(rx*C.Cf+expi(logi(rx)*dec("0.8"))*C.Cb)+X*dec("0.2"),dec("0.2")); S ik=inv(k1)+(expi(lr*I(-0.5))*expi(y[1]*I(-9.0)))*C.Chi; S G=((y[3]*P)*inv((ik*T4)*y[2]))*C.Cg; S i=inv(Pg); S z=((T4*C.a3)*(P*I(4.0)+Pg))*(i*i); S ga=addc(z,I(1.0))*inv(addc(z*I(4.0),I(2.5))); if(gr)*gr=*(I*)&G; return addc(G*inv(ga),I(-1.0)); }
  S k1=addc(expi(y[1]*I(-3.5))*(rho*C.Cff+expi(lr*dec("0.8"))*C.Cbf),C.kes); S ik=inv(k1)+(expi(lr*I(-0.5))*expi(y[1]*I(-9.0)))*C.Chi;
  S G=((y[3]*P)*inv((ik*T4)*y[2]))*C.Cg; S i=inv(Pg); S z=((T4*C.a3)*(P*I(4.0)+Pg))*(i*i); S ga=addc(z,I(1.0))*inv(addc(z*I(4.0),I(2.5))); if(gr)*gr=*(I*)&G; return addc(G*inv(ga),I(-1.0)); }
typedef Du<4> D4; typedef Du<1> D1;
static I gphys(const I*y,I x,I*gr=0){ if(MODE==0)return gfun(y,gr,&x); I z[4]={y[0],x,y[2],y[3]}; return gfun(z,gr,&y[1]); }
static Eng<I> EI; static Eng<D4> ED; static Eng<D1> E1_;
struct M4{I a[4][4];}; 
struct Set{ double m[4],Q[4][4],dg[4]; I r[4]; int np,nz; double Vh[4][4]; I RV[4][4]; I G[4][5]; I z[5]; 
  I W(int i,int c)const{ I s(0.0); for(int j=0;j<np;j++)s=s+I(Vh[i][j])*G[j][c]; for(int l=0;l<4;l++){I t(0.0);for(int j=0;j<np;j++)t=t+RV[l][j]*G[j][c]; s=s+I(Q[i][l])*t;} return s;}
  I thin(int i)const{I s(m[i]);for(int l=0;l<4;l++)s=s+I(Q[i][l])*r[l];return s;}
  I box(int i)const{I s=thin(i);for(int c=0;c<nz;c++)s=s+W(i,c)*z[c];return s;}
  I V(int i,int j)const{I s(Vh[i][j]);for(int l=0;l<4;l++)s=s+I(Q[i][l])*RV[l][j];return s;} };
// B=diag(dg)*Q, Q orthogonal, columns chosen greedily by the size of the part not yet covered
static void orth(const double Z0[4][4],const double w[4],const double dg[4],double B[4][4]){ double Z[4][4],Q[4][4]; bool used[4]={0,0,0,0}; for(int i=0;i<4;i++)for(int j=0;j<4;j++)Z[i][j]=Z0[i][j]/dg[i]*w[j];
  for(int c=0;c<4;c++){ int bj=-1;double bn=-1; for(int j=0;j<4;j++)if(!used[j]){double n=0;for(int i=0;i<4;i++)n+=Z[i][j]*Z[i][j];if(n>bn){bn=n;bj=j;}} used[bj]=true; double v[4]; for(int i=0;i<4;i++)v[i]=Z[i][bj]; double n0=sqrt(bn);
    if(n0>0)for(int i=0;i<4;i++)v[i]/=n0; for(int pass=0;pass<2;pass++)for(int b=0;b<c;b++){double s=0;for(int i=0;i<4;i++)s+=v[i]*Q[i][b];for(int i=0;i<4;i++)v[i]-=s*Q[i][b];} double n=0;for(int i=0;i<4;i++)n+=v[i]*v[i];n=sqrt(n);
    if(!(n0>0)||!(n>.5)){ for(int e=0;e<4;e++){double u[4]={0,0,0,0};u[e]=1;for(int pass=0;pass<2;pass++)for(int b=0;b<c;b++){double s=0;for(int i=0;i<4;i++)s+=u[i]*Q[i][b];for(int i=0;i<4;i++)u[i]-=s*Q[i][b];} n=0;for(int i=0;i<4;i++)n+=u[i]*u[i];n=sqrt(n); if(n>.4){for(int i=0;i<4;i++)v[i]=u[i];break;}} }
    for(int i=0;i<4;i++)Q[i][c]=v[i]/n; for(int j=0;j<4;j++)if(!used[j]){double s=0;for(int i=0;i<4;i++)s+=Z[i][j]*Q[i][c];for(int i=0;i<4;i++)Z[i][j]-=s*Q[i][c];} }
  for(int i=0;i<4;i++)for(int j=0;j<4;j++)B[i][j]=Q[i][j]*dg[i]; }
static void qinv(const double B[4][4],const double dg[4],I R[4][4]){ double Q[4][4];for(int i=0;i<4;i++)for(int j=0;j<4;j++)Q[i][j]=B[i][j]/dg[i]; /* dg powers of two: exact */ // enclosure of Q^{-1}=(I-E)^{-1}Q^T, E=I-Q^T Q
  double e=0; for(int i=0;i<4;i++){double s=0;for(int j=0;j<4;j++){I t(i==j?1.0:0.0);for(int k=0;k<4;k++)t=t-I(Q[k][i])*I(Q[k][j]);s=up(s+t.mag());}e=max(e,s);} if(!(e<.1))throw std::runtime_error("qinv"); double c=up(up(e/(1-e))*2.1); // rows of |Q^T| have max norm<=2
  for(int i=0;i<4;i++)for(int j=0;j<4;j++)R[i][j]=(I(Q[j][i])+sym(c))*I(1/dg[j]); }
// new thin centre y (interval), step matrix A; updates set
static void update(Set&s,const I y[4],const M4&A){ I Z[4][4]; double Zm[4][4],w[4]; for(int i=0;i<4;i++)for(int j=0;j<4;j++){I t(0.0);for(int k=0;k<4;k++)t=t+A.a[i][k]*I(s.Q[k][j]);Z[i][j]=t;Zm[i][j]=t.mid();}
  for(int j=0;j<4;j++){w[j]=s.r[j].mag()+1e-300;for(int c=0;c<s.np;c++)w[j]+=s.RV[j][c].mag()*1e-13;} double Qn[4][4];I Qi[4][4];double dg[4]={1,1,1,1};for(int i=2;i<4;i++)dg[i]=ldexp(1.0,ilogb(max(fabs(y[i].mid()),1e-3))); orth(Zm,w,dg,Qn);qinv(Qn,dg,Qi);
  I AV[4][4]; double Vn[4][4]; for(int i=0;i<4;i++)for(int j=0;j<s.np;j++){I t(0.0);for(int k=0;k<4;k++)t=t+A.a[i][k]*I(s.Vh[k][j]);AV[i][j]=t;Vn[i][j]=t.mid();}
  I QZ[4][4]; for(int i=0;i<4;i++)for(int j=0;j<4;j++){I t(0.0);for(int k=0;k<4;k++)t=t+Qi[i][k]*Z[k][j];QZ[i][j]=t;}
  Set n=s; for(int i=0;i<4;i++){n.m[i]=y[i].mid();} for(int i=0;i<4;i++){I t(0.0);for(int k=0;k<4;k++)t=t+Qi[i][k]*(y[k]-I(n.m[k]))+QZ[i][k]*s.r[k];n.r[i]=t; for(int j=0;j<s.np;j++){I v(0.0);for(int k=0;k<4;k++)v=v+Qi[i][k]*(AV[k][j]-I(Vn[k][j]))+QZ[i][k]*s.RV[k][j];n.RV[i][j]=v;}}
  memcpy(n.dg,dg,sizeof dg);memcpy(n.Q,Qn,sizeof Qn);memcpy(n.Vh,Vn,sizeof Vn); s=n; }
struct Step{ I x0; double h; I pt[4][K+3]; D4 bx[4][K+3]; D4 rem[4]; I xs; };
static I horner(const I*c,I rem,I s){I v=rem;for(int k=K;k>=0;k--)v=v*s+c[k];return v;}
static bool apriori(const D4*y0,I x0,double h,int reg,bool centre,D4*Y){ // Y encloses the solution (and tangents) on [x0,x0+h]
  I s=h>0?I(0,h):I(h,0); I xs=x0+s; D4 y[4][K+3]; double inf=0; 
  for(int i=0;i<4;i++)Y[i]=y0[i];
  for(int it=0;it<40;it++){
    for(int i=0;i<4;i++){y[i][0]=Y[i];}
    ED.run(y,xs,0,reg,centre); D4 N[4]; bool ok=true;
    for(int i=0;i<4;i++){ if(centre&&i>1){ D4 f=(i==2?ED.F[0]:ED.H[0])*(I(1.0)/I(3.0)); N[i].v=f.v; for(int j=0;j<4;j++)N[i].d[j]=f.d[j]; }
      else { N[i].v=y0[i].v+s*y[i][1].v; for(int j=0;j<4;j++)N[i].d[j]=y0[i].d[j]+s*y[i][1].d[j]; } 
      auto in=[&](I a,I b){return a.lo>=b.lo&&a.hi<=b.hi;}; if(!in(N[i].v,Y[i].v))ok=false; for(int j=0;j<4;j++)if(!in(N[i].d[j],Y[i].d[j]))ok=false; if(!(N[i].v.hi-N[i].v.lo<3+.2*N[i].v.mag()))return false; }
    if(ok&&it>0)return true;
    auto inf_=[&](I a){double w=(a.hi-a.lo)*.08+1e-300+a.mag()*1e-15;return I(a.lo-w,a.hi+w);}; for(int i=0;i<4;i++){Y[i].v=inf_(N[i].v);for(int j=0;j<4;j++)Y[i].d[j]=inf_(N[i].d[j]);} }
  return false; }
static double TOL=1e-17; static long NST=0;
// one Taylor step from exact x0 for the set s; result in st; h may be shortened
static void taylor(const Set&s,I x0,double&h,int reg,Step&st){
  D4 y0[4]; for(int i=0;i<4;i++){y0[i].v=s.box(i);y0[i].d[i]=I(1.0);}
  for(int tr=0;tr<200;tr++){ D4 Y[4]; bool ok=false; try{ok=fabs(h)>1e-11&&apriori(y0,x0,h*1.001,reg,false,Y);}catch(std::exception&e){ok=false;}
    if(ok){ try{ D4 y[4][K+3]; for(int i=0;i<4;i++)y[i][0]=Y[i]; I xs=x0+(h>0?I(0,h*1.001):I(h*1.001,0)); ED.run(y,xs,K,reg,false); double hk=pow(fabs(h),K+1),er=0; for(int i=0;i<4;i++){st.rem[i]=y[i][K+1]; double sc=(i==0||(i==1&&MODE==0))?1:s.m[i]; er=max(er,st.rem[i].v.mag()*hk/fabs(sc)); for(int j=0;j<4;j++)er=max(er,st.rem[i].d[j].mag()*hk*(j<2?1:fabs(s.m[j]))/fabs(sc)*1e-3); }
        if(er<TOL){ st.x0=x0;st.h=h; NST++; for(int i=0;i<4;i++){st.pt[i][0]=I(s.m[i]);st.bx[i][0]=y0[i];} EI.run(st.pt,x0,K-1,reg,false); ED.run(st.bx,x0,K-1,reg,false); return; }
        double f=pow(TOL/er,1.0/(K+1))*.9; h*=min(.9,max(f,.3)); continue; }catch(std::exception&e){} }
    h*=.7; }
  throw std::runtime_error("no step"); }
static void evalstep(const Step&st,double h,I y[4],M4&A){ I s(h); for(int i=0;i<4;i++){ y[i]=horner(st.pt[i],st.rem[i].v,s); for(int j=0;j<4;j++){I v=st.rem[i].d[j];for(int k=K;k>=0;k--)v=v*s+st.bx[i][k].d[j];A.a[i][j]=v;} } }
static void evalbox(const Step&st,I s,I y[4]){ for(int i=0;i<4;i++){I v=st.rem[i].v;for(int k=K;k>=0;k--)v=v*s+st.bx[i][k].v;y[i]=v;} }
// d g/dx along the flow, hull of regimes if reg==2
static I gdot(const I y[4],I x,int reg){ I out; for(int R=0;R<2;R++){ if(reg!=2&&R!=reg)continue; I yy[4][K+3];for(int i=0;i<4;i++)yy[i][0]=y[i];EI.run(yy,x,0,R,false); D1 w[4];for(int i=0;i<4;i++){w[i].v=y[i];w[i].d[0]=yy[i][1];} D1 xw(x); xw.d[0]=I(1.0); if(MODE==1){D1 t=w[1];w[1]=xw;xw=t;} I g=gfun(w,(I*)0,&xw).d[0]; out=(reg==2&&R==1)?hull(out,g):g; } return out; }
static bool sgn(const Step&st,double a,double b,int reg,int dep){ double w=reg?1:-1; I s(min(a*st.h,b*st.h),max(a*st.h,b*st.h)); try{ I y[4];evalbox(st,s,y);I g=gphys(y,st.x0+s); if((w>0&&g.lo>0)||(w<0&&g.hi<0))return true; I gp=gdot(y,st.x0+s,reg); if(gp.lo>0||gp.hi<0){ bool ok=true; for(double e:{a,b}){evalbox(st,I(e*st.h),y);g=gphys(y,st.x0+I(e*st.h));ok=ok&&((w>0&&g.lo>0)||(w<0&&g.hi<0));} return ok;} }catch(std::exception&e){} if(dep==0)return false; double c=.5*(a+b); return sgn(st,a,c,reg,dep-1)&&sgn(st,c,b,reg,dep-1); }
static bool sgnall(const Step&st,double e,int reg){for(int i=0;i<4;i++)if(!sgn(st,e*i/4,e*(i+1)/4,reg,4))return false;return true;}
// crossing segment: both right-hand sides allowed. y0 box -> y at end, matrix
static void cross(const I y0[4],double xa,double xb,I y1[4],M4&A,I&gp){ I hI=I(xb)-I(xa),s=hull(I(0.0),hI),x0=I(xa),xs=x0+s; D4 Y[4],b[4]; for(int i=0;i<4;i++){Y[i].v=y0[i];Y[i].d[i]=I(1.0);b[i]=Y[i];}
  for(int it=0;it<40;it++){ D4 f[4]; for(int R=0;R<2;R++){D4 y[4][K+3];for(int i=0;i<4;i++)y[i][0]=Y[i];ED.run(y,xs,0,R,false);for(int i=0;i<4;i++){if(R==0)f[i]=y[i][1];else{f[i].v=hull(f[i].v,y[i][1].v);for(int j=0;j<4;j++)f[i].d[j]=hull(f[i].d[j],y[i][1].d[j]);}}}
    bool ok=true; D4 N[4]; for(int i=0;i<4;i++){N[i].v=b[i].v+s*f[i].v;if(!(N[i].v.lo>=Y[i].v.lo&&N[i].v.hi<=Y[i].v.hi))ok=false;for(int j=0;j<4;j++){N[i].d[j]=b[i].d[j]+s*f[i].d[j];if(!(N[i].d[j].lo>=Y[i].d[j].lo&&N[i].d[j].hi<=Y[i].d[j].hi))ok=false;}}
    if(ok&&it>0){ I yy[4]; for(int i=0;i<4;i++){yy[i]=Y[i].v;y1[i]=y0[i]+hI*f[i].v;for(int j=0;j<4;j++)A.a[i][j]=b[i].d[j]+hI*f[i].d[j];} gp=gdot(yy,xs,2); if(!(gp.lo>0||gp.hi<0))throw std::runtime_error("not transversal"); return; }
    auto inf_=[&](I a){double w=(a.hi-a.lo)*.1+1e-300+a.mag()*1e-15;return I(a.lo-w,a.hi+w);}; for(int i=0;i<4;i++){Y[i].v=inf_(N[i].v);for(int j=0;j<4;j++)Y[i].d[j]=inf_(N[i].d[j]);} }
  throw std::runtime_error("cross"); }
struct Ev{int from;I x,T,m,l,gp;}; 
struct Path{ std::vector<Ev> ev; int steps=0; };
static int VERB=0;
static void advance(Set&s,double x,double xe,int&reg,double h0,Path&pa,bool top);
static double SUNEED=0; // length of a step that surely passes the edge
static void event(Set&s,double x,Step&st,int&reg,double&xnew,Path&pa){ double w=reg?1:-1; I y[4]; auto gm=[&](double e){evalbox(st,I(e*st.h),y);for(int i=0;i<4;i++)y[i]=I(y[i].mid());return gphys(y,st.x0+I(e*st.h)).mid()*w;};
  evalbox(st,I(0.0),y); I g=gphys(y,st.x0); if(!((w>0&&g.lo>0)||(w<0&&g.hi<0)))throw std::runtime_error("event at start"); {double g1=gm(1.0),gs=gm(0.0); SUNEED=gs>g1?1.3*g.mag()/(gs-g1)*fabs(st.h):0; if(!(g1<0))throw std::runtime_error("sign undecided");} double lo=0,hi=1; for(int i=0;i<60;i++){double c=.5*(lo+hi);if(gm(c)>0)lo=c;else hi=c;}
  auto pos=[&](double e,double q){evalbox(st,I(e*st.h),y);I g=gphys(y,st.x0+I(e*st.h));return q>0?g.lo>0:g.hi<0;}; double d=1e-14; while(true){ if(lo-d<=0)throw std::runtime_error("event near start"); if(pos(lo-d,w))break; d*=1.6; }
  double a=lo-1.5*d; if(a<=0)throw std::runtime_error("event near start"); double xa=x+a*st.h; double ha=xa-x; // xa-x exact (Sterbenz-like small differences are rounded: use interval below)
  I hx=I(xa)-I(x); (void)ha; if(!sgnall(st,up(hx.mag())/fabs(st.h),reg))throw std::runtime_error("sign before event");
  I ya[4];M4 A; for(int i=0;i<4;i++){ya[i]=horner(st.pt[i],st.rem[i].v,hx);for(int j=0;j<4;j++){I v=st.rem[i].d[j];for(int k=K;k>=0;k--)v=v*hx+st.bx[i][k].d[j];A.a[i][j]=v;}} update(s,ya,A);
  I Ya[4]; for(int i=0;i<4;i++)Ya[i]=s.box(i); double db=2.5*d+fabs(st.h)*0;
  for(int tr=0;tr<30;tr++){ double xb=x+(lo+db)*st.h; I Yb[4];M4 Ac;I gp; cross(Ya,xa,xb,Yb,Ac,gp);
    // thin centre through the crossing region on its own
    Set n=s; bool thick=false; for(int c=0;c<s.nz;c++)if(s.z[c].mag()>0)thick=true;
    I yb[4]; if(thick){ Set t=s; t.nz=0;t.np=0; int rg=reg; Path q; advance(t,xa,xb,rg,fabs(st.h),q,false); if(rg!=1-reg)throw std::runtime_error("thin event"); 
      // V through Ac, thin part from t
      I V[4][4]; for(int i=0;i<4;i++)for(int j=0;j<s.np;j++){I v(0.0);for(int k=0;k<4;k++)v=v+Ac.a[i][k]*s.V(k,j);V[i][j]=v;} I Qi[4][4];qinv(t.Q,t.dg,Qi); memcpy(n.dg,t.dg,sizeof t.dg);memcpy(n.m,t.m,sizeof t.m);memcpy(n.Q,t.Q,sizeof t.Q);for(int i=0;i<4;i++)n.r[i]=t.r[i]; for(int i=0;i<4;i++)for(int j=0;j<s.np;j++)n.Vh[i][j]=V[i][j].mid(); for(int i=0;i<4;i++)for(int j=0;j<s.np;j++){I v(0.0);for(int k=0;k<4;k++)v=v+Qi[i][k]*(V[k][j]-I(n.Vh[k][j]));n.RV[i][j]=v;}
    } else { I yt[4];I tb[4];for(int i=0;i<4;i++){tb[i]=s.thin(i);} M4 A2;I g2; cross(tb,xa,xb,yt,A2,g2); update(n,yt,Ac); /* keep the thin set: yt already contains the image of the whole thin set */ I Qi[4][4];qinv(n.Q,n.dg,Qi); for(int i=0;i<4;i++){I v(0.0);for(int k=0;k<4;k++)v=v+Qi[i][k]*(yt[k]-I(n.m[k]));n.r[i]=v;} }
    I yy[4];for(int i=0;i<4;i++)yy[i]=n.box(i); I gb=gphys(yy,I(xb)); if((w>0&&gb.hi<0)||(w<0&&gb.lo>0)){ Ev e; e.from=reg;if(MODE==0){e.x=I(min(xa,xb),max(xa,xb));e.T=expi(hull(Ya[1],yy[1]));}else{e.T=expi(I(min(xa,xb),max(xa,xb)));e.x=hull(Ya[1],yy[1]);}I r3=e.x*sqrti(e.x);e.m=hull(Ya[2],yy[2])*r3;e.l=hull(Ya[3],yy[3])*r3;e.gp=gp; pa.ev.push_back(e); s=n; reg=1-reg; xnew=xb; return; }
    db*=1.7; }
  throw std::runtime_error("sign after event"); }
static double HF=1; // step factor, changed when an event falls on the end of a step
static void advance(Set&s,double x,double xe,int&reg,double h0,Path&pa,bool top){ double dir=xe>x?1:-1; double h=h0*HF; int n=0; double hc=0;
  while(x!=xe){ Step st; bool last=false; double hh=h*dir; if(fabs(xe-x)<=fabs(hh)){hh=xe-x;last=true;} double h1=hh; taylor(s,I(x),h1,reg,st); if(h1!=hh)last=false; double xn=last?xe:x+h1; I hx=I(xn)-I(x); bool good=sgnall(st,1.0001,reg);
    if(good){ I y[4];M4 A; for(int i=0;i<4;i++){y[i]=horner(st.pt[i],st.rem[i].v,hx);for(int j=0;j<4;j++){I v=st.rem[i].d[j];for(int k=K;k>=0;k--)v=v*hx+st.bx[i][k].d[j];A.a[i][j]=v;}} update(s,y,A); x=xn; h=fabs(h1)*(1+.3*HF); }
    else { double xnew; bool done=false; // shorten the step if the sign is undecided although no event is there
      try{ event(s,x,st,reg,xnew,pa); done=true; }catch(std::exception&e){ if(fabs(h1)<1e-11||n>100000)throw; if(++hc>12)throw; h=(hc<=6&&((int)hc)%2==1&&!strcmp(e.what(),"sign undecided")&&SUNEED>fabs(h1)&&SUNEED<30*fabs(h1))?SUNEED:fabs(h1)*.5; /* the end lies too close to an edge: first try to step over it */ } if(done){x=xnew;h=fabs(h1);hc=0;} }
    n++; if(VERB>1&&top&&n%50==0){double wb=0;for(int i=0;i<4;i++)wb=max(wb,s.box(i).rad());printf("   n=%d r=%.6f T=%.5g h=%.2e box %.1e thin %.1e V %.1e reg %d\n",n,sqrt(MODE?s.m[1]:x),exp(MODE?x:s.m[1]),h,wb,s.thin(1).rad(),s.V(1,0).rad(),reg);} }
  pa.steps+=n; }
static void finishset(Set&s,int np,const I V[4][4]){ for(int i=0;i<4;i++)for(int j=0;j<4;j++)s.Q[i][j]=(i==j); for(int i=0;i<4;i++)s.dg[i]=1; s.np=np; for(int i=0;i<4;i++)for(int j=0;j<np;j++){s.Vh[i][j]=V[i][j].mid();s.RV[i][j]=V[i][j]-I(s.Vh[i][j]);} }
static void thinfrom(Set&s,const I y[4]){for(int i=0;i<4;i++){s.m[i]=y[i].mid();s.r[i]=y[i]-I(s.m[i]);}}
// centre: parameters (ln Pc, ln Tc)
static int CREG=0; // regime at the centre, decided by the sign of gradrad-gradad there
static double evalmag(const Step&st,double h,int i){I y[4];evalbox(st,I(0,h),y);return y[i].mag();}
// tiny convective core (0<g<KICK at the centre): the first step is made with the radiative law; the true star differs from it only for x<xh, where g may
// be positive: |f_ad-f_rad|<=|f_rad| g in the row of ln T.  The difference r solves r<=(0,xh*F*gmax,0,0)+B r, B = norm of the integral operator times |Df|.
static double KICK=5e-3;
static double centre(Set&s,double pc,double tc,I grad0[1]){ bool kick=false,shrunk=false; double est=0,gc0=0; double h=2e-3; I bp=I(pc),bt=I(tc); for(int c=0;c<s.nz;c++){bp=bp+s.G[0][c]*s.z[c];bt=bt+s.G[1][c]*s.z[c];}
  auto init=[&](I p,I t,D4*y){ y[0]=D4(p);y[0].d[0]=I(1.0);y[1]=D4(t);y[1].d[1]=I(1.0); D4 T4=expi(y[1]*I(4.0)),Pg=expi(y[0])-T4*C.a3,rho=(Pg*expi(y[1]*I(-1.0)))*C.cR; D4 yy[4][K+3];yy[0][0]=y[0];yy[1][0]=y[1];yy[2][0]=D4(1.0);yy[3][0]=D4(1.0);ED.run(yy,I(0.0),0,0,true);y[2]=ED.F[0]*(I(1.0)/I(3.0));y[3]=ED.H[0]*(I(1.0)/I(3.0)); };
  D4 yb[4],yt[4]; init(bp,bt,yb); init(I(pc),I(tc),yt); D4 Y[4],R[4][K+3];
  { I y[4];for(int i=0;i<4;i++)y[i]=yb[i].v; I gr; I xz(0.0); I g=gfun(y,&gr,&xz); grad0[0]=gr; gc0=g.lo; if(g.hi<0)CREG=0; else if(g.lo>KICK||(g.lo>2e-5&&g.lo>60*(g.hi-g.lo)))CREG=1; else {CREG=0;kick=true;h=1e-4;} }
  for(;;){ for(int tr=0;;tr++){ if(tr>60)throw std::runtime_error("centre"); bool ok=false;try{ok=apriori(yb,I(0.0),h,CREG,true,Y);}catch(std::exception&e){} if(ok){for(int i=0;i<4;i++)R[i][0]=Y[i]; try{ED.run(R,I(0,h),K+1,CREG,true);}catch(std::exception&e){ok=false;}} if(ok&&R[0][K+1].v.mag()*pow(h,K+1)<TOL&&R[3][K+1].v.mag()*pow(h,K+1)/Y[3].v.mag()<TOL)break; h*=.8; }
  Step st; st.x0=I(0.0);st.h=h; D4 B[4][K+3],T[4][K+3]; for(int i=0;i<4;i++){B[i][0]=yb[i];T[i][0]=yt[i];} ED.run(B,I(0.0),K,CREG,true);ED.run(T,I(0.0),K,CREG,true); I y[4],V[4][4]; for(int i=0;i<4;i++){st.rem[i]=R[i][K+1];for(int k=0;k<=K;k++){st.bx[i][k]=B[i][k];st.pt[i][k]=T[i][k].v;} y[i]=horner(st.pt[i],st.rem[i].v,I(h)); for(int j=0;j<2;j++){I v=st.rem[i].d[j];for(int k=K;k>=0;k--)v=v*I(h)+B[i][k].d[j];V[i][j]=v;} }
  bool sg=true; for(int i=0;i<16;i++){I yy[4];I xz(h*i/16*(1-1e-15),h*(i+1)/16);evalbox(st,xz,yy);I g=gfun(yy,(I*)0,&xz);if(!(CREG?g.lo>0:g.hi<0))sg=false; if(CREG==1&&i==15&&!(g.lo>.4*gc0))sg=false;} // convective: stop well before the edge

  if(kick){ const double rs=max(1e-9,est); auto rin=[&](int q,I v){return q<2?rs:10*rs*v.mag();}; // allowance for r (checked below); Y encloses the radiative solution and its tangents on [0,h]
    D4 Z[4],zz[4][K+3],zc[4][K+3]; for(int i=0;i<4;i++){Z[i].v=Y[i].v+sym(rin(i,Y[i].v));Z[i].d[i]=I(1.0);zz[i][0]=Z[i];zc[i][0]=Z[i];} I xs(0,h); static Eng<D4> E0,E1c; E0.run(zz,xs,1,0,true);D4 dT0=zz[1][1]; E1c.run(zc,xs,1,1,true);D4 dT1=zc[1][1]; D4 rw[4]={zz[0][1],dT0,E0.F[0],E0.H[0]}; // g(x)<=g(0)+x sup g', g' over both laws (mean of F' has weight 1/5); g(0) in mean value form over the parameter box
    I gd,c2,c3; for(int m=0;m<32;m++){ I yy[4],xz(h*m/32*(1-1e-15),h*(m+1)/32); evalbox(st,xz,yy); I dT,dP,f2,f3; for(int R=0;R<2;R++){ I u[4][K+3]; for(int i=0;i<4;i++)u[i][0]=yy[i]+sym(rin(i,yy[i])); EI.run(u,xz,1,R,true); if(!R){dP=u[0][1];dT=u[1][1];f2=EI.F[1];f3=EI.H[1];}else{dP=hull(dP,u[0][1]);dT=hull(dT,u[1][1]);f2=hull(f2,EI.F[1]);f3=hull(f3,EI.H[1]);} }
      c2=m?hull(c2,f2):f2;c3=m?hull(c3,f3):f3; D1 q[4]; for(int i=0;i<4;i++)q[i].v=yy[i]+sym(rin(i,yy[i])); q[0].d[0]=dP;q[1].d[0]=dT;q[2].d[0]=c2/I(5.0);q[3].d[0]=c3/I(5.0); I t=gfun(q).d[0]; gd=m?hull(gd,t):t; } // mu', la' at x are means of F', H' over [0,x]
 if(!(gd.hi<0))throw std::runtime_error("kick: slope of g");
    D4 q0=gfun(yb),q1=gfun(yt); I g0=q1.v+q0.d[0]*(bp-I(pc))+q0.d[1]*(bt-I(tc)); double gm=max(0.0,g0.hi),xh=up(gm/(-gd.hi)*(1+1e-12)); if(!(gm<.1)||(shrunk&&!(xh<.9*h))){throw std::runtime_error("kick: core not small");} if(!shrunk){h=min(max(max(6*xh,3e-7),4*(g0.hi-g0.lo)/(-gd.hi)),max(2.5*xh,1e-4));est=40*xh*gm;shrunk=true;continue;}
    double Kf[4]={h,h,1/3.*(1+1e-15),1/3.*(1+1e-15)},B[4][4]; for(int i=0;i<4;i++)for(int j=0;j<4;j++)B[i][j]=up(Kf[i]*rw[i].d[j].mag());
    auto nn=[&](const double*a,double*x){for(int i=0;i<4;i++)x[i]=a[i]*1.05+1e-300;for(int it=0;it<400;it++){bool ok=true;double n[4];for(int i=0;i<4;i++){double q=a[i];for(int j=0;j<4;j++)q=up(q+up(B[i][j]*x[j]));if(!(q<=x[i]))ok=false;n[i]=max(x[i],q*1.03);}if(ok)return;for(int i=0;i<4;i++)x[i]=n[i];if(!(x[0]<1))break;}throw std::runtime_error("kick: no contraction");};
    // D = true - radiative solution (same pc,tc).  D=D0+D': D0_T(x)=int_0^x |f_rad| g/(1+g) over g>0, D0_mu,la = mean of dF/dT D0_T, D' solves the linear integral equation with source int df D0.
    I F=-dT0.v; if(!(F.lo>0))throw std::runtime_error("kick: sign of T'"); I t0=q1.v; double tl=max(0.0,t0.lo),th=max(0.0,t0.hi),ga=-gd.hi,gb=-gd.lo; double kh=up(up(up(th*th)/dn(2*ga))*F.hi),kl=max(0.0,dn(dn(dn(tl*tl)/up(2*gb))*F.lo)/up(1+th)); I kap(kl,kh);
    double kb=up(up(up(gm*gm)/dn(2*ga))*F.hi); // the same bound for every parameter of the box
    double w1=min(1.0,up(pow(xh/h,1.5)*(1+1e-12))); I om(dn(1-w1),1.0),t3=I(1.0)/I(3.0); I D0[4]={I(0.0),kap,t3*rw[2].d[1]*kap*om,t3*rw[3].d[1]*kap*om}; double Dm[4]={0,kb,up((t3*rw[2].d[1]).mag()*kb),up((t3*rw[3].d[1]).mag()*kb)};
    double a0[4]={0,0,0,0},r[4]; for(int i=0;i<2;i++)for(int q=0;q<4;q++)a0[i]=up(a0[i]+up(B[i][q]*Dm[q])); nn(a0,r); for(int i=0;i<4;i++)if(!(r[i]+Dm[i]<.9*rin(i,Y[i].v)&&r[i]+Dm[i]<.9*rin(i,I(evalmag(st,h,i)))))throw std::runtime_error("kick: too large");
    // widths of df at equal place and equal parameters between the two solutions: maximum over 64 parts of [0,h]
    double w[4][4]={{0}}; for(int m=0;m<64;m++){ I yy[4],xz(h*m/64*(1-1e-15),h*(m+1)/64); evalbox(st,xz,yy); D4 q[4][K+3]; for(int i=0;i<4;i++){q[i][0].v=yy[i]+sym(r[i]+Dm[i]);q[i][0].d[i]=I(1.0);} E1c.run(q,xz,0,0,true); D4 rr[4]={q[0][1],q[1][1],E1c.F[0],E1c.H[0]}; for(int i=0;i<4;i++)for(int j=0;j<4;j++)w[i][j]=max(w[i][j],up(Kf[i]*(rr[i].d[j].hi-rr[i].d[j].lo))); }
    // E = d true/dp - d rad/dp = E0+E', E0_T = (length of the zone) (A_ad-A_rad) W
    double xl=max(0.0,dn(dn(max(0.0,g0.lo)/gb)*(1-1e-12))); for(int j=0;j<2;j++){ I W[4]; for(int i=0;i<4;i++)W[i]=Y[i].d[j]+sym(.25*(i<2?1:Y[i].v.mag())); I Gj(0.0); for(int q=0;q<4;q++)Gj=Gj+(dT1.d[q]-dT0.d[q])*W[q]; I E0T=I(xl,xh)*Gj,part=hull(I(0.0),I(0.0,xh)*Gj),mid=E0T*om+part*I(0.0,w1); I e0[4]={I(0.0),E0T,t3*rw[2].d[1]*mid,t3*rw[3].d[1]*mid}; double em[4]={0,part.mag(),up((t3*rw[2].d[1]).mag()*part.mag()),up((t3*rw[3].d[1]).mag()*part.mag())},a1[4],e[4];
      for(int i=0;i<4;i++){a1[i]=0;for(int q=0;q<4;q++){a1[i]=up(a1[i]+up(w[i][q]*W[q].mag()));if(i<2)a1[i]=up(a1[i]+up(B[i][q]*em[q]));}} nn(a1,e); for(int i=0;i<4;i++){if(!(e[i]+em[i]<=.25*(i<2?1:Y[i].v.mag())))throw std::runtime_error("kick: tangents");V[i][j]=V[i][j]+e0[i]+sym(e[i]);} }
    for(int i=0;i<4;i++)y[i]=y[i]+D0[i]+sym(r[i]); for(int i=0;i<4;i++)r[i]=up(r[i]+Dm[i]); { I yh[4];I xz(h*63./64,h);evalbox(st,xz,yh);for(int q=0;q<4;q++)yh[q]=yh[q]+sym(r[q]);if(!(up(gm+gd.hi*(h*.999))<0))throw std::runtime_error("kick: end"); /* g(x)<=g(0)+x sup g' */ } sg=true; }
  if(!sg){ if(h<1e-9)throw std::runtime_error("centre regime"); h*=.6; continue; }

  thinfrom(s,y); finishset(s,2,V); return h; } }
// from the start value xi (ball) of the independent variable to the exact point x0 nearby
static void tiny(double x0,const I y0[4],I xi,I y1[4],M4&A){ I d=I(x0)-xi, seg=hull(I(x0),xi); I s=hull(I(0.0),d); D4 Y[4],b[4];for(int i=0;i<4;i++){b[i]=D4(y0[i]);b[i].d[i]=I(1.0);Y[i]=b[i];} for(int it=0;it<60;it++){D4 y[4][K+3];for(int i=0;i<4;i++)y[i][0]=Y[i];ED.run(y,seg,0,0,false);bool ok=true;D4 N[4];for(int i=0;i<4;i++){N[i].v=b[i].v+s*y[i][1].v;ok=ok&&N[i].v.lo>=Y[i].v.lo&&N[i].v.hi<=Y[i].v.hi;for(int j=0;j<4;j++){N[i].d[j]=b[i].d[j]+s*y[i][1].d[j];ok=ok&&N[i].d[j].lo>=Y[i].d[j].lo&&N[i].d[j].hi<=Y[i].d[j].hi;}} if(ok&&it>0){ I yv[4];for(int i=0;i<4;i++)yv[i]=Y[i].v; if(!(gphys(yv,seg).hi<0))throw std::runtime_error("tiny: regime"); for(int i=0;i<4;i++){y1[i]=b[i].v+d*y[i][1].v;for(int j=0;j<4;j++)A.a[i][j]=b[i].d[j]+d*y[i][1].d[j];}return;} auto inf_=[&](I a){double w=(a.hi-a.lo)*.1+1e-300+a.mag()*1e-15;return I(a.lo-w,a.hi+w);}; for(int i=0;i<4;i++){Y[i].v=inf_(N[i].v);for(int j=0;j<4;j++)Y[i].d[j]=inf_(N[i].d[j]);}} throw std::runtime_error("tiny");}
// photosphere: parameters ln(R/Rsun), ln(L/Lsun), M/Msun
static double surface(Set&s,double lR,double lL,double M,I&Teff){ I bR=I(lR),bL=I(lL),bM=I(M); for(int c=0;c<s.nz;c++){bR=bR+s.G[0][c]*s.z[c];bL=bL+s.G[1][c]*s.z[c];bM=bM+s.G[2][c]*s.z[c];}
  I cs=logi(C.sig4pi); auto ph=[&](I lR,I lL,I M,I y[4],I dy[4][3],I&x0){ I th=(lL-I(2.0)*lR-cs)*I(0.25); I T4=expi(th*I(4.0)),Ti=expi(th*I(-1.0)),t35=expi(th*I(-3.5)),t9=expi(th*I(-9.0)),iR=expi(lR*I(-1.0)); I Xs=C.X-(C.prof?C.DX*expi(-(C.cq*expi(logi(M)*(I(4.0)/I(3.0))))):I(0.0)); I cR=C.iRg/(C.m0+I(1.25)*Xs),kes=dec("0.2")*(I(1.0)+Xs),Cbf=C.Cb*expi(logi(I(1.0)+Xs)*dec("0.8")),Cff=C.Cf*(I(1.0)+Xs); I tar=C.Gt*M*iR*iR; // kappa*Pg=tar  <=>  Pg = tar/kappa ; H(w)=Pg/ (1/kappa) - tar increasing
      auto Hs=[&](double w){I Pg=expp(w),rho=Pg*Ti*cR,lr=logi(rho);I k1=t35*(rho*Cff+expi(lr*dec("0.8"))*Cbf)+kes;I ik=inv(k1)+expi(lr*I(-0.5))*t9*C.Chi;return Pg/ik-tar;};
      double lo=0,hi=25; for(int i=0;i<70;i++){double c=.5*(lo+hi);if(Hs(c).mid()>0)hi=c;else lo=c;} double e=1e-15; while(!(Hs(lo-e).hi<0))e*=1.5; double wl=lo-e; e=1e-15; while(!(Hs(lo+e).lo>0))e*=1.5; I w(wl,lo+e);
      typedef Du<2> D2; D2 W(w),Th(th);W.d[0]=I(1.0);Th.d[1]=I(1.0); D2 Pg=expi(W),rho=(Pg*expi(Th*I(-1.0)))*cR,lr=logi(rho); D2 k1=addc(expi(Th*I(-3.5))*(rho*Cff+expi(lr*dec("0.8"))*Cbf),kes); D2 ik=inv(k1)+(expi(lr*I(-0.5))*expi(Th*I(-9.0)))*C.Chi; I iv_=inv(ik.v); I kw=-(ik.d[0]*iv_),kt=-(ik.d[1]*iv_);
      I dth[3]={I(-0.5),I(0.25),I(0.0)},dta[3]={I(-2.0),I(0.0),inv(M)}; I iw=inv(I(1.0)+kw); D2 p=logi(Pg+expi(Th*I(4.0))*C.a3); I i3=iR*iR*iR; y[0]=p.v;y[1]=th;y[2]=M*i3;y[3]=expi(lL)*i3; I x=expi(lR*I(2.0)); x0=x;
      I dx[3]={I(2.0)*x,I(0.0),I(0.0)}; if(MODE==1){ y[1]=x; x0=th; for(int j=0;j<3;j++){I t=dx[j];dx[j]=dth[j];dth[j]=t;} } I dm[3]={I(-3.0)*y[2],I(0.0),i3},dl[3]={I(-3.0)*y[3],y[3],I(0.0)}; I f[4][K+3];for(int i=0;i<4;i++)f[i][0]=y[i];EI.run(f,MODE==1?th:x,0,0,false);
      for(int j=0;j<3;j++){I tj=MODE==1?dx[j]:dth[j]; I dw=(dta[j]-kt*tj)*iw; I dp=p.d[0]*dw+p.d[1]*tj; dy[0][j]=dp-f[0][1]*dx[j];dy[1][j]=dth[j]-f[1][1]*dx[j];dy[2][j]=dm[j]-f[2][1]*dx[j];dy[3][j]=dl[j]-f[3][1]*dx[j];} };
  I yb[4],yt[4],dyb[4][3],dyt[4][3],xb,xt; ph(I(lR),I(lL),I(M),yt,dyt,xt); ph(bR,bL,bM,yb,dyb,xb); Teff=expi(MODE==0?yb[1]:xb); I g=gphys(yb,xb); if(!(g.hi<0))throw std::runtime_error("photosphere not radiative"); double x0=xt.mid();
  I y1[4],y2[4];M4 A,At; tiny(x0,yt,xt,y1,At); tiny(x0,yb,xb,y2,A); I V[4][4]; for(int i=0;i<4;i++)for(int j=0;j<3;j++){I t(0.0);for(int k=0;k<4;k++)t=t+A.a[i][k]*dyb[k][j];V[i][j]=t;} thinfrom(s,y1); finishset(s,3,V); return x0; }
static bool inv4(const double A[4][4],double B[4][4]){double a[4][8];for(int i=0;i<4;i++)for(int j=0;j<4;j++){a[i][j]=A[i][j];a[i][j+4]=i==j;}for(int c=0;c<4;c++){int p=c;for(int i=c;i<4;i++)if(fabs(a[i][c])>fabs(a[p][c]))p=i;std::swap_ranges(a[c],a[c]+8,a[p]);if(a[c][c]==0)return false;double d=a[c][c];for(int j=0;j<8;j++)a[c][j]/=d;for(int i=0;i<4;i++)if(i!=c){double f=a[i][c];for(int j=0;j<8;j++)a[i][j]-=f*a[c][j];}}for(int i=0;i<4;i++)for(int j=0;j<4;j++)B[i][j]=a[i][j+4];return true;}
struct Res{I F[4],J[4][4],FM[4];Path in,out;I grc,Teff;};
static Res shoot(const double u[4],double M,const double up_[4],double tau,const double v[4],double xf){ Res R; Set a,b; a.np=2;a.nz=3;b.np=3;b.nz=3; for(int i=0;i<3;i++)for(int j=0;j<3;j++){a.G[i][j]=I(0.0);b.G[i][j]=I(0.0);} a.G[0][0]=I(up_[0]);a.G[1][0]=I(up_[1]);a.G[0][1]=I(1.0);a.G[1][2]=I(1.0); a.z[0]=sym(tau);a.z[1]=sym(v[0]);a.z[2]=sym(v[1]); b.G[0][0]=I(up_[2]);b.G[1][0]=I(up_[3]);b.G[2][0]=I(1.0);b.G[0][1]=I(1.0);b.G[1][2]=I(1.0);b.z[0]=sym(tau);b.z[1]=sym(v[2]);b.z[2]=sym(v[3]);
  int ra=0,rb=0; double x=centre(a,u[0],u[1],&R.grc);ra=CREG; if(VERB>2){printf("in %d %.6f %.6f %.6f %.6f\n",ra,a.m[0],a.m[1],a.m[2],a.m[3]);} if(VERB)printf(" centre: r1=%.4f\n",sqrt(x)); advance(a,x,xf,ra,x*.2,R.in,true); x=surface(b,u[2],u[3],M,R.Teff); if(VERB)printf(" surface R^2=%.6f y %.6f %.6f %.6f %.6f r %.1e V %.3g\n",x,b.m[0],b.m[1],b.m[2],b.m[3],b.r[0].mag(),b.Vh[0][0]); advance(b,x,xf,rb,1e-5,R.out,true); if(ra!=rb)throw std::runtime_error("regimes differ at the match");
  for(int i=0;i<4;i++){R.F[i]=a.thin(i)-b.thin(i);R.J[i][0]=a.V(i,0);R.J[i][1]=a.V(i,1);R.J[i][2]=-b.V(i,0);R.J[i][3]=-b.V(i,1);R.FM[i]=-b.V(i,2);} return R; }
static void pr(const char*n,I a){printf("%s=[%.17g, %.17g] ",n,a.lo,a.hi);}
#ifndef LIB
int main(int c,char**v){ // star X Z M lnPc lnTc lnR lnL  [-r radii] [-t tau] [-n newton] [-x rf] [-v]
  const char*Xs=v[1],*Zs=v[2]; double M=atof(v[3]),u[4];for(int i=0;i<4;i++)u[i]=atof(v[4+i]); double rad=1e-9,tau=0,rf=.35; int nw=3; for(int i=8;i<c;i++){if(!strcmp(v[i],"-r"))rad=atof(v[++i]);else if(!strcmp(v[i],"-t"))tau=atof(v[++i]);else if(!strcmp(v[i],"-n"))nw=atoi(v[++i]);else if(!strcmp(v[i],"-x"))rf=atof(v[++i]);else if(!strcmp(v[i],"-v"))VERB++;else if(!strcmp(v[i],"-tol"))TOL=atof(v[++i]);else if(!strcmp(v[i],"-prof")){DXs=v[++i];Q0s=v[++i];}}
  if(DXs&&tau>0){printf("profile: only tau=0\n");return 1;} setup(Xs,Zs); double z4[4]={0,0,0,0},xf=rf*rf,Ci[4][4],J[4][4]; double du[4]={0,0,0,0};
  try{ for(int it=0;it<=nw;it++){ Res R=shoot(u,M,z4,0,z4,xf); double e=0; for(int i=0;i<4;i++)for(int j=0;j<4;j++)J[i][j]=R.J[i][j].mid(); inv4(J,Ci); double d[4],em=0,wf=0,wj=0;for(int i=0;i<4;i++){d[i]=0;for(int j=0;j<4;j++)d[i]-=Ci[i][j]*R.F[j].mid();e=max(e,fabs(R.F[i].mid()));em=max(em,fabs(d[i]));wf=max(wf,R.F[i].rad());for(int j=0;j<4;j++)wj=max(wj,R.J[i][j].rad()/(1e-30+fabs(J[i][j])));}
      if(VERB)printf(" newton %d |F|=%.2e +- %.1e |du|=%.2e relwidth J %.1e steps %d+%d\n",it,e,wf,em,wj,R.in.steps,R.out.steps); if(it<nw)for(int i=0;i<4;i++)u[i]+=d[i]; for(int i=0;i<4;i++){du[i]=0;for(int j=0;j<4;j++)du[i]-=Ci[i][j]*R.FM[j].mid();} fflush(stdout); }
    double r[4]={rad,rad,rad,rad}; Res R=shoot(u,M,du,tau,r,xf); I CF[4],E[4][4],T[4]; for(int i=0;i<4;i++){CF[i]=I(0.0);T[i]=I(0.0);for(int k=0;k<4;k++){CF[i]=CF[i]+I(Ci[i][k])*R.F[k]; I t=R.FM[k];for(int j=0;j<4;j++)t=t+R.J[k][j]*I(du[j]);T[i]=T[i]+I(Ci[i][k])*t;} for(int j=0;j<4;j++){I t(i==j?1.0:0.0);for(int k=0;k<4;k++)t=t-I(Ci[i][k])*R.J[k][j];E[i][j]=t;}}
    double e[4];bool ok=true;double emax=0;for(int i=0;i<4;i++){I t=-CF[i]-T[i]*sym(tau);for(int j=0;j<4;j++){t=t+E[i][j]*sym(r[j]);emax=max(emax,E[i][j].mag());}e[i]=t.mag();if(!(e[i]<r[i]))ok=false;} double e0[4];memcpy(e0,e,sizeof e);
    for(int k=0;k<60&&ok;k++)for(int i=0;i<4;i++){I t=-CF[i]-T[i]*sym(tau);for(int j=0;j<4;j++)t=t+E[i][j]*sym(e[j]);e[i]=min(e[i],t.mag());}
    printf("KRAWCZYK %d K %.2e %.2e %.2e %.2e box %.1e |I-CJ| %.2e tau %.2e steps %d+%d\n",ok,e0[0],e0[1],e0[2],e0[3],rad,emax,tau,R.in.steps,R.out.steps);
    I U[4];for(int i=0;i<4;i++)U[i]=I(u[i])+I(du[i])*sym(tau)+sym(e[i]); I Pc=expi(U[0]),Tc=expi(U[1]),Rr=expi(U[2]),L=expi(U[3]),rho=(Pc-C.a3*Tc*Tc*Tc*Tc)*C.cR/Tc; pr("L",L);pr("R",Rr);printf("\n");pr("Tc",Tc);pr("rhoc",rho);pr("Pc",Pc);printf("\n");pr("gradrad_c",R.grc);pr("Teff",R.Teff);printf("\nu %.17g %.17g %.17g %.17g  dudM %.6g %.6g %.6g %.6g\n",u[0],u[1],u[2],u[3],du[0],du[1],du[2],du[3]);
    for(int q=0;q<2;q++)for(auto&k:(q?R.out:R.in).ev){printf("event %s at ",k.from?"conv->rad":"rad->conv");pr("r",sqrti(k.x));pr("T",k.T);pr("m",k.m);printf("dg/dx=[%.3g,%.3g]\n",k.gp.lo,k.gp.hi);}
    printf("RESULT %s star X=%s Z=%s M=%g tau=%g\n",ok?"True":"False",Xs,Zs,M,tau); }catch(std::exception&e){printf("RESULT FAIL %s\n",e.what());return 1;} }
#endif
