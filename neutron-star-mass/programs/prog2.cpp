// Program 2: outward-rounded double intervals, independent variable = pressure p, state u=r^2, w=m/r^3,
// Moore steps (Picard box + Taylor order N, remainder over the box), first derivative with respect to p_c by dual numbers.
// Shares no code with program 1.  Build: clang++ -O2 -std=c++17 -ffp-contract=off -o prog2 prog2.cpp
// rho0 is the ENERGY density (in units of 2.7e14 g/cm^3) at which the causal core starts; pressures are in the same units.
#include <cstdio>
#include <cmath>
#include <vector>
#include <algorithm>
#include <cstdlib>
#include <cstring>
#include <string>
using namespace std;
static inline double dn(double x){return x-fabs(x)*2.3e-16-1e-300;} static inline double up(double x){return x+fabs(x)*2.3e-16+1e-300;}
struct I{double l,h; I(double a=0):l(a),h(a){} I(double a,double b):l(a),h(b){}};
static inline I operator+(I a,I b){return I(dn(a.l+b.l),up(a.h+b.h));}
static inline I operator-(I a){return I(-a.h,-a.l);}
static inline I operator-(I a,I b){return I(dn(a.l-b.h),up(a.h-b.l));}
static inline I operator*(I a,I b){double p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h;return I(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));}
struct Bad{int c;};
static inline I inv(I a){if(a.l<=0&&a.h>=0)throw Bad{1};return I(dn(1/a.h),up(1/a.l));}
static inline I operator/(I a,I b){return a*inv(b);}
static I sq(I a){if(a.l<0)throw Bad{2};return I(max(0.,dn(sqrt(a.l))),up(sqrt(a.h)));}
static I wid(I a,double e){return I(a.l-fabs(a.l)*e-1e-300,a.h+fabs(a.h)*e+1e-300);}
static I Log(I a){if(a.l<=0)throw Bad{3};return wid(I(log(a.l),log(a.h)),2e-15);} // libm error allowance 2e-15 relative (about 9 ulp)
static I Exp(I a){return wid(I(exp(a.l),exp(a.h)),2e-15);}
static I Pow(I a,I g){return Exp(g*Log(a));}
static I hull(I a,I b){return I(min(a.l,b.l),max(a.h,b.h));}
static bool in(I a,I b){return a.l>=b.l&&a.h<=b.h;}
static double mid(I a){return .5*(a.l+a.h);} static double mag(I a){return max(fabs(a.l),fabs(a.h));}
static const I PI(3.141592653589793,3.1415926535897936);
struct D{I v,d,g; D(I a=I(),I b=I(),I c=I()):v(a),d(b),g(c){}}; // value and two directional derivatives
static inline D operator+(D a,D b){return D(a.v+b.v,a.d+b.d,a.g+b.g);} static inline D operator-(D a,D b){return D(a.v-b.v,a.d-b.d,a.g-b.g);}
static inline D operator*(D a,D b){return D(a.v*b.v,a.v*b.d+a.d*b.v,a.v*b.g+a.g*b.v);} static inline D operator*(I k,D b){return D(k*b.v,k*b.d,k*b.g);}
static inline D inv(D a){I g=inv(a.v),q=-(g*g);return D(g,a.d*q,a.g*q);} static inline D operator/(D a,D b){return a*inv(b);}
static D hull(D a,D b){return D(hull(a.v,b.v),hull(a.d,b.d),hull(a.g,b.g));} static bool in(D a,D b){return in(a.v,b.v)&&in(a.d,b.d)&&in(a.g,b.g);}
static const int N=16;
struct Eos{ int n=0; double s=1; /* above p0: eps=e0+s(p-p0) */ vector<I> K,G,a,pb; I p0=I(0),e0=I(1),rho=I(0); // pieces 0..n-1 polytropes, pb[i]=pressure at the top of piece i ; then eps=e0+p-p0
  void ser(int pc,I P,int m,I*p,I*e)const{ for(int k=0;k<=m;k++)p[k]=e[k]=I(0); p[0]=P; if(m)p[1]=I(-1);
    if(pc==n){e[0]=e0+I(s)*(P-p0); if(m)e[1]=I(-s); return;}
    I g=I(1)/G[pc]; I r=Pow(P/K[pc],g), c=r; I q=-inv(P);  // (P-t)^g = sum c_k t^k
    for(int k=0;k<=m;k++){ e[k]=(I(1)+a[pc])*c; c=c*(g-I(k))*q/I(k+1);} 
    I s=I(1)/(G[pc]-I(1)); e[0]=e[0]+P*s; if(m)e[1]=e[1]-s; }
  I eps(int pc,I P)const{I p[1],e[1];ser(pc,P,0,p,e);return e[0];}
};
static I dec(const char*s){double x=strtod(s,0);return wid(I(x),2.3e-16);} // decimal constant: correctly rounded, widened one ulp
struct Core{const char*n,*p,*a,*b;}; static const Core CORES[]={{"SLy","34.384","3.005","2.988"},{"FPS","34.283","2.985","2.863"},{"WFF1","34.031","2.519","3.791"},{"AP4","34.269","2.830","3.445"},{"MPA1","34.495","3.446","3.572"},{"MS1","34.858","3.224","3.033"},{"ENG","34.437","3.514","3.130"}};
static Eos make(double f,const Core&co){ // f = energy density at the start of the causal core
  Eos E; I en=dec("2.7e14"),c2=dec("2.99792458e10")*dec("2.99792458e10"),one(1);
  const char*gs[]={"1.58425","1.28733","0.62223","1.35692",co.a,co.b}; for(auto s:gs)E.G.push_back(dec(s));
  vector<I> rs={dec("2.44034e7")/en,dec("3.78358e11")/en,dec("2.62780e12")/en}; I ln10=Log(I(10)); I r1=Exp(dec("14.7")*ln10)/en;
  E.K.push_back(dec("6.80110e-9")*Pow(en,E.G[0]-one)); for(int i=0;i<3;i++)E.K.push_back(E.K[i]*Pow(rs[i],E.G[i]-E.G[i+1]));
  I k1=Exp(dec(co.p)*ln10)/c2/en/Pow(r1,E.G[4]); rs.push_back(Pow(E.K[3]/k1,one/(E.G[4]-E.G[3]))); rs.push_back(r1); E.K.push_back(k1); E.K.push_back(k1*Pow(r1,E.G[4]-E.G[5]));
  E.a.push_back(I(0)); for(int i=0;i<5;i++)E.a.push_back(E.a[i]+E.K[i]*Pow(rs[i],E.G[i]-one)/(E.G[i]-one)-E.K[i+1]*Pow(rs[i],E.G[i+1]-one)/(E.G[i+1]-one));
  auto en_=[&](int i,I r){return (one+E.a[i])*r+E.K[i]*Pow(r,E.G[i])/(E.G[i]-one);}; int n=0; for(int i=0;i<5;i++)if(en_(i,rs[i]).h<f)n++;
  double x=1e-3,y=f; for(int i=0;i<200;i++){double z=.5*(x+y);(mid(en_(n,I(z)))<f?x:y)=z;} double w=1e-15; while(!(en_(n,I(x*(1-w))).h<f&&en_(n,I(x*(1+w))).l>f)){w*=2;if(w>1e-11)throw Bad{8};} I rh(x*(1-w),x*(1+w)); E.rho=rh; // certified root of eps(rho)=f
  for(int i=0;i<n;i++)E.pb.push_back(E.K[i]*Pow(rs[i],E.G[i]));
  E.p0=E.K[n]*Pow(rh,E.G[n]); E.e0=I(f); E.pb.push_back(E.p0); E.n=n+1; return E;}
struct St{D u,w;};
template<int M> static void coef(const I*P,const I*e,D u0,D w0,D*u,D*w){ // Taylor coefficients up to M in t, p=P-t
  static thread_local D A[N+2],B[N+2],Q[N+2],C[N+2],E[N+2],F[N+2],G[N+2],H[N+2]; u[0]=u0;w[0]=w0;
  D iE,iu=inv(u0);
  for(int k=0;k<M;k++){ D s; for(int i=0;i<=k;i++)s=s+u[i]*w[k-i]; A[k]=s; B[k]=(k?D():D(I(1)))-I(2)*A[k]; Q[k]=D(I(4)*PI*P[k])+w[k]; C[k]=D(e[k]+P[k]);
    s=D(); for(int i=0;i<=k;i++)s=s+C[i].v*Q[k-i]; E[k]=s; if(!k)iE=inv(E[0]);
    s=I(2)*B[k]; for(int i=1;i<=k;i++)s=s-E[i]*F[k-i]; F[k]=s*iE; I d=inv(I(k+1)); u[k+1]=d*F[k];
    s=F[k]; for(int i=1;i<=k;i++)s=s-u[i]*G[k-i]; G[k]=s*iu; H[k]=D(I(2)*PI*e[k])-I(1.5)*w[k];
    s=D(); for(int i=0;i<=k;i++)s=s+H[i]*G[k-i]; w[k+1]=d*s; } }
static bool mstep(const Eos&E,int pc,I P,I Pn,St&Y){ I T=P-Pn; I T0=hull(I(0),T); I PB=hull(Pn,P); I p[N+1],e[N+1]; D u[N+2],w[N+2]; 
  try{ St B=Y; bool ok=false; I p1[1],e1[1]; E.ser(pc,PB,0,p1,e1);
    for(int it=0;it<14&&!ok;it++){ D uu[2],ww[2]; I pp[2]={PB,I(-1)},ee[2]={e1[0],I(0)}; coef<1>(pp,ee,B.u,B.w,uu,ww);
      St Z{Y.u+T0*uu[1],Y.w+T0*ww[1]}; if(it&&in(Z.u,B.u)&&in(Z.w,B.w)){ok=true;B=Z;break;}
      auto infl=[](I a){double r=(a.h-a.l)*.1+mag(a)*1e-14+1e-40;return I(a.l-r,a.h+r);}; B.u=D(infl(Z.u.v),infl(Z.u.d),infl(Z.u.g));B.w=D(infl(Z.w.v),infl(Z.w.d),infl(Z.w.g)); if(B.u.v.l<=0)return false; }
    if(!ok)return false; D U[N+2],W[N+2]; E.ser(pc,PB,N,p,e); coef<N>(p,e,B.u,B.w,U,W); E.ser(pc,P,N,p,e); coef<N>(p,e,Y.u,Y.w,u,w);
    D su=U[N],sw=W[N]; double ru=mag(su.v),rw=mag(sw.v); double tn=pow(T.h,N); if(ru*tn>1e-13*fabs(mid(Y.u.v))+.02*(Y.u.v.h-Y.u.v.l)||rw*tn>1e-13*fabs(mid(Y.w.v))+.02*(Y.w.v.h-Y.w.v.l))return false;
    for(int k=N-1;k>=0;k--){su=u[k]+T*su;sw=w[k]+T*sw;} Y.u=su;Y.w=sw; return true;}catch(Bad){return false;} }
static I cap(I a,I b){I c(max(a.l,b.l),min(a.h,b.h)); if(c.l>c.h)throw Bad{9}; return c;}
// one step for a box: Y (values, theta-derivative in .d), C = trajectory of the centre parameter, dl = theta - centre
static bool bstep(const Eos&E,int pc,I P,I Pn,St&Y,St&C,I dl){ St Z,X=C; Z.u=D(hull(Y.u.v,C.u.v),I(1),I(0)); Z.w=D(hull(Y.w.v,C.w.v),I(0),I(1)); /* hull: the segment from the centre must lie in the box */ I cu(mid(C.u.v)),cw(mid(C.w.v)); X.u=D(cu);X.w=D(cw);
  if(!mstep(E,pc,P,Pn,Z)||!mstep(E,pc,P,Pn,X))return false; I du=Y.u.v-C.u.v,dw=Y.w.v-C.w.v; St R; I eu=C.u.v-cu,ew=C.w.v-cw; X.u.v=X.u.v+Z.u.d*eu+Z.u.g*ew; X.w.v=X.w.v+Z.w.d*eu+Z.w.g*ew;
  R.u.d=Z.u.d*Y.u.d+Z.u.g*Y.w.d; R.w.d=Z.w.d*Y.u.d+Z.w.g*Y.w.d;
  R.u.v=cap(cap(Z.u.v,X.u.v+Z.u.d*du+Z.u.g*dw),X.u.v+R.u.d*dl); R.w.v=cap(cap(Z.w.v,X.w.v+Z.w.d*du+Z.w.g*dw),X.w.v+R.w.d*dl); Y=R;C=X; return true; }
static bool go(const Eos&E,int pc,I P,double Pend,St&Y,double T0=0,St*C=0,I dl=I(0)){ // integrate down to Pend (0 allowed only for the stiff piece)
  double fr=.2; int cnt=0; while(true){ if(++cnt>1500){if(getenv("V"))fprintf(stderr,"cnt pc %d p %.4g fr %.3g u %.4g %.4g w %.4g %.4g\n",pc,mid(P),fr,Y.u.v.l,Y.u.v.h,Y.w.v.l,Y.w.v.h);return false;} I end = pc>0? E.pb[pc-1]:I(Pend); double cur=mid(P),rem=cur-mid(end); 
    double T=T0>0?T0:fr*(cur+(pc==E.n?0.3:0)); bool last=false; I Pn; 
    if(T>=rem*.999){Pn=end;last=true;} else if(T>.6*rem)Pn=I(cur-.5*rem); else Pn=I(cur-T);
    St Z=Y,ZC; if(C)ZC=*C; bool good; try{good=C?bstep(E,pc,P,Pn,Z,ZC,dl):mstep(E,pc,P,Pn,Z);}catch(Bad){good=false;} if(!good){ if(T0>0)T0*=.5; else fr*=.6; if(fr<1e-4||(T0>0&&T0<1e-9*cur)){if(getenv("V"))fprintf(stderr,"go fail pc %d p %.4g fr %.3g T0 %.3g u %.4g %.4g w %.4g %.4g\n",pc,cur,fr,T0,Y.u.v.l,Y.u.v.h,Y.w.v.l,Y.w.v.h);return false;} continue;}
    if(C)*C=ZC; Y=Z;P=Pn; if(T0>0){T0*=1.5;if(T0>.2*(cur+(pc==E.n?.3:0)))T0=0;} else fr=min(.45,fr*1.3); if(last){if(pc==0)return true;pc--;} } }
// ---- regular centre: Taylor models on s in [0,1], p=pc(1-s)+p1 s
static const int L=7; struct TM{I c[L],r;};
static const I U1(0,1);
static I rp(const TM&a){I x=a.c[0];for(int k=1;k<L;k++)x=x+hull(I(0),a.c[k]);return x;} static I rg(const TM&a){return rp(a)+hull(I(0),a.r);}
static TM operator+(const TM&a,const TM&b){TM z;for(int k=0;k<L;k++)z.c[k]=a.c[k]+b.c[k];z.r=a.r+b.r;return z;} static TM operator*(I q,const TM&a){TM z;for(int k=0;k<L;k++)z.c[k]=q*a.c[k];z.r=q*a.r;return z;}
static TM operator*(const TM&a,const TM&b){TM z;I r;for(int k=0;k<2*L-1;k++){I s;for(int i=max(0,k-L+1);i<=min(k,L-1);i++)s=s+a.c[i]*b.c[k-i]; if(k<L)z.c[k]=s;else r=r+(k==L?s:s*U1);} z.r=r+a.r*rg(b)+b.r*rp(a);return z;}
static TM tinv(const TM&a){TM g;I q=inv(a.c[0]);for(int k=0;k<L;k++){I s=k?I(0):I(1);for(int i=1;i<=k;i++)s=s-a.c[i]*g.c[k-i];g.c[k]=s*q;} g.r=I(0);TM f=a*g;g.r=-(f.r/rg(a));return g;}
static TM tsq(const TM&a){TM h;h.c[0]=sq(a.c[0]);I q=inv(I(2)*h.c[0]);for(int k=1;k<L;k++){I s=a.c[k];for(int i=1;i<k;i++)s=s-h.c[i]*h.c[k-i];h.c[k]=s*q;}h.r=I(0);TM f=h*h;h.r=(a.r-f.r)/(sq(rg(a))+rp(h));return h;}
static TM av(const TM&a,double b){TM z;for(int k=0;k<L;k++)z.c[k]=a.c[k]/I(k+b);z.r=a.r/I(L+b);return z;} static TM xs(const TM&a){TM z;z.c[0]=I(0);for(int k=1;k<L;k++)z.c[k]=a.c[k-1];z.r=a.c[L-1]+hull(I(0),a.r);return z;}
static TM tc(I a,I b=I(0)){TM z;z.c[0]=a;z.c[1]=b;return z;}
struct DT{TM v,d;}; static DT operator+(const DT&a,const DT&b){return{a.v+b.v,a.d+b.d};} static DT operator*(I k,const DT&a){return{k*a.v,k*a.d};} static DT operator*(const DT&a,const DT&b){return{a.v*b.v,a.v*b.d+a.d*b.v};}
static DT dinv(const DT&a){TM g=tinv(a.v);return{g,I(-1)*(a.d*g*g)};} static DT dsq(const DT&a){TM h=tsq(a.v);return{h,I(.5)*(a.d*tinv(h))};}
static DT dav(const DT&a,double b){return{av(a.v,b),av(a.d,b)};} static DT dxs(const DT&a){return{xs(a.v),xs(a.d)};}
static bool centre(const Eos&E,int pc,I p,double p1,St&Y){ try{ I l=p-I(p1); DT P{tc(p,-l),tc(I(1),I(-1))},e,es; bool stiff=pc==E.n;
   if(stiff){e.v=tc(E.e0+I(E.s)*(p-E.p0),-(I(E.s)*l));e.d=I(E.s)*P.d;es.v=tc(-(I(E.s)*l));es.d=tc(I(-E.s));}
   else{ I a[L+3],b[L+3],A[L+3],B[L+3];E.ser(pc,p,L+2,a,b);E.ser(pc,hull(I(p1),p),L+2,A,B); TM e1,e2; I q(1); // e1=d eps/dp, e2=d2 eps/dp2 along p=pc-l s
     for(int k=0;k<=L;k++){ I c1=-I(k+1),c2=I((k+1)*(k+2)); if(k<L){e.v.c[k]=b[k]*q;e1.c[k]=c1*b[k+1]*q;e2.c[k]=c2*b[k+2]*q;} else {e.v.r=B[k]*q;e1.r=c1*B[k+1]*q;e2.r=c2*B[k+2]*q;} q=q*l; }
     TM oms=tc(I(1),I(-1)); e.d=e1*oms; es.v=(-l)*e1; es.d=(I(-1)*e1)+(-l)*(e2*oms); }
   DT one{tc(I(1)),tc(I(0))},LL{tc(l),tc(I(1))},EP=e+P,P4=(I(4)*PI)*P;
   auto phi=[&](DT&U,DT&w){ DT U2=dav(I(2)*((one+I(-2)*dxs(LL*U*w))*dinv(EP*(P4+w))),1); DT q=dsq(U2),q3=q*U2; DT w2=(I(4)*PI/I(3))*(e+I(-1)*dxs(dinv(q3)*dav(es*q3,2.5))); U=U2;w=w2;};
   DT U{tc(I(2)/((e.v.c[0]+p)*I(4)*PI*(p+e.v.c[0]/I(3)))),tc(I(0))},w{tc(I(4)*PI/I(3)*e.v.c[0]),tc(I(0))};
   for(int k=0;k<L+1;k++){U.v.r=U.d.r=w.v.r=w.d.r=I(0);phi(U,w);} 
   auto big=[](I a){double m=mag(a)*2+1e-60;return I(-m,m);};
   for(int it=0;it<10;it++){ DT A=U,B=w; for(TM*t:{&A.v,&A.d,&B.v,&B.d})t->r=big(t->r); DT a=A,b=B; phi(a,b); 
     if(in(a.v.r,A.v.r)&&in(a.d.r,A.d.r)&&in(b.v.r,B.v.r)&&in(b.d.r,B.d.r)){ auto end=[](const TM&t){I s=t.r;for(int k=L-1;k>=0;k--)s=s+t.c[k];return s;}; Y.u=D(l)*D(end(a.v),end(a.d))+D(I(0),end(a.v));Y.w=D(end(b.v),end(b.d)); return true;} U=a;w=b; }
   return false; }catch(Bad){return false;} }
static D mass(const St&Y){ // .d = derivative in theta
  I q=sq(Y.u.v); return D(q*Y.u.v*Y.w.v, q*(I(1.5)*Y.w.v*Y.u.d+Y.u.v*Y.w.d)); }
static double PCUT=1e-16;
static bool star(const Eos&E,I p,D&M,I&R2){ int pc=0; while(pc<E.n&&p.l>=E.pb[pc].l*(1-1e-13))pc++; double base=pc?mid(E.pb[pc-1]):0; double l=p.l,pend=E.n?PCUT:0;
  for(double fr=min(.35,max(.02,8*(p.h-p.l)/p.l));fr>1e-7;fr*=.4){ if(p.h>p.l&&fr*(l+(pc==E.n?.2:0))<(p.h-p.l))return false; double d=fr*(l+(pc==E.n?.2:0)); if(d>.5*(l-base))d=.5*(l-base); if(d<=0)return false; double p1=l-d; St Y; const int SB=p.h>p.l?48:1; bool okc=true; for(int i=0;i<SB&&okc;i++){ I pi=p; if(SB>1){double w=(p.h-p.l)/SB; pi=I(max(p.l,p.l+w*(i-1e-6)),i==SB-1?p.h:min(p.h,p.l+w*(i+1+1e-6)));} St Z; okc=centre(E,pc,pi,p1,Z); if(!okc)break; if(!i)Y=Z; else {Y.u=hull(Y.u,Z.u);Y.w=hull(Y.w,Z.w);} } if(getenv("V"))fprintf(stderr,"centre fr %.3g ok%d u %.4g %.4g w %.4g %.4g\n",fr,okc,Y.u.v.l,Y.u.v.h,Y.w.v.l,Y.w.v.h); if(!okc)continue; bool two=true; St C; I c(.5*(p.l+p.h)); I dl=hull(p-c,I(0)); if(!centre(E,pc,c,p1,C))continue; {try{Y.u.v=cap(Y.u.v,C.u.v+Y.u.d*dl);Y.w.v=cap(Y.w.v,C.w.v+Y.w.d*dl);}catch(Bad){continue;}} if(!go(E,pc,I(p1),pend,Y,d,two?&C:0,dl))continue; M=mass(Y);R2=Y.u.v; M.v=cap(M.v,mass(C).v+M.d*dl); return true;} return false;}
static I hcutI(const Eos&E){I G0=E.G[0],o(1);return G0/(G0-o)*E.K[0]*Pow(Pow(I(PCUT)/E.K[0],o/G0),G0-o);} // bound for int_0^PCUT dp/(eps+p) <= Gamma/(Gamma-1) K rho^(Gamma-1)
static I Rsurf(const Eos&E,I m,I u){ I r=sq(u); I R=inv(inv(r)-hcutI(E)/I(m.l)); if(R.l<=0)throw Bad{7}; return I(r.l,R.h);} // 0 <= 1/r-1/R <= h_cut/m
static D tail(const Eos&E,D M,I u){ if(!E.n)return M; if(M.v.l<=0)return D(I(0,1e9),M.d); try{ I R=Rsurf(E,M.v,u); I x=I(4)*PI*R*R*R*R*I(PCUT)/I(M.v.l); return D(I(M.v.l,up(M.v.h+x.h)),M.d);}catch(Bad){return D(I(0,1e9),M.d);} } // dm/dp <= 4 pi r^4/m
static bool crude1(const Eos&E,double a,double b,D&M,double tf){ try{ double p1=a*(1-tf); int lo=0,hi=0; while(lo<E.n&&p1>=E.pb[lo].l)lo++; while(hi<E.n&&b>=E.pb[hi].l)hi++; if(lo<E.n&&p1>=E.pb[lo].l*(1-1e-12))return false;
   I e1=E.eps(lo,I(p1)),e2=E.eps(hi,I(b)); if(hi>lo+1)return false; I ee(e1.l,e2.h), W=I(4)*PI/I(3)*ee, PP(p1,b), dr=I(a,b)-I(p1); I um=dr*(I(2)/((ee+PP)*(I(4)*PI*PP+W))); I ut(0,um.h); if(2*(ut*W).h>=1)return false;
   St Y,C; Y.u=D(dr*(I(2)*(I(1)-I(2)*ut*W)/((ee+PP)*(I(4)*PI*PP+W))),I(-1e200,1e200)); Y.w=D(W,I(-1e200,1e200)); C.u=D(I(mid(Y.u.v)));C.w=D(I(mid(W))); if(!go(E,lo,I(p1),E.n?PCUT:0,Y,tf*a,&C,I(-1,1)))return false; M=tail(E,mass(Y),Y.u.v); M.d=I(-1e300,1e300); return true;}catch(Bad){return false;} }
static bool crude(const Eos&E,double a,double b,D&M){ D m; bool ok=false; for(double t:{1e-3,1e-4,1e-5,3e-6})if(crude1(E,a,b,m,t)){ if(!ok||m.v.h<M.v.h)M=m; ok=true; } return ok;}
static vector<pair<double,double>> edges(const Eos&E,double lo,double hi,vector<double>&g){ // small boxes around every piece boundary; geometric grid above it
  vector<pair<double,double>> v; for(auto q:E.pb)if(q.h>lo&&q.l<hi){ double a=q.l*(1-1e-9),b=q.h*(1+1e-9); v.push_back({a,b}); g.push_back(a);g.push_back(b); for(double z=1.25e-9;z<1.25e-6;z*=1.25){double b2=q.h*(1+z); v.push_back({b,b2}); g.push_back(b2); b=b2;} for(double d=1e-6*q.h;d<.2*q.h;){d*=1.12; if(q.h+d<hi)g.push_back(q.h+d);} } sort(g.begin(),g.end()); return v;}
struct Res{long n=0,fail=0;double hi=0,critlo=1e9,crithi=-1e9;};
static double TAIL=0; // largest mass of the layer below PCUT in boxes accepted by the sign of the derivative (which is that of the mass above PCUT)
static double PM=0; // central pressure of the maximum: only boxes within 1 % of it may be treated as critical boxes
static void sweep(const Eos&E,double a,double b,double Mlow,double wmin,Res&R,int dep=0){ D M;I u; bool ok=star(E,I(a,b),M,u); R.n++; if(ok){double cut=M.v.h; M=tail(E,M,u); if(M.v.h<Mlow){R.hi=max(R.hi,M.v.h);return;} if(E.n==0||a>=E.p0.h){ if(M.d.l>0||M.d.h<0){TAIL=max(TAIL,up(M.v.h-cut));return;} } }
  double c=.5*(a+b); if(dep==0&&getenv("V"))printf("%.6g %.6g ok%d M %.6g %.6g d %.4g %.4g\n",a,b,ok,M.v.l,M.v.h,M.d.l,M.d.h); if(b-a<1e-9*a&&!(fabs(c-PM)<1e-2*PM)){R.fail++;return;} if(b-a<wmin&&fabs(c-PM)<1e-2*PM){ D m;I v; if(ok&&star(E,I(c),m,v)){m=tail(E,m,v); double t=up(m.v.h+mag(M.d)*(b-a)); R.hi=max(R.hi,t);R.critlo=min(R.critlo,a);R.crithi=max(R.crithi,b);} else R.fail++; return;} sweep(E,a,c,Mlow,wmin,R,dep+1);sweep(E,c,b,Mlow,wmin,R,dep+1);}
static bool capstar(const Eos&E,double P,double ua,double ub,double&hi){ St Y; I e=E.eps(E.n,I(P)); double pp=P; try{ if(ua<=0){ double t=1e-3*P; I e1=E.eps(E.n,I(P-t)); I W=I(4)*PI/I(3)*hull(e1,e); I ce=hull(e1,e)+I(P-t,P), den=ce*(I(4)*PI*I(P-t,P)+W); I du(0,(I(2)/den).h); I ut=I(0,ub)+I(0,t)*du; if(2*(ut*W).h>=1)return false; I sl=I(2)*(I(1)-I(2)*ut*W)/den; Y.u=D(I(0,ub)+(I(P)-I(P-t))*sl);Y.w=D(W);pp=P-t; } else {Y.u=D(I(ua,ub));Y.w=D(I(4)*PI/I(3)*e);} }catch(Bad){return false;}
  if(Y.u.v.l<=0)return false; St C; C.u=D(I(mid(Y.u.v)));C.w=D(I(mid(Y.w.v))); Y.u.d=Y.w.d=I(-1e200,1e200); I dl(0); if(ua>0){Y.u.d=I(1);Y.w.d=I(0);C.w=Y.w;dl=Y.u.v-C.u.v;} else dl=I(-1,1); if(!go(E,E.n,I(pp),E.n?PCUT:0,Y,.05*Y.u.v.l*P,&C,dl))return false; D M=tail(E,mass(Y),Y.u.v); if(ua>0){D Mc=tail(E,mass(C),C.u.v);M.v=cap(M.v,Mc.v+M.d*dl);} hi=M.v.h; return true;}
static void capsweep(const Eos&E,double P,double a,double b,double Mlow,Res&R,int dep=0){ double h=-1; R.n++; bool okk=capstar(E,P,a,b,h); if(getenv("V"))fprintf(stderr,"cap %.4g %.4g dep %d ok%d h %.6g\n",a,b,dep,okk,h); if(okk&&h<Mlow){R.hi=max(R.hi,h);return;} if(dep>18){R.fail++;return;} double c=a>0?.5*(a+b):b/2; capsweep(E,P,a,c,Mlow,R,dep+1);capsweep(E,P,c,b,Mlow,R,dep+1);}
struct Out{double lo,hi,p1,p2;};
int main(int ac,char**av){ // prog2 max|radius|cmin|point|low <bare|1|1.5|2> <slope> <core> [number] [number]
  setvbuf(stdout,0,_IOLBF,0); if(ac<5){puts("usage: prog2 max|radius|cmin|point <bare|1|1.5|2> <slope> <core> [args]");return 2;}
  string md=av[1]; bool bare=!strcmp(av[2],"bare"); const Core*co=0; for(auto&c:CORES)if(!strcmp(c.n,av[4]))co=&c; if(!co){puts("unknown core");return 2;}
  Eos E=bare?Eos():make(atof(av[2]),*co); E.s=atof(av[3]); double e0=bare?1:atof(av[2]); D M;I u;
  I cc=dec("2.99792458e10"),Gn=dec("6.67430e-8"),ru=dec("2.7e14"),sg=sq(Gn*ru); I MS=cc*cc*cc/(dec("1.32712440018e26")*sg),KM=cc/sg/I(1e5);
  printf("START prog2"); for(int i=1;i<ac;i++)printf(" %s",av[i]); puts("");
  if(!bare)printf("rest-mass density at the join [%.12g,%.12g] p0 [%.12g,%.12g] eps0 %.6g pieces %d (units 2.7e14 g/cm^3)\n",E.rho.l,E.rho.h,E.p0.l,E.p0.h,e0,E.n);
  if(md=="cmin"){ // lower bound of eps/p^(3/4) for 0<p<=P (P=0: up to p0)
    double P=ac>5?atof(av[5]):0; if(P<=0)P=E.p0.h; double best=1e300,at=0; for(int i=0;i<E.n;i++){ I g=E.G[i]; double hi=i<E.n-1?E.pb[i].h:E.p0.h, lo=i?E.pb[i-1].l:E.pb[0].l*1e-6; if(lo>=P)break; hi=min(hi,P); int k=400000; double q=pow(hi/lo,1./k),x=lo;
      for(int j=0;j<k;j++){double y=j==k-1?hi:x*q; I p(x,y); double v=(((I(1)+E.a[i])*Pow(p/E.K[i],inv(g))+p*inv(g-I(1)))/Pow(p,I(.75))).l; if(v<best){best=v;at=x;} x=y;}
      if(i==0){double v=((I(1)+E.a[0])*Pow(I(lo)/E.K[0],inv(g))/Pow(I(lo),I(.75))).l; best=min(best,v);} } // below lo: exponent 1/G-3/4<0, so the first term is decreasing
    I b=dec("4.55468")/(I(best)*I(best))*MS; printf("RESULT CMIN f=%s core=%s P=%.6g c>=%.10g (near p=%.5g) hand bound M<=%.8g Msun\n",av[2],av[4],P,best,at,b.h); return 0; }
  if(md=="point"){ if(!star(E,I(atof(av[5])),M,u)){puts("fail");return 1;} I R=Rsurf(E,E.n?M.v:I(1),u); if(!E.n)R=sq(u); M=tail(E,M,u); printf("M [%.15g,%.15g] = [%.10g,%.10g] Msun R [%.10g,%.10g] km\n",M.v.l,M.v.h,(M.v*MS).l,(M.v*MS).h,(R*KM).l,(R*KM).h); return 0; }
  double plow=bare?.13:min(E.p0.l*.999,e0>=2?.05:1e9);
  auto inlist=[&](vector<pair<double,double>>&ed,double x,double y){for(auto z:ed)if(x>=z.first&&y<=z.second)return true;return false;};
  if(md=="radius"){ // smallest p_c with M_B(p_c)=Mt
    I T=dec(av[5])/MS; double a=E.p0.h*1.0001,b=1.6*e0; D m;I v; for(int i=0;i<48;i++){double c=.5*(a+b); if(!star(E,I(c),m,v)){puts("fail");return 1;} (mid(m.v)<mid(T)?a:b)=c;}
    double lo=a*(1-3e-6),hi=b*(1+3e-6); D m1,m2;I v1,v2; if(!star(E,I(lo),m1,v1)||!star(E,I(hi),m2,v2)){puts("fail");return 1;} m1=tail(E,m1,v1); m2=tail(E,m2,v2); bool br=m1.v.h<T.l&&m2.v.l>T.h; double Mt=T.l;
    Res A; vector<double> g; for(double x=plow;x<lo;x*=1.02)g.push_back(x); g.push_back(lo); double top=0; auto ed=edges(E,plow,lo,g); for(auto x:ed){D m; if(crude(E,x.first,x.second,m)&&m.v.h<Mt)top=max(top,m.v.h);else A.fail++;}
    long sl=0; auto rec=[&](auto&&self,double x,double y,int dep)->void{ D q;I w; A.n++; if(star(E,I(x,y),q,w)){q=tail(E,q,w); if(q.v.h<Mt){top=max(top,q.v.h);return;}} if(dep>40||y-x<1e-10*x){A.fail++;return;} double c=.5*(x+y); self(self,x,c,dep+1);self(self,c,y,dep+1);};
    for(size_t i=0;i+1<g.size();i++){if(g[i+1]<=g[i]||g[i+1]>lo)continue; if(inlist(ed,g[i],g[i+1])){sl++;continue;} rec(rec,g[i],g[i+1],0);}
    D mb;I vb; bool ok=star(E,I(lo,hi),mb,vb)&&br&&!A.fail; I R=Rsurf(E,mb.v,vb);
    printf("RESULT RADIUS f=%s core=%s M=%s %s : p_c from %.6g to p_min all below M (boxes %ld fail %ld edge %ld); p_min [%.9g,%.9g] eps_c/2.7e14 [%.9g,%.9g] R [%.8g,%.8g] km\n",av[2],av[4],av[5],ok?"OK":"INCOMPLETE",plow,A.n,A.fail,(long)ed.size(),lo,hi,E.eps(E.n,I(lo)).l,E.eps(E.n,I(hi)).h,(R*KM).l,(R*KM).h); return ok?0:1; }
  // largest mass over all central pressures from plow upward
  double x0=.8*e0,x1=3*e0; for(int i=0;i<70;i++){double c=.5*(x0+x1);D m;I v;if(!star(E,I(c),m,v)){puts("fail point");return 1;} (mid(m.d)>0?x0:x1)=c;} double pm=.5*(x0+x1); PM=pm; double P=5*e0;
  if(!star(E,I(pm),M,u)){puts("fail");return 1;} I R=E.n?Rsurf(E,M.v,u):sq(u); M=tail(E,M,u); double Mlow=M.v.l; printf("best p_c %.12g M [%.15g,%.15g] R [%.10g,%.10g] km M/R %.10g\n",pm,M.v.l,M.v.h,(R*KM).l,(R*KM).h,mid(M.v)/mid(R));
  Res A; vector<double> g; for(double x=plow;x<P;){g.push_back(x); x*= x<.1? 1.02:1.03;} g.push_back(P);
  vector<pair<double,double>> ed; if(!bare){ed=edges(E,plow,P,g); for(auto x:ed){D m; if(crude(E,x.first,x.second,m)&&m.v.h<Mlow)A.hi=max(A.hi,m.v.h);else A.fail++;}}
  for(size_t i=0;i+1<g.size();i++){ if(g[i+1]<=g[i]||inlist(ed,g[i],g[i+1]))continue; sweep(E,g[i],g[i+1],Mlow,1e-6,A);}
  printf("p_c in [%.6g,%.6g]: boxes %ld fail %ld edge boxes %zu; critical p_c in [%.9g,%.9g]; layer mass %.2g\n",plow,P,A.n,A.fail,ed.size(),A.critlo,A.crithi,TAIL);
  I eP=E.eps(E.n,I(P)); I y=(I(P)+eP/I(3))/(I(P)+eP); I um=I(3)*(I(1)-y*y)/(I(8)*PI*eP); Res Cc; {double x=1e-5; capsweep(E,P,0,x,Mlow,Cc); while(x<um.h){double z=min(x*1.08,um.h); capsweep(E,P,x,z,Mlow,Cc); x=z;}} printf("constant-density caps above P=%g, core radius^2 in [0,%.6g]: boxes %ld fail %ld max M %.10g\n",P,um.h,Cc.n,Cc.fail,Cc.hi);
  double U=up(max(max(A.hi,Cc.hi),Mlow)+TAIL); bool ok=!A.fail&&!Cc.fail; I W=I(Mlow,U)*MS;
  printf("RESULT MAX f=%s slope=%s core=%s %s M_max [%.15g,%.15g] = [%.9f,%.9f] Msun R %.6f km\n",av[2],av[3],av[4],ok?"OK":"INCOMPLETE",Mlow,U,W.l,W.h,mid(R*KM)); return ok?0:1; }
