// Program B for the theorem on all densities: sums over cells in interval arithmetic.  IEEE double, every operation widened outward
// (compile with -ffp-contract=off and without fast-math options).  Called by cert_b_all.py.
// stdin: d T0flag tol nlev ; then intervals (lo hi): eta lam al be zb T iphi2(=1/phi^2) volfac(=1/(pi*phi)) htheta(node spacing) ; then 2^nlev+1 lines lo hi of u_k=sin^2(theta_k/2);
// then 2^nlev+1 lines lo hi of v_k=(1-cos(phi1 s_k))/phi1^2, s_k=theta_k/phi, phi1 belonging to f1 (s_k^2/2 for f1=0): UPPER bound of omega_j/phi^2 in the box, for M.
#include <cstdio>
#include <cmath>
#include <vector>
#include <algorithm>
using namespace std; typedef double D; struct I{D lo,hi;};
static const D E=2.3e-16,DN=1e-300;
static inline D dn(D x){return x-fabs(x)*E-DN;} static inline D upp(D x){return x+fabs(x)*E+DN;}
static inline I operator+(I a,I b){return{dn(a.lo+b.lo),upp(a.hi+b.hi)};} static inline I operator-(I a,I b){return{dn(a.lo-b.hi),upp(a.hi-b.lo)};}
static inline I operator*(I a,I b){D p=a.lo*b.lo,q=a.lo*b.hi,r=a.hi*b.lo,s=a.hi*b.hi;return{dn(min(min(p,q),min(r,s))),upp(max(max(p,q),max(r,s)))};}
static inline I inv(I a){ if(!(a.lo>0)) {return{0,INFINITY};} return{dn(1/a.hi),upp(1/a.lo)};} static inline I operator/(I a,I b){return a*inv(b);}
static inline I sq(I a){return{dn(sqrt(max(0.,a.lo))),upp(sqrt(a.hi))};} static inline I C(D x){return{x,x};}
static int d,nlev; static bool T0; static I eta,lam,al,be,zb,T,ip2,vf,hth; static vector<I> u,vm; static D tol; static long cnt=0,fail=0; static I total={0,0};
static D sup(I A,I q,I M,bool check){ // upper bound of sup_x A(cx+Tx^2)-q(cx+Tx^2+zb)x^2, c=sqrt(M/2); check=false: plain estimate for the refinement rule only
  if(A.hi<=0) return 0; A.lo=A.hi; q.hi=q.lo; M.lo=M.hi; I c=sq(M*C(.5)); D a=A.hi,Q=q.lo,cc=c.hi,z=zb.lo,t=T.hi; I Z=C(z),TT=C(t);
  auto g=[&](D x){return a*(cc+2*t*x)-Q*x*(3*cc*x+4*t*x*x+2*z);}; D lo,hi;
  if(T0){ hi=(-z+sqrt(z*z+3*a*cc*cc/Q))/(3*cc); lo=hi; } else { lo=0;hi=1; while(g(hi)>0){lo=hi;hi*=2;} for(int i=0;i<40;i++){D x=(lo+hi)/2; if(g(x)>0) lo=x; else hi=x;} }
  if(!check) return a*(hi*cc+t*hi*hi)-Q*(lo*cc+t*lo*lo+z)*lo*lo;
  auto G=[&](D x){I X=C(x); return A*(c+C(2)*TT*X)-q*X*(C(3)*c*X+C(4)*TT*X*X+C(2)*Z);};
  for(D w=1e-9;w<.5;w*=30){ D l=lo*(1-w),h=hi*(1+w); if(G(l).lo>=0&&G(h).hi<=0){ I L=C(l),H=C(h); return max(0.,(A*(H*c+TT*H*H)-q*(L*c+TT*L*L+Z)*L*L).hi);} }
  fail++; return INFINITY; }
static void rec(int*ix,int lev){ int st=1<<(nlev-lev); I ul={0,0},uh={0,0},vM={0,0},wl={0,0}; D whi=0; bool sg=true;
  for(int j=0;j<d;j++){ I a=u[ix[j]*st],b=u[(ix[j]+1)*st]; ul=ul+a; uh=uh+b; vM=vM+vm[(ix[j]+1)*st]; I wa=C(4)*a*(C(1)-a),wb=C(4)*b*(C(1)-b); D m=max(0.,min(wa.lo,wb.lo)); wl=wl+C(m); sg=sg&&(m<1e-25);
    whi+=(a.lo<.5&&b.hi>.5)?1:max(wa.hi,wb.hi);}
  I dd=C(d); I vl=C(2)*ul/dd*ip2, vh=C(2)*uh/dd*ip2; vM=vM/dd; I A=eta-vl; A.lo=A.hi; I Mu=al+be*vM; Mu.lo=Mu.hi;
  if(A.hi<=0) return;
  I h=hth*C(st), hs=h*vf; I vol=hs*hs; if(d==3) vol=vol*hs; D mu;
  if(d==2) mu=ix[0]==ix[1]?1:2; else mu=(ix[0]==ix[1]&&ix[1]==ix[2])?1:((ix[0]==ix[1]||ix[1]==ix[2])?3:6);
  D up,lw=0;
  if(!sg){ I q=lam*wl*ip2; q.hi=q.lo; bool refine=false; if(lev<nlev){ D est=sup(A,q,Mu,false); D A2=eta.lo-vh.hi; if(A2>0) lw=sup(C(A2),C(lam.hi*whi*ip2.hi),al+be*vl,false); refine=mu*vol.hi*(est-lw)>tol; }
    if(!refine) up=(vol*C(sup(A,q,Mu,true))).hi; else up=-1; }
  else if(lev<nlev) up=-1;     // refine the corner cell down to the last level
  else { I k=C(4)*u[1]*(C(1)-u[1])/(h*h); I H=h*sq(ip2);   // H = cell side in s; what>=k*|x|^2
    I m1=(d==3?C(7)/C(3):C(3))/H, B=C(2)/C(3)*A;       // dyadic shells: mean|x|^-1 <=(7/3)/H (d=3), 3/H (d=2); mean|x|^-2<=7/H^2 (d=3)
    if(T0) up=(vol*B*sq(A*Mu/(C(6)*lam*k))*m1).hi; else if(d<3) up=INFINITY; else up=(vol*(B*sq(C(2)*A*Mu/(C(3)*lam*k))*m1+A*A*T/(C(2)*lam*k)*(C(7)/(H*H)))).hi; }
  if(up<0){ for(int b=0;b<(1<<d);b++){int c[3]; for(int j=0;j<d;j++) c[j]=2*ix[j]+((b>>j)&1); bool ok=true; for(int j=0;j+1<d;j++) if(c[j]>c[j+1]) ok=false; if(ok) rec(c,lev+1);} return; }
  total=total+C(mu)*C(up); cnt++; }
int main(){ int t0; if(scanf("%d %d %lf %d",&d,&t0,&tol,&nlev)!=4) return 1; T0=t0; for(I*x:{&eta,&lam,&al,&be,&zb,&T,&ip2,&vf,&hth}) if(scanf("%lf %lf",&x->lo,&x->hi)!=2) return 1;
  u.resize((1<<nlev)+1); for(auto&x:u) if(scanf("%lf %lf",&x.lo,&x.hi)!=2) return 1; vm.resize(u.size()); for(auto&x:vm) if(scanf("%lf %lf",&x.lo,&x.hi)!=2) return 1; int ix[3]={0,0,0};
  rec(ix,0); printf("%.17g %ld %ld\n",total.hi,cnt,fail); }
