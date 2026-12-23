// Program A, sums over cells in p.  Upper bound of J(z) = integral of the mode bound over {C_p > c_0}, in IEEE doubles, every operation widened outward (compile with -ffp-contract=off, without -ffast-math).
// mode bound: g = beta z+((l-kz)_+)^2/(4k), k=2 sqrt(beta lam w/M), l=2nu-2 sqrt((nu-e)(nu-beta)) (l=e+beta for the operator a); any beta in (0,nu) is allowed, so beta is found in plain arithmetic.
// input per job: nlev, flag (1: operator a), tol; intervals e0 lam nu z1 z2 M0 Mw vol h; then 2^nlev+1 rows with bounds of the one-coordinate functions at the nodes.  Output: J(z1), J(z2), number of cells.
// e <= e0 - sum OL;  M <= 6 (M0 + Mw sum OU);  w >= sum of the smaller of the values at the two end nodes (sin^2 is unimodal on [0,pi]).
#include <cstdio>
#include <cmath>
#include <vector>
#include <algorithm>
using namespace std;typedef double D;struct I{D lo,hi;};static const D E=2.3e-16,DN=1e-300;
static inline D dn(D x){return x-fabs(x)*E-DN;}static inline D up(D x){return x+fabs(x)*E+DN;}
static inline I operator+(I a,I b){return{dn(a.lo+b.lo),up(a.hi+b.hi)};}static inline I operator-(I a,I b){return{dn(a.lo-b.hi),up(a.hi-b.lo)};}
static inline I operator*(I a,I b){D p=a.lo*b.lo,q=a.lo*b.hi,r=a.hi*b.lo,s=a.hi*b.hi;return{dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};}
static inline I inv(I a){return{dn(1/a.hi),up(1/a.lo)};}static inline I sq(I a){return{dn(sqrt(max(0.,a.lo))),up(sqrt(a.hi))};}static inline I C(D x){return{x,x};}
static int nlev,nf;static D tol;static I e0,lam,nu,z1,z2,M0,Mw,vol1,hf;static vector<D> OL,OU,WL,SM,SU,OH;/* SM,SU: lower and upper prefix sums of lower bounds of the mean of omega_j/3 over the fine intervals; OH: upper bound of the function behind OL */static long cnt=0;static I T1,T2;
static D pl(D e,D a,D z,D&bb){ // plain estimate and good beta
 auto F=[&](D b){D k=2*sqrt(b*a),l=nf?e+b:2*nu.lo-2*sqrt(max(0.,(nu.lo-e)*(nu.lo-b)));D t=l-k*z;return b*z+(t>0?t*t/(4*k):0);};
 D lo=log(e*1e-3),hi=log(nf?e*1e3:min(nu.lo*.999,e*1e3));const D gr=.6180339887;D x1=hi-gr*(hi-lo),x2=lo+gr*(hi-lo),f1=F(exp(x1)),f2=F(exp(x2));
 for(int i=0;i<12;i++){if(f1<f2){hi=x2;x2=x1;f2=f1;x1=hi-gr*(hi-lo);f1=F(exp(x1));}else{lo=x1;x1=x2;f1=f2;x2=lo+gr*(hi-lo);f2=F(exp(x2));}}bb=f1<f2?exp(x1):exp(x2);return min(f1,f2);}
static I bound(D e,I k0,D b,I z){ // k0: lower end = 2 sqrt(lam w/M); rigorous value of the closed form at beta=b
 I B=C(b),k=k0*sq(B);k.hi=k.lo;I l=nf?C(e)+B:C(2)*nu-C(2)*sq((nu-C(e))*(nu-B));I t=l-k*z;D th=max(0.,t.hi);I v=B*z+C(th)*C(th)*inv(C(4)*k);return v;}
static I meanb(D emax,D emin,D emean,I k0,D b,I z){ // mean over the cell: (x_+)^2<=x^2, mean x^2=(mean x)^2+Var, Var<=range^2/4 (Popoviciu); l(e) convex: mean l<=chord value at the mean of e; needs x>=0 at emin
 I B=C(b),k=k0*sq(B);k.hi=k.lo;auto L=[&](D e){return nf?C(e)+B:C(2)*nu-C(2)*sq((nu-C(e))*(nu-B));};I l1=L(emax),l0=L(emin);if(!((l0-k*z).lo>=0)||!(emax>emin))return{0,INFINITY};
 I f=(C(emean)-C(emin))*inv(C(emax)-C(emin));I lm=l0+(l1-l0)*C(min(1.,max(0.,f.hi)));I r=(l1-l0)*C(.5);I x=lm-k*z;D xh=x.hi;I sqm=C(xh)*C(xh)+C(r.hi)*C(r.hi);return B*z+sqm*inv(C(4)*k);}
static void rec(int*ix,int lev){int st=1<<(nlev-lev);I ol={0,0},oh={0,0},wl={0,0},om={0,0},oz={0,0};D wh=0,oL2=0;bool sg=true;
 for(int j=0;j<3;j++){int a=ix[j]*st,b=a+st;ol=ol+C(OL[a]);oh=oh+C(OU[b]);D m=max(0.,min(WL[a],WL[b]));wl=wl+C(m);sg=sg&&m<1e-25;wh+=max(WL[a],WL[b]);oL2+=OU[b];om=om+(C(SM[b])-C(SU[a]))*inv(C((D)st));oz=oz+C(OH[b]);}
 D e=(e0-ol).hi;if(e<=0)return;D M=(C(6)*(M0+Mw*(Mw.hi>=0?oh:ol))).hi;if(M<1e-9)M=1e-9;
 I vol=vol1*C((D)st)*C((D)st)*C((D)st);D mu=(ix[0]==ix[1]&&ix[1]==ix[2])?1:((ix[0]==ix[1]||ix[1]==ix[2])?3:6);
 if(sg&&lev<nlev)goto split;
 {D bb;if(!sg){D a=lam.lo*wl.lo/M,g=pl(e,a,z1.lo,bb);
   if(lev<nlev){D e2=e0.lo-oL2,g2=0,b2;if(e2>0){D a2=lam.lo*max(wh,1e-30)/max(1e-9,(6*(M0.lo+Mw.lo*ol.lo)));g2=pl(e2,a2,z1.lo,b2);}if(mu*vol.hi*(g-g2)>tol)goto split;}
   I k0=C(2)*sq(lam*wl*inv(C(M)));D emin=(e0-oz).lo,emean=(e0-om).hi;I b1=bound(e,k0,bb,z1),b2=bound(e,k0,bb,z2),c1=meanb(e,emin,emean,k0,bb,z1),c2=meanb(e,emin,emean,k0,bb,z2);T1=T1+C(mu)*vol*C(min(b1.hi,c1.hi));T2=T2+C(mu)*vol*C(min(b2.hi,c2.hi));cnt++;return;}
  // corner cell: w>=kap |x|^2, x=distance to the zero of w, kap=WL[1]/hf^2 ; mean of 1/|x| over the cube <=1.21/hf (rearrangement) ; drop -kz: g<=beta z+l^2/(4k)
  D a=lam.lo*WL[1]*1.5/M;pl(e,a,z1.lo,bb);I k1=C(2)*sq(lam*C(WL[1])*inv(C(M)))*sq(C(bb));/* k=k1*|x|/hf */ I l=nf?C(e)+C(bb):C(2)*nu-C(2)*sq((nu-C(e))*(nu-C(bb)));
  I s=l*l*inv(C(4)*k1)*C(1.21);T1=T1+C(mu)*vol*(C(bb)*z1+s);T2=T2+C(mu)*vol*(C(bb)*z2+s);cnt++;return;}
 split:for(int b=0;b<8;b++){int c[3];for(int j=0;j<3;j++)c[j]=2*ix[j]+((b>>j)&1);if(c[0]>c[1]||c[1]>c[2])continue;rec(c,lev+1);}}
int main(){while(scanf("%d %d %lf",&nlev,&nf,&tol)==3){cnt=0;T1=T2={0,0};for(I*x:{&e0,&lam,&nu,&z1,&z2,&M0,&Mw,&vol1,&hf})if(scanf("%lf %lf",&x->lo,&x->hi)!=2)return 1;
 int m=(1<<nlev)+1;OL.resize(m);OU.resize(m);WL.resize(m);SM.resize(m);SU.resize(m);OH.resize(m);{I a={0,0};for(int i=0;i<m;i++){D mm;if(scanf("%lf %lf %lf %lf %lf",&OL[i],&OU[i],&WL[i],&OH[i],&mm)!=5)return 1;SM[i]=a.lo;SU[i]=a.hi;a=a+C(mm);}}int ix[3]={0,0,0};rec(ix,0);printf("%.17g %.17g %ld\n",T1.hi,T2.hi,cnt);fflush(stdout);}}
