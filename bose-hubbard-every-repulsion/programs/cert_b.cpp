// Program B, sums over cells in p.  Upper bound of J(z) = integral over {C_p > c_0} of g(p) d^3p/(2 pi)^3 by the midpoint rule with an interval bound of the second derivatives.
// F(p) = beta z + (l-k z)^2/(4k) = beta z + l^2 s/4 - z l/2 + z^2 k/4,  s = 1/k = D sqrt(M/w),  D = 1/(2 sqrt(beta lam)).  F >= 0, and F is at least the mode bound for every beta in (0,nu).
// Mean of F over a cell of side h <= F(centre) + (h^2/24) sum_i sup H_ii + (h^2/16) sum_{i<j} sup |H_ij|, or <= the value with every quantity at its worst corner.  Every operation is widened outward.
#include <cstdio>
#include <cmath>
#include <vector>
#include <algorithm>
using namespace std; typedef double D;
struct I{D a,b;}; static inline I W(D a,D b){return{a-fabs(a)*4e-16-1e-300,b+fabs(b)*4e-16+1e-300};}
static inline I operator+(I x,I y){return W(x.a+y.a,x.b+y.b);} static inline I operator-(I x,I y){return W(x.a-y.b,x.b-y.a);}
static inline I operator*(I x,I y){D p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b;return W(min(min(p,q),min(r,s)),max(max(p,q),max(r,s)));}
static inline I rec(I x){return W(1/x.b,1/x.a);} static inline I rt(I x){return W(sqrt(max(0.,x.a)),sqrt(max(0.,x.b)));} static inline I K(D x){return{x,x};}
static inline I hull(I x,I y){return{min(x.a,y.a),max(x.b,y.b)};}
struct J{I v,g[3],h[6];};                       // h: 00 11 22 01 02 12
static const int A1[6]={0,1,2,0,0,1},A2[6]={0,1,2,1,2,2};
static J add(const J&x,const J&y){J r;r.v=x.v+y.v;for(int i=0;i<3;i++)r.g[i]=x.g[i]+y.g[i];for(int i=0;i<6;i++)r.h[i]=x.h[i]+y.h[i];return r;}
static J scl(I c,const J&x){J r;r.v=c*x.v;for(int i=0;i<3;i++)r.g[i]=c*x.g[i];for(int i=0;i<6;i++)r.h[i]=c*x.h[i];return r;}
static J mul(const J&x,const J&y){J r;r.v=x.v*y.v;for(int i=0;i<3;i++)r.g[i]=x.g[i]*y.v+x.v*y.g[i];for(int i=0;i<6;i++)r.h[i]=x.h[i]*y.v+x.v*y.h[i]+x.g[A1[i]]*y.g[A2[i]]+x.g[A2[i]]*y.g[A1[i]];return r;}
static J fun(const J&x,I f,I f1,I f2){J r;r.v=f;for(int i=0;i<3;i++)r.g[i]=f1*x.g[i];for(int i=0;i<6;i++)r.h[i]=f1*x.h[i]+f2*x.g[A1[i]]*x.g[A2[i]];return r;}
static J root(const J&x){I s=rt(x.v),i=rec(s);return fun(x,s,K(.5)*i,K(-.25)*i*i*i);}
static J inv(const J&x){I i=rec(x.v);return fun(x,i,K(-1)*i*i,K(2)*i*i*i);}
static int n,nf,sc; static D tol; static I e0,lam,nu,z[2],M0,Mw,ff,hf,vol1; static vector<I> s_,c_,xs; static long cnt; static I T[2];
// one-coordinate functions; index i in half steps of the finest grid
static I o_(int i){return (K(1)-c_[i])*rec(K(3)*ff*ff);} static I q_(int i){return sc?xs[i]*xs[i]*rec(K(6)):o_(i);} static I w_(int i){I t=s_[i]*rec(ff);t=t*t;t.a=max(t.a,0.);return t;}
static D plain(D e,D a,D zz,D&bb){auto F=[&](D b){D k=2*sqrt(b*a),l=nf?e+b:2*nu.a-2*sqrt(max(0.,(nu.a-e)*(nu.a-b)));D t=l-k*zz;return b*zz+(t>0?t*t/(4*k):0);};
 D lo=log(e*1e-4),hi=log(nf?e*1e3:min(nu.a*.9999,e*1e3)),bst=1e300;for(int r=0;r<3;r++){D st=(hi-lo)/8,x0=lo;for(int i=0;i<=8;i++){D x=lo+i*st,v=F(exp(x));if(v<bst){bst=v;bb=exp(x);}}x0=log(bb);lo=max(x0-st,log(e*1e-4));hi=min(x0+st,log(nf?e*1e3:min(nu.a*.9999,e*1e3)));}return bst;}
static I lval(I e,I b){return nf?e+b:K(2)*nu-K(2)*rt((nu-e)*(nu-b));}
static void go(int*ix,int len){ // cell [ix,ix+len] in half steps (len even)
 int hl=len/2; I vol=vol1*K(D(len)*len*len/8.); D mu=(ix[0]==ix[1]&&ix[1]==ix[2])?1:((ix[0]==ix[1]||ix[1]==ix[2])?3:6); vol=vol*K(mu); I h=hf*K(len/2.);
 I ol=K(0),oh=K(0),wl=K(0),ql=K(0),qh=K(0),oc=K(0),qc=K(0),wc=K(0); bool sing=true;
 for(int j=0;j<3;j++){int a=ix[j],b=a+len,m=a+hl;ol=ol+o_(a);oh=oh+o_(b);ql=ql+q_(a);qh=qh+q_(b);oc=oc+o_(m);qc=qc+q_(m);wc=wc+w_(m);D mn=min(w_(a).a,w_(b).a);if(mn<1e-24)mn=0;else sing=false;wl=wl+K(mn);}
 D emax=(e0-ol).b; if(emax<=0)return; I Mm=K(6)*(M0+Mw*(Mw.b>=0?qh:ql)); D Mx=Mm.b;
 if(sing){ if(len>2)goto split;
  {D bb;I w1=w_(2);w1=K(w1.a);plain(emax,lam.a*w1.a*1.5/Mx,z[0].a,bb);I b=K(bb),l=lval(K(emax),b);I k1=K(2)*rt(b*lam*w1*rec(K(Mx)));
   for(int t=0;t<2;t++)T[t]=T[t]+vol*(b*z[t]+l*l*rec(K(4)*k1)*K(1.21)); cnt++; return;}}
 {D ec=(e0-oc).b,bb;D Mc=(K(6)*(M0+Mw*qc)).b; D cv=0; bool pos=ec>0; if(pos)cv=plain(ec,lam.a*wc.a/Mc,z[0].a,bb);else plain(emax,lam.a*wl.a/Mx,z[0].a,bb);
  I b=K(bb),sbl=rt(b*lam); D up[2];
  {I k=K(2)*sbl*rt(wl*rec(K(Mx)));I l=lval(K(emax),b);for(int t=0;t<2;t++){I x=l-K(k.a)*z[t];D y=max(0.,x.b);up[t]=(b*z[t]+K(y)*K(y)*rec(K(4)*K(k.a))).b;}}
  // Hessian bound
  D emin=(e0-oh).a; 
  if(wl.a>0){ J e,M,w; e.v=I{emin,emax}; M.v=hull(K(6)*(M0+Mw*ql),K(6)*(M0+Mw*qh)); w.v=K(0); for(int i=0;i<6;i++)e.h[i]=M.h[i]=w.h[i]=K(0);
   for(int j=0;j<3;j++){int a=ix[j],bq=a+len;D sa=min(s_[a].a,s_[bq].a),sb=max(s_[a].b,s_[bq].b);if(c_[a].b>=0&&c_[bq].a<=0)sb=1;I S={max(0.,sa),sb},Cs={c_[bq].a,c_[a].b};
    e.g[j]=K(-1)*S*rec(K(3)*ff);e.h[j]=K(-1)*Cs*rec(K(3)); if(sc){M.g[j]=K(6)*Mw*I{xs[a].a,xs[bq].b}*rec(K(3));M.h[j]=K(2)*Mw;}else{M.g[j]=K(-6)*Mw*e.g[j];M.h[j]=K(-6)*Mw*e.h[j];}
    w.v=w.v+W(S.a*S.a,S.b*S.b)*rec(ff*ff);w.g[j]=K(2)*S*Cs*rec(ff);I S2=W(S.a*S.a,min(1.,S.b*S.b));w.h[j]=K(2)-K(4)*S2;}
   if(M.v.a>0&&w.v.a>0){ J r=root(mul(M,inv(w))); J sJ=scl(rec(K(2)*sbl),r),kJ=scl(K(2)*sbl,inv(r)); J l;
    if(nf){l=e;l.v=e.v+b;}else{I sn=rt(nu-b),y=rt(nu-e.v),iy=rec(y);l=fun(e,K(2)*nu-K(2)*sn*y,sn*iy,K(.5)*sn*iy*iy*iy);}
    J t1=mul(mul(l,l),sJ); 
    // centre value
    I ecI=e0-oc,McI=K(6)*(M0+Mw*qc),lc=lval(ecI,b),kc=K(2)*sbl*rt(wc*rec(McI));
    for(int t=0;t<2;t++){I x=lc-kc*z[t];I Fc=b*z[t]+W(x.a>0?x.a*x.a:0,max(x.a*x.a,x.b*x.b))*rec(K(4)*kc); I zz=z[t]; D ad=0,of=0; for(int i=0;i<6;i++){I H=K(.25)*t1.h[i]-K(.5)*zz*l.h[i]+K(.25)*zz*zz*kJ.h[i]; if(i<3)ad+=H.b;else of+=max(fabs(H.a),fabs(H.b));}
     D add=ad/24*(ad>0?(h*h).b:(h*h).a)+of/16*(h*h).b; add+=fabs(add)*1e-14; D m=(Fc+K(add)).b; if(m<up[t])up[t]=m; }}}
  if(len>2&&(max(up[0],up[1])-0>0)){D ref=pos?max(cv,0.):0; if(vol.b*(max(up[0]-ref,0.))>tol)goto split;}
  for(int t=0;t<2;t++)T[t]=T[t]+vol*K(up[t]); cnt++; return;}
 split:for(int c=0;c<8;c++){int y[3];for(int j=0;j<3;j++)y[j]=ix[j]+((c>>j)&1)*hl;if(y[0]>y[1]||y[1]>y[2])continue;go(y,hl);}
}
int main(){while(scanf("%d %d %d %lf",&n,&nf,&sc,&tol)==4){for(I*x:{&e0,&lam,&nu,&z[0],&z[1],&M0,&Mw,&ff,&hf,&vol1})if(scanf("%lf %lf",&x->a,&x->b)!=2)return 1;
 int m=2*n+1;s_.resize(m);c_.resize(m);xs.resize(m);for(int i=0;i<m;i++)if(scanf("%lf %lf %lf %lf %lf %lf",&s_[i].a,&s_[i].b,&c_[i].a,&c_[i].b,&xs[i].a,&xs[i].b)!=6)return 1;
 cnt=0;T[0]=T[1]=K(0);int ix[3]={0,0,0};go(ix,2*n);printf("%.17g %.17g %ld\n",T[0].b,T[1].b,cnt);fflush(stdout);}}
