// Program B, integrals, written separately from a_form.cpp.  Matrices of the lower-bound form of Section 3 of the paper for two electrons and nK protons.
// Arithmetic: intervals [a,b] widened after every operation; the same templates run in double (mode F: guesses) and in intervals (mode C: certificate, mode E: energy).
// Integrals: condition on u=x1-x2; moments of |u|^p from the one-dimensional identity E|u|^p=E[sgn(r) r^(p+1)]/|mu|, r~N(|mu|,s2).
// 1/r = sum_j w_j exp(-p_j^2 r^2), p_j=exp(H(j+1/2)), all j; the j<J0 are replaced by ONE Gaussian with the same zeroth and second moment.
// usage: b_form F IN OUT THREADS | b_form C IN THREADS | b_form E IN THREADS
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <thread>
#include <atomic>
#include <algorithm>
#include "f012.h"
#ifndef D
#define D 1
#endif
#ifdef __FAST_MATH__
#error "no fast math"
#endif
using std::vector;
static void die(const char*s){printf("RESULT STOP %s\n",s);exit(4);}
struct I{double a,b;I(double x=0):a(x),b(x){}I(double x,double y):a(x),b(y){}};
static const double W=0x1p-51,Z=1e-300;
static inline I wd(double a,double b){return I(a-(std::fabs(a)*W+Z),b+(std::fabs(b)*W+Z));}
static inline I operator+(I x,I y){return wd(x.a+y.a,x.b+y.b);}
static inline I operator-(I x,I y){return wd(x.a-y.b,x.b-y.a);}
static inline I operator-(I x){return I(-x.b,-x.a);}
static inline I operator*(I x,I y){if(x.a>=0&&y.a>=0)return wd(x.a*y.a,x.b*y.b);double p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b;return wd(std::min(std::min(p,q),std::min(r,s)),std::max(std::max(p,q),std::max(r,s)));}
static inline I operator/(I x,I y){if(!(y.a>0))die("division");return wd(x.a/(x.a>=0?y.b:y.a),x.b/(x.b>=0?y.a:y.b));}
static inline I sq(I x){if(x.a>=0)return wd(x.a*x.a,x.b*x.b);if(x.b<=0)return wd(x.b*x.b,x.a*x.a);return I(0,wd(0,std::max(x.a*x.a,x.b*x.b)).b);}
static inline I rt(I x){if(!(x.a>0))die("root");return wd(std::sqrt(x.a),std::sqrt(x.b));}
static inline double sq(double x){return x*x;} static inline double rt(double x){return std::sqrt(x);}
static inline double hi(double x){return x;} static inline double hi(I x){return x.b;} static inline double lo(double x){return x;} static inline double lo(I x){return x.a;}
static inline double ab(double x){return std::fabs(x);} static inline I ab(I x){return x.a>=0?x:x.b<=0?-x:I(0,std::max(-x.a,x.b));}
template<class R>static R rng(double a,double b);template<>double rng<double>(double a,double b){return .5*(a+b);}template<>I rng<I>(double a,double b){return I(a,b);}
// exp: x=k ln2+r, |r|<.35, then (Taylor of degree 10 at r/4)^4; relative error below 5e-15 (rounding of the products and of the reduction), tested against arb
static inline double ex(double x){if(x<-690)return 0;double k=std::floor(x*1.4426950408889634+.5),r=((x-k*0x1.62e42fee00000p-1)-k*0x1.a39ef35793c76p-33)*.25;
 double p=1+r*(1+r*(.5+r*(1/6.+r*(1/24.+r*(1/120.+r*(1/720.+r*(1/5040.+r*(1/40320.+r*(1/362880.+r/3628800.)))))))));p*=p;p*=p;return std::ldexp(p,(int)k);}
static inline double gx(double x){return ex(x);}
static inline I gx(I x){if(x.b>600)die("exp");return I(ex(x.a)*(1-1e-14),ex(x.b)*(1+1e-14)+1e-299);}
static inline void bf(double X,double*F,int n){if(X<36){int i=(int)(16*X+.5);double d=i*.0625-X;const double*T=TB[i];
  for(int m=0;m<n;m++)F[m]=T[m]+d*(T[m+1]+d*(T[m+2]/2+d*(T[m+3]/6+d*(T[m+4]/24+d*(T[m+5]/120+d*(T[m+6]/720+d*T[m+7]/5040))))));}
 else{F[0]=.88622692545275801*std::sqrt(1/X);if(n>1){double e=ex(-X);for(int m=1;m<n;m++)F[m]=((2*m-1)*F[m-1]-e)/(2*X);}}}
static inline void BF(double X,double*F,int n){bf(X<0?0:X,F,n);}
static inline void BF(I X,I*F,int n){double p[3],q[3];bf(X.a<0?0:X.a,p,n);bf(X.b<0?0:X.b,q,n);for(int m=0;m<n;m++)F[m]=I(q[m]*(1-1e-13),p[m]*(1+1e-13));}
// E|u|/sqrt(2/pi), u~N(mu,s2 Id) in R^3; increasing in s2 and in |mu|^2
static inline double s1(double s2,double m2){double X=m2/(2*s2),F;if(X>1e6)return std::sqrt(m2)*1.2533141373155003*(1+1/(2*X));bf(X<0?0:X,&F,1);return std::sqrt(s2)*(ex(-X)+(1+2*X)*F);}
static inline I s1(I s,I m){double l=m.a>0?std::sqrt(m.a)*1.2533141373155:0;if(s.a>0)l=s1(s.a,m.a>0?m.a:0);if(!(s.b>0))die("variance");return I(l*(1-1e-13),s1(s.b,m.b<0?0:m.b)*(1+1e-13));}
template<class R>struct Cst{R c,pi;Cst():c(rng<R>(0x1.9884533d43650p-1,0x1.9884533d43652p-1)),pi(rng<R>(0x1.921fb54442d18p+1,0x1.921fb54442d19p+1)){}};
template<class R>struct St{R m[2][D],c11,c12,c22;};
template<class R>struct U{R mu[D],m2,s2,k0,k1;U(const St<R>&s){m2=R(0);for(int k=0;k<D;k++){mu[k]=s.m[0][k]-s.m[1][k];m2=m2+sq(mu[k]);}k0=s.c11-s.c12;k1=s.c12-s.c22;s2=k0-k1;}};
struct Gs{double a,b,c,s[2][D];vector<double>co;};
static int nK;static double KK[4][D];static int J0,J1;static const double H=.42;
template<class R>struct Pot{int n;vector<R>w,q2;R V0,eps,p1,p2,p3,q2b,q2t;
 // terms w exp(-(q2/2) r^2)
 Pot(double eps0,double beta){Cst<R>C;R h(H),sp=rt(C.pi);auto p=[&](int j){return gx(h*R(j+.5));};auto w_=[&](int j){return R(2)*h*p(j)/sp;};
  n=J1-J0+2;w.resize(n);q2.resize(n);R wl=w_(J0),pl=sq(p(J0)),e1=gx(h)-R(1),e3=gx(R(3)*h)-R(1),e5=gx(R(5)*h)-R(1);w[0]=wl/e1;q2[0]=R(2)*pl*e1/e3;for(int j=J0;j<=J1;j++){w[j-J0+1]=w_(j);q2[j-J0+1]=R(2)*sq(p(j));}
  V0=R(0);for(auto&x:w)V0=V0+x;R M4=wl*sq(pl)/e5;eps=R(1.0001)*R(2)*rt(R(2))*gx(-(sq(C.pi)/(R(2)*h)));
  // r^2 d^2 <= 6 eps^2 + 6 (M4 r^5/2)^2 + 1.5 r^2 tail^2;  r^10<=(5/beta)^5 exp(-5) exp(beta r^2);  r^2 tail^2<=1.02 exp(-p^2 r^2)
  R f=R(8.*nK)/R(eps0),x=R(5)/R(beta);p1=f*R(6)*sq(eps);p2=f*R(1.5)*sq(M4)*sq(sq(x))*x*gx(R(-5));p3=f*R(1.53001);q2b=R(-2*beta);q2t=R(2)*sq(p(J1+1));}};
template<class R>static void cond(const St<R>&s,int e,const double*K,R q2,St<R>*t,R&om){R v=e?s.c22:s.c11,den=R(1)+q2*v,tau=q2/den,d[D],d2(0);for(int k=0;k<D;k++){d[k]=s.m[e][k]-R(K[k]);d2=d2+sq(d[k]);}
 om=gx(-(R(.5)*tau*d2))/(den*rt(den));if(!t)return;t->c12=s.c12/den;if(e){t->c22=s.c22/den;t->c11=s.c11-tau*sq(s.c12);}else{t->c11=s.c11/den;t->c22=s.c22-tau*sq(s.c12);}
 for(int k=0;k<D;k++){t->m[e][k]=R(K[k])+d[k]/den;t->m[1-e][k]=s.m[1-e][k]-tau*s.c12*d[k];}}
template<class R>struct Mo{R S1,S3,S5,v1,v3,iso,mm;Mo(const U<R>&u,bool full){static const Cst<R>C;R X=u.m2/(R(2)*u.s2),sg=rt(u.s2),e=gx(-X),F[3];BF(X,F,full?3:2);S1=C.c*s1(u.s2,u.m2);R i0=C.c*F[0]/sg,i1=C.c*sg*e+u.m2*i0,Dd=C.c*(F[0]-F[1])/sg;
  S3=(u.m2+R(3)*u.s2)*S1+R(2)*u.s2*i1;v1=S1+u.s2*Dd;if(!full)return;R i3=u.m2*S1+R(2)*u.s2*i1;S5=(u.m2+R(5)*u.s2)*S3+R(4)*u.s2*i3;R D2=C.c*(F[2]-F[1])/(sg*u.s2);v3=S3+R(3)*u.s2*v1;iso=u.s2*(S1+u.s2*Dd);mm=S1+R(2)*u.s2*Dd+sq(u.s2)*D2;}};
// (T g)/g = al-2|A(x-s)|^2, given u: a+b.u+d|u|^2 plus noise
template<class R>struct Cq{R a,b[D],d,k[2],v[2][D];};
template<class R>static void cq(const Gs&g,const St<R>&s,const U<R>&u,const R*Cc,Cq<R>&q){R A(g.a),B(g.b),C(g.c),g0=u.k0/u.s2,g1=u.k1/u.s2;q.k[0]=A*g0+B*g1;q.k[1]=B*g0+C*g1;R v2(0);
 for(int k=0;k<D;k++){R x=s.m[0][k]-R(g.s[0][k])-g0*u.mu[k],y=s.m[1][k]-R(g.s[1][k])-g1*u.mu[k];q.v[0][k]=A*x+B*y;q.v[1][k]=B*x+C*y;v2=v2+sq(q.v[0][k])+sq(q.v[1][k]);q.b[k]=R(-4)*(q.k[0]*q.v[0][k]+q.k[1]*q.v[1][k]);}
 R tr=(sq(A)+sq(B))*Cc[0]+R(2)*B*(A+C)*Cc[1]+(sq(B)+sq(C))*Cc[2];q.a=R(3)*(A+C)-R(6)*tr-R(2)*v2;q.d=R(-2)*(sq(q.k[0])+sq(q.k[1]));}
template<class R>static R uq(const Cq<R>&q,const U<R>&u,const Mo<R>&m){R l(0);for(int k=0;k<D;k++)l=l+q.b[k]*u.mu[k];return q.a*m.S1+l*m.v1+q.d*m.S3;}
template<class R>static void ccov(const St<R>&s,const U<R>&u,R*C){C[0]=s.c11-sq(u.k0)/u.s2;C[1]=s.c12-u.k0*u.k1/u.s2;C[2]=s.c22-sq(u.k1)/u.s2;}
template<class R>struct El{R N,B0,B1,B2,He;};
static double CUT=1e-18;   // terms below CUT are not evaluated; their sum is bounded and added
// sum over i of w_i den^-3/2 exp(-hd tau) E|u'|/c, den=1+q2_i v, tau=q2_i/den, u' has variance s2-tau wu^2 and mean mu-tau wu dl; terms with om*w*exp<CUT are left out, sk bounds them (E|u'|<=sqrt3 sigma+|mu'|)
static inline double smx(double s2,double m2,double wu,double v,double d2){return 1.8*std::sqrt(s2)+1.0001*std::sqrt(m2)+1.0001*wu/v*std::sqrt(d2);}
static double inner(const Pot<double>&P,int n,bool same,double ho,double v,double wu,double wu2,double hd,const U<double>&ut,const double*dl,double&,double){double su=0;for(int i=0;i<n;i++){double den=1+P.q2[i]*v,tau=P.q2[i]/den,w=P.w[i]*ex(-hd*tau);if(ho*w<CUT)continue;double tw=tau*wu,m2=0;for(int k=0;k<D;k++)m2+=sq(ut.mu[k]-tw*dl[k]);w*=s1(ut.s2-tau*wu2,m2)/(den*std::sqrt(den));su+=same&&i==n-1?w:2*w;}return su;}
// interval version: one evaluation at the midpoints; g(s2,m2)=E|u| is increasing in both and g(k s2,k m2)=sqrt(k) g, d g/d m2 <= g/(6 s2), hence relative error <= hs/s2+min(hm/m2,1.1 hm/(6 s2)) for half widths hs, hm
static I inner(const Pot<I>&P,int n,bool same,double ho,I v,I wu,I wu2,I hd,const U<I>&ut,const I*dl,double&sk,double d2){double su=0,er=0,smax=0;I rest(0);for(int i=0;i<n;i++){I den=I(1)+P.q2[i]*v,tau=P.q2[i]/den,ar=hd*tau;double am=.5*(ar.a+ar.b),ha=(ar.b-ar.a)*.51,dm=.5*(den.a+den.b),rd=(den.b-den.a)/den.a,wm=.5*(P.w[i].a+P.w[i].b)*ex(-am),two=same&&i==n-1?1:2;
  if(ha<.01&&ho*wm*1.02<CUT){if(smax==0)smax=smx(hi(ut.s2),hi(ut.m2),hi(ab(wu)),lo(v),d2);sk+=2.0001*CUT*smax;continue;}
  I tw=tau*wu,m2(0),s=ut.s2-tau*wu2;for(int k=0;k<D;k++)m2=m2+sq(ut.mu[k]-tw*dl[k]);double sm=.5*(s.a+s.b),hs=.51*(s.b-s.a),mm=.5*(m2.a+m2.b),hm=.51*(m2.b-m2.a);
  if(!(ha<.01&&rd<.01&&sm>0&&hs<.01*sm&&hm<.01*std::max(mm,sm))){I w=P.w[i]*gx(-ar)/(den*rt(den))*s1(s,m2);rest=rest+I(two)*w;continue;}
  double t=two*wm*s1(sm,mm<0?0:mm)/(dm*std::sqrt(dm)),re=1.02*(ha+.8*rd+hs/sm+std::min(mm>0?hm/mm:1.,.2*hm/sm))+3e-13;su+=t;er+=t*re;}
 er=er*1.0001+su*1e-14;return rest+I(su-er*1.0001-1e-300,su+er*1.0001+1e-300);}
template<class R>static El<R> elem(const Gs&g,const Gs&h,const Pot<R>*P){static const Cst<R>C;El<R>o;R A(g.a),B(g.b),G(g.c),p=A+R(h.a),q=B+R(h.b),r=G+R(h.c),det=p*r-sq(q);St<R>s;s.c11=r/(R(2)*det);s.c12=-q/(R(2)*det);s.c22=p/(R(2)*det);R ee(0);
 // product of the two Gaussians: exponent d^T A (A+B)^-1 B d, d=s_g-s_h; mean=s_h+(A+B)^-1 A d
 for(int k=0;k<D;k++){R d0=R(g.s[0][k])-R(h.s[0][k]),d1=R(g.s[1][k])-R(h.s[1][k]);R x=R(h.a)*d0+R(h.b)*d1,y=R(h.b)*d0+R(h.c)*d1;R X=(r*x-q*y)/det,Y=(p*y-q*x)/det;
  R x2=A*d0+B*d1,y2=B*d0+G*d1;s.m[0][k]=R(h.s[0][k])+(r*x2-q*y2)/det;s.m[1][k]=R(h.s[1][k])+(p*y2-q*x2)/det;ee=ee+x2*X+y2*Y;}
 R p32=C.pi*sq(C.pi)/(det*rt(det));if(lo(ee)>550){o.N=rng<R>(0,1e-230*hi(p32));}else o.N=gx(-ee)*p32;
 U<R>u(s);Mo<R>m(u,true);R Cc[3];ccov(s,u,Cc);Cq<R>a,b;cq(g,s,u,Cc,a);cq(h,s,u,Cc,b);
 R tk=R(3)*(R(h.a)+R(h.c)),tq(0);{R M11=sq(R(h.a))+sq(R(h.b)),M12=R(h.b)*(R(h.a)+R(h.c)),M22=sq(R(h.c))+sq(R(h.b));tq=R(3)*(M11*s.c11+R(2)*M12*s.c12+M22*s.c22);for(int k=0;k<D;k++){R x=s.m[0][k]-R(h.s[0][k]),y=s.m[1][k]-R(h.s[1][k]);tq=tq+M11*sq(x)+R(2)*M12*x*y+M22*sq(y);}tk=tk-R(2)*tq;}
 R V(0),vv[2]={s.c11,s.c22},F[1];for(int e=0;e<2;e++)for(int K=0;K<nK;K++){R d2(0);for(int k=0;k<D;k++)d2=d2+sq(s.m[e][k]-R(KK[K][k]));BF(d2/(R(2)*vv[e]),F,1);V=V+C.c*F[0]/rt(vv[e]);}
 {BF(u.m2/(R(2)*u.s2),F,1);o.He=tk-V+C.c*F[0]/rt(u.s2);}if(!P)return o;
 // E|u| q_g q_h
 R Sg[2][2],T1[2][2];{R a1[3]={A,B,G},b1[3]={R(h.a),R(h.b),R(h.c)};T1[0][0]=a1[0]*Cc[0]+a1[1]*Cc[1];T1[0][1]=a1[0]*Cc[1]+a1[1]*Cc[2];T1[1][0]=a1[1]*Cc[0]+a1[2]*Cc[1];T1[1][1]=a1[1]*Cc[1]+a1[2]*Cc[2];for(int i=0;i<2;i++){Sg[i][0]=T1[i][0]*b1[0]+T1[i][1]*b1[1];Sg[i][1]=T1[i][0]*b1[1]+T1[i][1]*b1[2];}}
 R p0=a.a*b.a+R(24)*(sq(Sg[0][0])+sq(Sg[0][1])+sq(Sg[1][0])+sq(Sg[1][1])),l1(0),l3(0),bb(0),ba(0),bc(0),kk(0);
 for(int i=0;i<2;i++)for(int j=0;j<2;j++){kk=kk+a.k[i]*Sg[i][j]*b.k[j];for(int k=0;k<D;k++){p0=p0+R(16)*a.v[i][k]*Sg[i][j]*b.v[j][k];l1=l1+R(16)*u.mu[k]*Sg[i][j]*(a.k[i]*b.v[j][k]+a.v[i][k]*b.k[j]);}}
 for(int k=0;k<D;k++){l1=l1+u.mu[k]*(a.a*b.b[k]+b.a*a.b[k]);l3=l3+u.mu[k]*(a.d*b.b[k]+b.d*a.b[k]);bb=bb+a.b[k]*b.b[k];ba=ba+a.b[k]*u.mu[k];bc=bc+b.b[k]*u.mu[k];}
 R uqq=p0*m.S1+l1*m.v1+(a.a*b.d+b.a*a.d+R(16)*kk)*m.S3+bb*m.iso+ba*bc*m.mm+l3*m.v3+a.d*b.d*m.S5,ug=uq(a,u,m),uh=uq(b,u,m),uV(0),uVq(0),uVV(0),Vt(0),pen(0);
 for(int e=0;e<2;e++)for(int K=0;K<nK;K++){R x,y;cond(s,e,KK[K],P->q2b,(St<R>*)0,x);cond(s,e,KK[K],P->q2t,(St<R>*)0,y);pen=pen+P->p1+P->p2*x+P->p3*y;}
 if(hi(o.N)<1e-34){ // far pair: 0<=Vt<=V0 for each of the 2 nK terms, |q|<=2*3(a+c)-q for each function
  double n=2*nK,v=hi(P->V0)*n*1.0001,S=hi(m.S1),qa=hi(R(6)*(A+G))*S-lo(ug),qb=hi(R(6)*(R(h.a)+R(h.c)))*S-lo(uh);uV=rng<R>(0,v*S);uVq=rng<R>(-v*(qa+qb)*1.0001,v*(qa+qb)*1.0001);uVV=rng<R>(0,v*v*S*1.0001);Vt=rng<R>(0,v);
 }else for(int e=0;e<2;e++)for(int K=0;K<nK;K++)for(int j=0;j<P->n;j++){St<R>t;R om;cond(s,e,KK[K],P->q2[j],&t,om);om=om*P->w[j];Vt=Vt+om;U<R>ut(t);double ho=hi(om);
   {Mo<R>mt(ut,false);R cc[3];ccov(t,ut,cc);Cq<R>x,y;cq(g,t,ut,cc,x);cq(h,t,ut,cc,y);uV=uV+om*mt.S1;uVq=uVq+om*(uq(x,ut,mt)+uq(y,ut,mt));}
   for(int f=e;f<2;f++)for(int L=(f==e?K:0);L<nK;L++){bool same=(f==e&&L==K);R v=f?t.c22:t.c11,wu=f?ut.k1:ut.k0,dl[D],d2(0);for(int k=0;k<D;k++){dl[k]=t.m[f][k]-R(KK[L][k]);d2=d2+sq(dl[k]);}R hd=R(.5)*d2,wu2=sq(wu),su;double sk=0;
    su=inner(*P,same?j+1:P->n,same,ho,v,wu,wu2,hd,ut,dl,sk,hi(d2));
    uVV=uVV+om*(C.c*su)+rng<R>(0,sk);}}
 o.B0=uqq-uVq+uVV+tk+V-R(2)*Vt+pen;o.B1=ug+uh-R(2)*uV+R(1);o.B2=m.S1;return o;}
static Gs sw(const Gs&g){Gs h=g;std::swap(h.a,h.c);for(int k=0;k<D;k++)std::swap(h.s[0][k],h.s[1][k]);return h;}
int main(int c,char**v){if(c<4)return 1;char mode=v[1][0];FILE*f=fopen(v[2],"r");if(!f)return 1;int dim,n,nd;double z,eps0,beta;if(fscanf(f,"%d%d",&dim,&nK)!=2||dim!=D||nK>4)die("dimension");for(int i=0;i<nK;i++)for(int k=0;k<D;k++)if(fscanf(f,"%lf",&KK[i][k])!=1)die("input");
 if(fscanf(f,"%lf%lf%lf%d%d%d%d",&z,&eps0,&beta,&J0,&J1,&n,&nd)!=7)die("input");vector<Gs>g(n),gs;for(auto&h:g){if(fscanf(f,"%lf%lf%lf",&h.a,&h.b,&h.c)!=3)die("input");for(int e=0;e<2;e++)for(int k=0;k<D;k++)if(fscanf(f,"%lf",&h.s[e][k])!=1)die("input");h.co.resize(nd);for(auto&x:h.co)if(fscanf(f,"%lf",&x)!=1||!std::isfinite(x))die("input");if(!(h.a>0&&h.c>0&&h.a*h.c-h.b*h.b>1e-6*h.a*h.c))die("function");}fclose(f);for(auto&h:g)gs.push_back(sw(h));
 int nt=atoi(v[mode=='F'?4:3]);if(mode=='F'){CUT=1e-13;Pot<double>P(eps0,beta);vector<double>M((size_t)5*n*n);std::atomic<int>nx(0);auto w=[&]{for(;;){int i=nx++;if(i>=n)return;for(int j=0;j<=i;j++){El<double>x=elem<double>(g[i],g[j],&P),y=elem<double>(g[i],gs[j],&P);double r[5]={x.N+y.N,x.N*x.B0+y.N*y.B0,x.N*x.B1+y.N*y.B1,x.N*x.B2+y.N*y.B2,x.N*x.He+y.N*y.He};for(int k=0;k<5;k++)M[(size_t)k*n*n+(size_t)i*n+j]=M[(size_t)k*n*n+(size_t)j*n+i]=r[k];}}};
  vector<std::thread>T;for(int i=0;i<nt;i++)T.emplace_back(w);for(auto&t:T)t.join();f=fopen(v[3],"wb");fwrite(M.data(),8,M.size(),f);fclose(f);return 0;}
 I Up(0);for(int i=0;i<nK;i++)for(int j=0;j<i;j++){I s(0);for(int k=0;k<D;k++)s=s+sq(I(KK[i][k])-I(KK[j][k]));Up=Up+I(1)/rt(s);}I lam=I(z)-Up;Pot<I>*P=mode=='C'?new Pot<I>(eps0,beta):0;int nq=mode=='C'?nd*(nd+1)/2:1;
 vector<vector<I>>R(nt,vector<I>(nq+1));std::atomic<int>nx(0);auto w=[&](int id){auto&s=R[id];for(;;){int i=nx++;if(i>=n)return;for(int j=0;j<=i;j++){El<I>x=elem<I>(g[i],g[j],P),y=elem<I>(g[i],gs[j],P);double tw=i==j?1:2;I q=P?x.N*(x.B0-lam*x.B1+sq(lam)*x.B2)+y.N*(y.B0-lam*y.B1+sq(lam)*y.B2):x.N*x.He+y.N*y.He;int t=0;
    if(P)for(int p=0;p<nd;p++)for(int r=0;r<=p;r++,t++)s[t]=s[t]+I(.5*tw)*(I(g[i].co[p])*I(g[j].co[r])+I(g[i].co[r])*I(g[j].co[p]))*q;else{s[0]=s[0]+I(tw)*(I(g[i].co[0])*I(g[j].co[0]))*q;}
    s[nq]=s[nq]+I(tw)*(I(g[i].co[0])*I(g[j].co[0]))*(x.N+y.N);}}};
 vector<std::thread>T;for(int i=0;i<nt;i++)T.emplace_back(w,i);for(auto&t:T)t.join();for(int i=1;i<nt;i++)for(int k=0;k<=nq;k++)R[0][k]=R[0][k]+R[i][k];auto&s=R[0];
 printf("GEO");for(int i=0;i<nK;i++)for(int k=0;k<D;k++)printf(" %.17g",KK[i][k]);printf(" z %.17g eps0 %.17g beta %.17g J %d %d n %d nd %d\nFORM",z,eps0,beta,J0,J1,n,nd);for(auto&x:s)printf(" %.12g %.12g",x.a,x.b);printf("\n");
 if(!P){I e=s[0]/s[1]+Up;printf("RESULT energy quotient in [%.10f,%.10f]\n",e.a-1e-10,e.b+1e-10);return 0;}
 // -form positive definite: interval factorisation L diag(dd) L^T
 auto X=[&](int p,int q){return s[p*(p+1)/2+q];};bool ok=true;vector<vector<I>>L(nd,vector<I>(nd));vector<I>dd(nd);for(int p=0;p<nd&&ok;p++){for(int q=0;q<p;q++){I x=-X(p,q);for(int k=0;k<q;k++)x=x-L[p][k]*L[q][k]*dd[k];L[p][q]=x/dd[q];}I x=-X(p,p);for(int k=0;k<p;k++)x=x-sq(L[p][k])*dd[k];dd[p]=x;ok=x.a>0;}
 printf("RESULT form %s nd %d z %.10f\n",ok?"NEGATIVE":"NOT NEGATIVE",nd,z);}
