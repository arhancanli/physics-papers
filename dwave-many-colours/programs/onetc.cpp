// Theorem 2 (b),(c): for every doping de in [d0,d1] there is exactly ONE temperature Tc at which the d-wave state ends, and Tc/t falls when de grows.
// Units tau = 1. Normal state (d = 0): x = (m-S)/(2T), S = 2(c1+c2), G = c1-c2, a(m,T) = <tanh x>, K(m,T) = <G^2 tanh(x)/x>/(2T). The points (de,Tc) are the curve a = de, K = 2 de/j. On it we need
//  (T1) <G^2 p><p> - <G^2 w><x p> > 0      (K falls with T at fixed doping),  p = 1/cosh^2 x,  w = d/dx (tanh x/x) = (x p - tanh x)/x^2
//  (T2) <p><G^2 (tanh x/x - p)> - <G^2 w><tanh x - x p> > 0       (Tc/t falls with the doping).
// The rectangle of (m,T) is split until each box contains no point of the curve or satisfies (T1) and (T2). Bounds of the integrands over a box, point by point (Lemma 5.4); midpoint rule in k
// with the error bound of Lemma 5.4; double precision, sums row by row, every mean widened by SL. usage: onetc J/t d0 d1 [damage]   damage = 1: the first product of (T1) gets the wrong sign (control)
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;
const double PI=3.14159265358979323846,SL=1e-7; static double pts=0; struct R{double l,u;}; struct H{double t,p,w,u,q,h;}; // tanh x/x, p, w, tanh x/x - p, x p, tanh x - x p
static R mul(R a,R b){double x[4]={a.l*b.l,a.l*b.u,a.u*b.l,a.u*b.u};return{*min_element(x,x+4),*max_element(x,x+4)};}
static H fn(double x){ H r; double y=fabs(x); if(y<1e-2){double z=x*x;r.t=1-z/3+2*z*z/15;r.p=1-z+2*z*z/3;r.w=x*(-2./3+8*z/15);r.u=2*z/3-8*z*z/15;} else {double e=exp(-2*min(y,340.)),th=(1-e)/(1+e);r.t=th/y;r.p=4*e/((1+e)*(1+e));r.u=r.t-r.p;r.w=-r.u/x;} r.q=x*r.p;r.h=x*r.u; return r; }
struct Out{R A,K;double q1,q2;};
static void grid(double T,int&n,vector<double>&c,double&e){ double al=asinh(PI*T/4); n=(int)ceil(21/(2*al))+1; c.resize(n); for(int i=0;i<n;i++)c[i]=cos(PI*(i+.5)/n); e=4*17/(exp(2*n*al)-1)+SL; pts+=.5*n*n; }
static Out box(double ml,double mu,double Tl,double Tu,bool dam){ int n; vector<double> c; double e; Out o; bool z=Tl==0; grid(z?Tu:Tl,n,c,e); double t[14]={0},il=z?0:1/(2*Tl),iu=1/(2*Tu),Kl=0;
  for(int i=0;i<n;i++){ double r[14]={0},kr=0; for(int j=i;j<n;j++){ double S=2*(c[i]+c[j]),G=(c[i]-c[j])*(c[i]-c[j]),w=i==j?1:2,a=ml-S,b=mu-S;
      if(z){ H x=fn(a*iu),y=fn(b*iu); double m0=a>0?a:(b<0?-b:0); r[0]+=w*a*iu*x.t;r[1]+=w*b*iu*y.t;r[3]+=w*fn(m0*iu).p;kr+=w*G*min(x.t,y.t); continue; }
      double xl=a>=0?a*iu:a*il,xu=b>=0?b*il:b*iu,mn=xl>0?xl:(xu<0?-xu:0),xc=(xl+xu)/2,h=(xu-xl)/2; H L=fn(xl),U=fn(xu),M=fn(xc); bool cr=mn==0; double tu=cr?1:max(L.t,U.t),tl=min(L.t,U.t),pu=cr?1:max(L.p,U.p),pl=min(L.p,U.p);
      double cap=mn>1.6?min(.385,1/(mn*mn)):.385,wl=max(M.w-2*h/3,-cap),wu=min(M.w+2*h/3,cap); if(xl>=0)wu=min(wu,0.); if(xu<=0)wl=max(wl,0.);
      double ul=max(max(M.u-1.16*h,tl-pu),0.),uu=min(min(M.u+1.16*h,tu-pl),1.); double v[14]={xl*L.t,xu*U.t,pl,pu,G*pl,G*pu,G*wl,G*wu,max(M.q-h,-.4478),min(M.q+h,.4478),L.h,U.h,G*ul,G*uu}; for(int k=0;k<14;k++)r[k]+=w*v[k];
      kr+=w*G*tu; }
    for(int k=0;k<14;k++)t[k]+=r[k]; Kl+=kr; }
  double N=(double)n*n; for(int k=0;k<14;k+=2){t[k]=t[k]/N-e;t[k+1]=t[k+1]/N+e;} Kl/=N; auto I=[&](int k){return R{t[k],t[k+1]};};
  if(z){ o.A={t[0]-t[3],t[1]+t[3]}; o.K={(Kl-e)*iu,1e300}; o.q1=o.q2=-1; return o; } // |a(T)-a(Tu)| <= <1-tanh|x|> <= <p> at Tu
  o.A=I(0); o.K={0,(Kl+e)*il}; R g=mul(I(4),I(2)); o.q1=(dam?-g.u:g.l)-mul(I(6),I(8)).u; o.q2=mul(I(2),I(12)).l-mul(I(6),I(10)).u; return o; }
static double Klow(double ml,double mu,double Tu){ int n; vector<double> c; double e,K=0; grid(Tu,n,c,e); for(int i=0;i<n;i++){ double kr=0; for(int j=i;j<n;j++){ double S=2*(c[i]+c[j]),G=(c[i]-c[j])*(c[i]-c[j]); kr+=(i==j?1:2)*G*fn(max(fabs(ml-S),fabs(mu-S))/(2*Tu)).t; } K+=kr; } return (K/((double)n*n)-e)/(2*Tu); }
int main(int c,char**v){ double j=atof(v[1]),d0=atof(v[2]),d1=atof(v[3]); bool dam=c>4; struct B{double a,b,s,t;}; vector<B> st{{0,1.6,0,j/(4*d0)+1e-6}}; long ex=0,ok=0,sp=0; double m1=9,m2=9,Tlo=9,Thi=0,tmin=9; char res[300];
  while(!st.empty()){ B b=st.back();st.pop_back(); double lo=Klow(b.a,b.b,b.t); if(lo>2*d1/j){ex++;continue;} Out o=box(b.a,b.b,b.s,b.t,dam); double dl=max(o.A.l,d0),du=min(o.A.u,d1); if(b.s>0)tmin=min(tmin,b.s);
    if(o.A.u<d0||o.A.l>d1||lo>2*du/j||o.K.u<2*dl/j){ex++;continue;} if(b.s>0&&o.q1>0&&o.q2>0){ok++;m1=min(m1,o.q1);m2=min(m2,o.q2);Tlo=min(Tlo,b.s);Thi=max(Thi,b.t);continue;}
    if(max(b.b-b.a,b.t-b.s)<1e-5||++sp>200000||pts>(dam?2e8:2e11)||(b.s==0&&b.t<5e-4)){printf("J/t=%g doping [%g,%g]: not certified, box m %.4f %.4f T %.5f %.5f; %ld excluded %ld certified\n",j,d0,d1,b.a,b.b,b.s,b.t,ex,ok);return 1;}
    double x=(b.a+b.b)/2,y=(b.s+b.t)/2; if((b.t-b.s)*2>(b.b-b.a)*(b.s>0?1:3)){st.push_back({b.a,b.b,y,b.t});st.push_back({b.a,b.b,b.s,y});} else {st.push_back({x,b.b,b.s,b.t});st.push_back({b.a,x,b.s,b.t});} }
  printf("J/t=%g doping [%g,%g]: ONE Tc FOR EACH DOPING, FALLING: CERTIFIED; boxes: %ld excluded %ld certified; (T1) >= %.1e, (T2) >= %.1e; Tc/tau between %.4f and %.4f; smallest T of a grid %.1e; points %.1e\n",j,d0,d1,ex,ok,m1,m2,Tlo,Thi,tmin,pts); }
