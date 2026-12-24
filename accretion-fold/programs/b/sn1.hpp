// PROGRAM B, part 1: interval arithmetic, constants, states.
// Written before program A and independent of it. Names: I interval, lam = lambda, th = theta, K = constants
// (g, al = alpha, be = beta, lu = lambda per 10^52 erg/s, Ju = J per solar mass per second), A = alpha/J.
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
struct I {
  double lo,hi;
  I() {
    lo=hi=0;
  }
  I(double a) {
    lo=hi=a;
  }
  I(double a,double b) {
    lo=a;
    hi=b;
  }
};
static inline I W(double a,double b) {
  return I(a-(std::fabs(a)*4.5e-16+1e-290),b+(std::fabs(b)*4.5e-16+1e-290));
}
static inline I operator+(I a,I b) {
  return W(a.lo+b.lo,a.hi+b.hi);
}
static inline I operator-(I a,I b) {
  return W(a.lo-b.hi,a.hi-b.lo);
}
static inline I operator-(I a) {
  return I(-a.hi,-a.lo);
}
static inline I operator*(I a,I b) {
  double p=a.lo*b.lo,q=a.lo*b.hi,r=a.hi*b.lo,s=a.hi*b.hi;
  return W(std::min(std::min(p,q),std::min(r,s)),std::max(std::max(p,q),std::max(r,s)));
}
static bool BAD=false;
static inline I inv(I a) {
  if(!(a.lo>0||a.hi<0)) {
    BAD=true;
    return I(-1e300,1e300);
  }
  return W(1/a.hi,1/a.lo);
}
static inline I operator/(I a,I b) {
  return a*inv(b);
}
static inline I sq(I a) {
  if(a.lo>=0)return W(a.lo*a.lo,a.hi*a.hi);
  if(a.hi<=0)return W(a.hi*a.hi,a.lo*a.lo);
  double m=std::max(-a.lo,a.hi);
  return I(0,W(0,m*m).hi);
}
static inline I isqrt(I a) {
  return W(std::sqrt(a.lo),std::sqrt(a.hi));
}
static inline I hull(I a,I b) {
  return I(std::min(a.lo,b.lo),std::max(a.hi,b.hi));
}
static inline double mid(I a) {
  return .5*(a.lo+a.hi);
}
static inline double rad(I a) {
  double m=mid(a);
  return std::max(a.hi-m,m-a.lo)*(1+1e-15)+1e-300;
}
static inline double mag(I a) {
  return std::max(std::fabs(a.lo),std::fabs(a.hi));
}
static inline bool in(I a,I b) {
  return a.lo>=b.lo&&a.hi<=b.hi;
}
static inline I pm(double r) {
  return I(-r,r);
}
struct Con {
  I g,al,be,lu,Ju;
};
// lu: lam per 1e52 erg/s ; Ju: J per Msun/s
static Con K;
static void constants() {
  // printed cgs numbers as decimal intervals
  auto d=[](double v) {
    return W(v,v);
  };
  I G=d(6.674e-8),Ms=d(1.989e33),M=d(1.4),a=d(7.5657e-15),R=d(8.314e7),AH=d(1.2e-18),BC=d(8.19e-43),rn=d(3e6),rh=d(3e10),
      T0=d(1.1604518e10);
  I v2=G*Ms*M/rn,v=isqrt(v2),T2=sq(T0),T4=sq(T2);
  K.g=R*T0/v2;
  K.al=d(11.)/d(12.)*a*T4/(rh*v2);
  K.be=BC*T4*T2*rn/(v2*v);
  K.lu=AH*d(1e52)/(rn*v2*v);
  I pi=I(3.141592653589793,3.1415926535897936);
  K.Ju=Ms/(I(4)*pi*sq(rn)*rh*v);
}
// state (u,th) from (p,B) at x : Krawczyk; M^{-1} over the box
struct S {
  I x,A,u,t;
  I pu,pt,Bu,Bt,D;
  I m11,m12,m21,m22;
  bool ok;
};
// partial derivatives of (p,B) with respect to (u,theta), determinant D
static void jac(S&s) {
  I x2=sq(s.x),ix2=inv(x2),t2=sq(s.t),t3=t2*s.t,iu=inv(s.u);
  s.pu=ix2*(I(1)-K.g*s.t*sq(iu));
  s.pt=I(4)*s.A*t3+K.g*ix2*iu;
  s.Bu=s.u+I(4)*s.A*x2*t2*t2;
  s.Bt=I(16)*s.A*x2*s.u*t3+I(2.5)*K.g;
  s.D=s.pu*s.Bt-s.pt*s.Bu;
}
// p, B and the partial derivatives in floating point
static void fl(double x,double A,double u,double t,double&p,double&B,double&pu,double&pt,double&Bu,double&Bt) {
  double g=mid(K.g),x2=x*x,t3=t*t*t,t4=t3*t;
  p=A*t4+g*t/(x2*u)+u/x2;
  B=u*u/2+4*A*x2*u*t4+2.5*g*t-1/x;
  pu=(1-g*t/(u*u))/x2;
  pt=4*A*t3+g/(x2*u);
  Bu=u+4*A*x2*t4;
  Bt=16*A*x2*u*t3+2.5*g;
}
// Newton iteration for (u,theta) from (p,B), floating point
static bool newt(double x,double A,double p,double B,double&u,double&t) {
  double P,Q,a,b,c,d;
  for(int i=0;i<60;i++) {
    fl(x,A,u,t,P,Q,a,b,c,d);
    double D=a*d-b*c,du=-((P-p)*d-b*(Q-B))/D,dt=-(a*(Q-B)-c*(P-p))/D;
    double s=1;
    while(u+s*du<=.3*u||t+s*dt<=.3*t||u+s*du>2.*u)s*=.5;
    u+=s*du;
    t+=s*dt;
    if(!(u>0&&t>0))return false;
    if(s==1&&std::fabs(du)<1e-13*u&&std::fabs(dt)<1e-13*t)return true;
  }
  return false;
}
// all states (u,theta) for boxes of x, p, B: Krawczyk operator; D < 0 is checked (subsonic)
static S solve(I x,I p,I B,I A,double u0,double t0) {
  S s;
  s.x=x;
  s.A=A;
  s.ok=false;
  double u=u0,t=t0;
  if(!newt(mid(x),mid(A),mid(p),mid(B),u,t))return s;
  double P,Q,a,b,c,d;
  fl(mid(x),mid(A),u,t,P,Q,a,b,c,d);
  double D=a*d-b*c;
  if(!(D<0))return s;
  double y11=d/D,y12=-b/D,y21=-c/D,y22=a/D;
  I iu(u),it(t),x2=sq(x),t4=sq(sq(it));
  I F1=A*t4+K.g*it/(x2*iu)+iu/x2-p,F2=sq(iu)*I(.5)+I(4)*A*x2*iu*t4+I(2.5)*K.g*it-inv(x)-B;
  I n1=-(I(y11)*F1+I(y12)*F2),n2=-(I(y21)*F1+I(y22)*F2);
  double r1=mag(n1)*1.05+1e-15*u,r2=mag(n2)*1.05+1e-15*t;
  for(int k=0;k<12;k++) {
    s.u=iu+pm(r1);
    s.t=it+pm(r2);
    if(s.u.lo<=0||s.t.lo<=0)return s;
    BAD=false;
    jac(s);
    if(BAD) {
      BAD=false;
      return s;
    }
    I e11=I(1)-(I(y11)*s.pu+I(y12)*s.Bu),e12=-(I(y11)*s.pt+I(y12)*s.Bt),e21=-(I(y21)*s.pu+I(y22)*s.Bu),
        e22=I(1)-(I(y21)*s.pt+I(y22)*s.Bt);
    I k1=n1+e11*pm(r1)+e12*pm(r2),k2=n2+e21*pm(r1)+e22*pm(r2);
    if(mag(k1)<r1&&mag(k2)<r2) {
      s.u=iu+k1;
      s.t=it+k2;
      jac(s);
      if(!(s.D.hi<0))return s;
      I iD=inv(s.D);
      s.m11=s.Bt*iD;
      s.m12=-s.pt*iD;
      s.m21=-s.Bu*iD;
      s.m22=s.pu*iD;
      s.ok=true;
      return s;
    }
    r1=std::max(r1,mag(k1))*1.15;
    r2=std::max(r2,mag(k2))*1.15;
    if(r1>.5*u||r2>.5*t)return s;
  }
  return s;
}
struct Fv {
  I f1,f2;
  I f1u,f2u,f2t,f2l;
  I a11,a12,a21,a22;
};
// F(x,u) = dp/dt
static I gfun(I x,I u) {
  // 1/(x^4u)+2u/x^3 ; decreasing in u for u<1/sqrt(2x)
  auto g=[&](I v) {
    return inv(sq(sq(x))*v)+I(2)*v/(sq(x)*x);
  };
  if((I(2)*x*sq(u)).hi<1) {
    I a=g(I(u.hi)),b=g(I(u.lo));
    return I(a.lo,b.hi);
  }
  return g(u);
}
// right-hand side in t = -x for (p,B) and its partial derivatives
static Fv field(const S&s,I lam) {
  Fv f;
  I x2=sq(s.x),ix2=inv(x2),iu=inv(s.u),t2=sq(s.t),t4=sq(t2),t6=t4*t2;
  f.f1=gfun(s.x,s.u);
  f.f2=(lam*ix2-K.be*t6)*iu;
  f.f1u=I(2)*ix2/s.x-sq(ix2*iu);
  f.f2u=-f.f2*iu;
  f.f2t=-I(6)*K.be*t4*s.t*iu;
  f.f2l=ix2*iu;
  f.a11=f.f1u*s.m11;
  f.a12=f.f1u*s.m12;
  f.a21=f.f2u*s.m11+f.f2t*s.m21;
  f.a22=f.f2u*s.m12+f.f2t*s.m22;
  return f;
}
// second derivative of (p,B) along the flow
// second derivative of (p,B) along the flow
static void second(const S&s,const Fv&f,I lam,I&d1,I&d2) {
  I x=s.x,x2=sq(x),x3=x2*x,iu=inv(s.u),t4=sq(sq(s.t));
  I px=-(I(2)/x3)*(K.g*s.t*iu+s.u),Bx=I(8)*s.A*x*s.u*t4+inv(x2);
  I r1=f.f1+px,r2=f.f2+Bx,ut=s.m11*r1+s.m12*r2,tt=s.m21*r1+s.m22*r2;
  I gx=-(I(4)*iu/(x2*x3)+I(6)*s.u/sq(x2)),fx=-I(2)*lam*iu/x3;
  d1=f.f1u*ut-gx;
  d2=f.f2u*ut+f.f2t*tt-fx;
}
