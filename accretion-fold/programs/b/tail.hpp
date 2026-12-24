// PROGRAM B, part 4: all shock radii beyond q_m (Lemma B4 of the paper).
// tail: every flow with shock radius q>=qm and lam>=lm satisfies at x=qm: p<=c qm^{-5/2}, s>=s_shock(qm). Conditions checked for eps=A x^{-3/2}/g^4 in [0,eps_m]
#include "bandS.hpp"
// shock state scaled (delta=0): w=sqrt2/k, eps Th^4+Th/w+w=sqrt2, w^2/2+4 eps w Th^4+2.5 Th = 1
static bool shocksc(I e,I&w,I&T_) {
  double E=mid(e),W_=.3,T0=.3;
  for(int i=0;i<200;i++) {
    double f=E*std::pow(T0,4)+T0/W_+W_-std::sqrt(2.),h=W_*W_/2+4*E*W_*std::pow(T0,4)+2.5*T0-1;
    double a=1-T0/(W_*W_),b=4*E*std::pow(T0,3)+1/W_,c=W_+4*E*std::pow(T0,4),d=16*E*W_*std::pow(T0,3)+2.5,D=a*d-b*c;
    double du=-(f*d-b*h)/D,dt=-(a*h-c*f)/D,s=1;
    while(W_+s*du<=.3*W_||T0+s*dt<=.3*T0)s*=.5;
    W_+=s*du;
    T0+=s*dt;
    if(std::fabs(du)+std::fabs(dt)<1e-15)break;
  }
  double a=1-T0/(W_*W_),b=4*E*std::pow(T0,3)+1/W_,c=W_+4*E*std::pow(T0,4),d=16*E*W_*std::pow(T0,3)+2.5,D=a*d-b*c;
  if(!(D<0))return false;
  double y11=d/D,y12=-b/D,y21=-c/D,y22=a/D;
  I iw(W_),it(T0),t4=sq(sq(it)),F1=e*t4+it/iw+iw-isqrt(I(2)),F2=sq(iw)*I(.5)+I(4)*e*iw*t4+I(2.5)*it-I(1);
  I n1=-(I(y11)*F1+I(y12)*F2),n2=-(I(y21)*F1+I(y22)*F2);
  double r1=mag(n1)*1.1+1e-15,r2=mag(n2)*1.1+1e-15;
  for(int k=0;k<15;k++) {
    w=iw+pm(r1);
    T_=it+pm(r2);
    if(w.lo<=0||T_.lo<=0)return false;
    I t3=sq(T_)*T_,A=I(1)-T_/sq(w),B=I(4)*e*t3+inv(w),C=w+I(4)*e*sq(sq(T_)),Dd=I(16)*e*w*t3+I(2.5);
    I k1=n1+(I(1)-(I(y11)*A+I(y12)*C))*pm(r1)-(I(y11)*B+I(y12)*Dd)*pm(r2),
        k2=n2-(I(y21)*A+I(y22)*C)*pm(r1)+(I(1)-(I(y21)*B+I(y22)*Dd))*pm(r2);
    if(mag(k1)<r1&&mag(k2)<r2) {
      w=iw+k1;
      T_=it+k2;
      return true;
    }
    r1=std::max(r1,mag(k1))*1.2;
    r2=std::max(r2,mag(k2))*1.2;
  }
  return false;
}
static I sig(I e,I w,I T_) {
  return I(4)*e*w*sq(T_)*T_+I(1.5)*iln(T_)+iln(w);
}
static double Tof(double e,double w,double s) {
  double t=.3;
  for(int i=0;i<100;i++) {
    double f=4*e*w*t*t*t+1.5*std::log(t)+std::log(w)-s,d=12*e*w*t*t*t+1.5,dl=std::max(-1.,std::min(1.,-f/d));
    t*=std::exp(dl);
    if(std::fabs(dl)<1e-14)break;
  }
  return t;
}
struct TL {
  bool ok;
  double c,need;
};
// returns the smallest needed lam*sqrt(x) (with bracket loss included) for the barrier s>=s_shock(x), p<=c x^{-5/2}
static TL tail(double J1,double J2,double qm,double lm,double c) {
  TL R{false,c,0};
  I A=K.al/I(J1,J2);
  I g2=sq(K.g),g4=sq(g2);
  double em=(A/(g4*I(qm)*isqrt(I(qm)))).hi;
  const int N=600;
  double e2=em;
  for(int i=0;i<=N;i++) {
    double e1=i<N?e2*.96:0;
    I e(e1,e2);
    I w,T_;
    if(!shocksc(e,w,T_))return R;
    I s=sig(e,w,T_);
    // d sigma/d eps along the shock curve: solve linear system for (w',T')
    I t2=sq(T_),t3=t2*T_,t4=sq(t2),a=I(1)-T_/sq(w),b=I(4)*e*t3+inv(w),cc=w+I(4)*e*t4,d=I(16)*e*w*t3+I(2.5),D=a*d-b*cc,r1=-t4,
        r2=-I(4)*w*t4;
    if(!(D.hi<0))return R;
    I wp=(r1*d-b*r2)/D,Tp=(a*r2-cc*r1)/D;
    I ds=I(4)*w*t3+(I(4)*e*t3+inv(w))*wp+(I(12)*e*w*t2+I(1.5)/T_)*Tp;
    // d(s/g)/d eps ; needed: d(s/g)/dt = 1.5 eps ds/x
    // states with p^<=c and s>=s.lo : enclose w; need 2.5c >= 1/w+2w on them, and heating f_scaled=lam sqrt(x)(1-loss)/(wT x) >= 1.5 eps ds / x
    double lossq=0;
    double wmax=c,r=std::pow(1e-3,1./300),w1=wmax,sup=0;
    bool any=false;
    for(int j=0;j<=300;j++) {
      double w2=j<300?w1*r:0;
      double T1=Tof(e1,w1,s.lo)*(1-1e-10);
      T1=std::min(T1,Tof(e2,w1,s.lo)*(1-1e-10));
      if(!(sig(e,I(w1),I(T1)).hi<=s.lo))return R;
      I p=I(e1)*sq(sq(I(T1)))+I(T1)/I(w1)+I(w2);
      if(!(p.lo>c)) {
        if(w2<=0)return R;
        any=true;
        I W_(w2,w1);
        if(!((inv(W_)+I(2)*W_).hi<=2.5*c)&&!(std::max((inv(I(w1))+I(2)*I(w1)).hi,(inv(I(w2))+I(2)*I(w2)).hi)<=2.5*c))return R;
        double T2=std::max(Tof(e1,w2,s.hi),Tof(e2,w2,s.hi))*(1+1e-9);
        sup=std::max(sup,(I(w1)*I(T2)).hi);
      }
      w1=w2;
      if(w1==0)break;
    }
    if(!any)return R;
    (void)lossq;
    // bracket: lam/x^2-beta th^6, th=T/(g x): beta T^6/(g^6 x^6) ; T^4<=c/eps -> th^4<=c x^{-5/2}/A : th^6 x^2<=(c/A)^{1.5} x^{-7/4}
    double loss=(K.be*(I(c)/I(A.lo))*isqrt(I(c)/I(A.lo))/(I(qm)*isqrt(I(qm)*isqrt(I(1)))*I(1))).hi;
    // <= beta (c/A)^1.5 qm^{-3/2} (weaker than -7/4)
    double need=(I(1.5)*I(0,e2)*I(std::max(0.,ds.hi))*I(sup)).hi;
    double have=((I(lm)-I(loss))*isqrt(I(qm))).lo;
    R.need=std::max(R.need,need);
    if(!(have>need))return R;
    e2=e1;
    if(e2==0)break;
  }
  R.ok=true;
  return R;
}
