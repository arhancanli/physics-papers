// PROGRAM B, part 3: barrier runs (Lemmas B1 to B3 of the paper).
// Barrier runs with (p, entropy s) in x: region {p<=pu, s>=sl} (and p>=pl, s<=su for a band) invariant
// for all lam in [l1,l2], J in [J1,J2], q in [q0-rq,q0+rq]; l2<0 means l2=infinity (pl explicit, no su).
// s = 4A th^3 x^2 u + g(1.5 ln th + ln(x^2 u)) (constant -g ln J dropped);  ds/dt=(lam/x^2-beta th^6)/(u th), t=-x
#include "p1.hpp"
static inline I iln(I a) {
  double l=std::log(a.lo),h=std::log(a.hi);
  return I(l-(std::fabs(l)*4e-16+4e-16),h+(std::fabs(h)*4e-16+4e-16));
}
// libm log, 2 ulp allowed
static I entr(I x,I u,I t,I A) {
  I x2=sq(x);
  return I(4)*A*sq(t)*t*x2*u+K.g*(I(1.5)*iln(t)+iln(x2*u));
}
static double entrd(double x,double A,double u,double t) {
  return 4*A*t*t*t*x*x*u+mid(K.g)*(1.5*std::log(t)+std::log(x*x*u));
}
static void jacS(S&s) {
  I x2=sq(s.x),ix2=inv(x2),t2=sq(s.t),t3=t2*s.t,iu=inv(s.u);
  s.pu=ix2*(I(1)-K.g*s.t*sq(iu));
  s.pt=I(4)*s.A*t3+K.g*ix2*iu;
  s.Bu=I(4)*s.A*t3*x2+K.g*iu;
  s.Bt=I(12)*s.A*t2*x2*s.u+I(1.5)*K.g*inv(s.t);
  s.D=s.pu*s.Bt-s.pt*s.Bu;
}
// all states for boxes of x, p, entropy: Krawczyk operator
static S solveS(I x,I p,I B,I A,double u0,double t0) {
  S s;
  s.x=x;
  s.A=A;
  s.ok=false;
  double u=u0,t=t0,xm=mid(x),Am=mid(A),pm_=mid(p),sm=mid(B),g=mid(K.g);
  bool c=false;
  double a,b,cc,d;
  for(int i=0;i<60;i++) {
    double P,Q,e,f;
    fl(xm,Am,u,t,P,Q,a,b,e,f);
    cc=4*Am*t*t*t*xm*xm+g/u;
    d=12*Am*t*t*xm*xm*u+1.5*g/t;
    double r1=P-pm_,r2=entrd(xm,Am,u,t)-sm,D=a*d-b*cc,du=-(r1*d-b*r2)/D,dt=-(a*r2-cc*r1)/D;
    double st=1;
    while(u+st*du<=.3*u||t+st*dt<=.3*t||u+st*du>2.*u)st*=.5;
    u+=st*du;
    t+=st*dt;
    if(!(u>0&&t>0))return s;
    if(st==1&&std::fabs(du)<1e-12*u&&std::fabs(dt)<1e-12*t) {
      c=true;
      break;
    }
  }
  if(!c)return s;
  {
    double P,Q,e,f;
    fl(xm,Am,u,t,P,Q,a,b,e,f);
    cc=4*Am*t*t*t*xm*xm+g/u;
    d=12*Am*t*t*xm*xm*u+1.5*g/t;
  }
  double D=a*d-b*cc;
  if(!(D<0))return s;
  double y11=d/D,y12=-b/D,y21=-cc/D,y22=a/D;
  I iu(u),it(t),x2=sq(x);
  I F1=A*sq(sq(it))+K.g*it/(x2*iu)+iu/x2-p,F2=entr(x,iu,it,A)-B;
  I n1=-(I(y11)*F1+I(y12)*F2),n2=-(I(y21)*F1+I(y22)*F2);
  double r1=mag(n1)*1.05+1e-15*u,r2=mag(n2)*1.05+1e-15*t;
  for(int k=0;k<12;k++) {
    s.u=iu+pm(r1);
    s.t=it+pm(r2);
    if(s.u.lo<=0||s.t.lo<=0)return s;
    BAD=false;
    jacS(s);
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
      jacS(s);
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
// right-hand side for (p, entropy) and its partial derivatives
static Fv fieldS(const S&s,I lam) {
  Fv f;
  I x2=sq(s.x),ix2=inv(x2),iu=inv(s.u),it=inv(s.t),t2=sq(s.t),t4=sq(t2);
  f.f1=gfun(s.x,s.u);
  f.f2=(lam*ix2-K.be*t4*t2)*iu*it;
  f.f1u=I(2)*ix2/s.x-sq(ix2*iu);
  f.f2u=-f.f2*iu;
  f.f2t=-(lam*ix2+I(5)*K.be*t4*t2)*iu*sq(it);
  f.f2l=ix2*iu*it;
  f.a11=f.f1u*s.m11;
  f.a12=f.f1u*s.m12;
  f.a21=f.f2u*s.m11+f.f2t*s.m21;
  f.a22=f.f2u*s.m12+f.f2t*s.m22;
  return f;
}
struct BR {
  int st;
  double ulo,uhi,xf;
  int n;
  double cone;
};
// st: 1 ok, 2 = no subsonic state left (choked), 0 fail
static I fval(const S&s,I lam) {
  I t2=sq(s.t);
  return (lam/sq(s.x)-K.be*sq(t2)*t2)*inv(s.u)*inv(s.t);
}
// trap: at x1 all flows have p>=p1, s<=s1. On the face s=sm>=s*(x) (entropy of the state p=p1, th=th_eq(x)=(lam/(beta x^2))^(1/6)) with p>=p1 one has th>=th_eq,
// hence no heating: s<=sm=max(s1,sup s*) up to x=1; p is increasing; u(1)<=u(p1+gain,sm,1).
static bool trap(double x1,double p1,double s1,double lam,I A,double J1,double u0,double t0) {
  double sm=s1,thm=1e300;
  if(lam>0)for(int i=0;i<8;i++) {
    I X(1+(x1-1)*i/8,1+(x1-1)*(i+1)/8+1e-15);
    I r=I(lam)/(K.be*sq(X));
    I th(std::pow(r.lo,1./6)*(1-1e-14),std::pow(r.hi,1./6)*(1+1e-14));
    thm=std::min(thm,th.lo);
    I c=I(p1)-A*sq(sq(th));
    if(c.lo<=0)return false;
    I cx=c*sq(X),d=sq(cx)-I(4)*K.g*th;
    if(d.lo<=0)return false;
    I u=I(2)*K.g*th/(cx+isqrt(d));
    I e=entr(X,u,th,A);
    sm=std::max(sm,e.hi);
  }
  double um=0,uu=u0,tt=t0;
  for(int i=0;i<8;i++) {
    I X(1+(x1-1)*i/8,1+(x1-1)*(i+1)/8+1e-15);
    S s=solveS(X,I(p1),I(sm),A,uu,tt);
    if(!s.ok)return false;
    um=std::max(um,s.u.hi);
  }
  if(lam>0&&!((I(1.0001)*sq(I(um))).hi<(K.g*I(thm)).lo))return false;
  // isothermally subsonic: theta increases with s at fixed p
  double g=((I(x1)-I(1))/(sq(sq(I(x1)))*I(um))).lo;
  S e=solveS(I(1),I(p1+g*(1-1e-15)),I(sm),A,uu,tt);
  return e.ok&&e.u.hi<.99*J1;
}
// all states (sub- or supersonic) with p<=p1, s>=s1 at x in X: 0 = none exists (choked), 1 = enclosed in [ua,ub]x[ta,tb] for the face s=s1 (and u>=ua for all s>=s1)
static double thof(double x,double A,double u,double s) {
  double t=1,g=mid(K.g);
  for(int i=0;i<80;i++) {
    double f=entrd(x,A,u,t)-s,d=12*A*t*t*t*x*x*u+1.5*g,dl=-f/d;
    dl=std::max(-1.,std::min(1.,dl));
    t*=std::exp(dl);
    if(std::fabs(dl)<1e-13)break;
  }
  return t;
}
static int near_(I X,double p1,double s1,I A,double&ua,double&ub,double&ta,double&tb) {
  double um=(I(p1)*sq(X)).hi;
  const int N=400;
  double r=std::pow(1e-3,1./N);
  bool any=false;
  // piece u in [u2,u1], u1=um r^i ; th>=th(u1,s1) for s>=s1 ; p>=A th^4+g th/(x^2 u1)+u2/x^2
  double u1=um;
  for(int i=0;i<=N;i++) {
    double u2=i<N?u1*r:0;
    double t=thof(X.lo,A.lo,u1,s1)*(1-1e-10);
    double t2=thof(X.hi,A.hi,u1,s1)*(1-1e-10);
    t=std::min(t,t2);
    if(!(entr(X,I(u1),I(t),A).hi<=s1)) {
      t*=(1-1e-6);
      if(!(entr(X,I(u1),I(t),A).hi<=s1))return -1;
    }
    I p=A*sq(sq(I(t)))+K.g*I(t)/(sq(X)*I(u1))+I(u2)/sq(X);
    if(!(p.lo>p1)) {
      if(!any) {
        ub=u1;
        ta=t;
        any=true;
      }
      ua=u2;
      if(i==N)return -1;
      tb=std::max(thof(X.lo,A.lo,u2,s1),thof(X.hi,A.hi,u2,s1))*(1+1e-9);
      if(!(entr(X,I(u2),I(tb),A).lo>=s1))return -1;
    }
    u1=u2;
  }
  return any?1:0;
}
// one run for the q-interval [q0-rq,q0+rq] and all lam in [l1,l2] (l2 < 0: all lam >= l1)
static BR band(double q0,double rq,double l1,double l2,double J1,double J2,double del,double eps,int NPc=4,double xstart=0,
    double pu0=0,double Bl0=0,bool mono=false) {
  BR R{0,0,0,0,0,0};
  double Dp=0,Ds=0;
  bool open=l2<0;
  I A=K.al/I(J1,J2),L1(l1),L2(open?l1:l2),s2=isqrt(I(2)),dl=del==0?I(0):W(del,del);
  auto ps=[&](I q) {
    return s2*inv(sq(q)*isqrt(q));
  };
  double x,pl,pu,Bl,Bu,u,t,k=(4+std::sqrt(9+7*del))/(1-del)*.85;
  I Lh=I(l1,open?l1:l2);
  double qlo=q0-rq,qhi=q0+rq;
  u=std::sqrt(2/q0)/k;
  t=std::pow(mid(ps(I(q0)))/mid(A)*.6,.25);
  if(!newt(q0,mid(A),mid(ps(I(q0))),-del/q0,u,t))return R;
  if(xstart>0) {
    x=xstart;
    pu=pu0;
    Bl=Bl0;
    pl=0;
    Bu=0;
  }
  else {
    I Q(qlo,qhi),Qm(q0);
    x=qlo;
    I w(0,(I(qhi)-I(qlo)).hi),dps=-I(2.5)*ps(Q)/Q;
    S s=solve(Q,ps(Q),-(dl/Q),A,u,t);
    if(!s.ok)return R;
    // shock state: entropy s_s(q) and its derivative over Q: (u',th') from (p_s'-p_x, B_s'-B_x)
    I x3=sq(Q)*Q,px=-(I(2)/x3)*(K.g*s.t/s.u+s.u),Bx=I(8)*A*Q*s.u*sq(sq(s.t))+inv(sq(Q)),r1=dps-px,r2=dl/sq(Q)-Bx,
        us=s.m11*r1+s.m12*r2,ts=s.m21*r1+s.m22*r2;
    I sx=I(8)*A*sq(s.t)*s.t*Q*s.u+I(2)*K.g/Q,su_=I(4)*A*sq(s.t)*s.t*sq(Q)+K.g/s.u,st_=I(12)*A*sq(s.t)*sq(Q)*s.u+I(1.5)*K.g/s.t,
        dss=sx+su_*us+st_*ts;
    S s0=solve(I(qlo),ps(I(qlo)),-(dl/I(qlo)),A,u,t);
    if(!s0.ok)return R;
    I e0=entr(I(qlo),s0.u,s0.t,A),eQ=entr(Q,s.u,s.t,A);
    I P,BB,g=gfun(Q,s.u),f=fval(s,Lh);
    S z=s;
    bool ok=false,bad=false;
    for(int it=0;it<6&&!ok;it++) {
      double fac=1.2+.4*it;
      P=ps(Q)+w*hull(I(0),g*I(fac));
      BB=eQ+w*hull(-f*I(.2),f*I(fac))+pm(1e-12);
      z=solveS(Q,P,BB,A,u,t);
      if(!z.ok) {
        bad=true;
        break;
      }
      g=gfun(Q,z.u);
      f=fval(z,Lh);
      ok=in(ps(Q)+w*g,P)&&in(eQ+w*f,BB);
    }
    if(bad||!ok) {
      if(!open)return R;
      // first order start for strongly heated flows: all shock states of Q, then one layer
      double p1=ps(I(qlo)).hi,sm=eQ.lo,P1=p1,ua,ub,ta,tb;
      bool k=false;
      for(int it=0;it<8;it++) {
        int c=near_(Q,P1,sm,A,ua,ub,ta,tb);
        if(c!=1)return R;
        I br=L1/sq(Q)-K.be*sq(sq(I(tb)))*sq(I(tb));
        if(!(br.lo>=0))return R;
        double np=(I(p1)+w*I(std::max(gfun(Q,I(ua)).hi,gfun(Q,I(ub)).hi))).hi;
        if(np<=P1) {
          k=true;
          P1=np;
          break;
        }
        P1=np*1.02;
      }
      if(!k)return R;
      pu=P1;
      Bl=sm;
      pl=p1;
      Bu=0;
    }
    else {
      if(mono&&w.hi>0) {
        Fv k=fieldS(z,Lh);
        double h1=w.hi;
        if(!(k.a12.hi<0))return R;
        // variation d/d lam of flows with shock in (qlo,qhi], from their shock to x=qlo
        double p11=std::max(0.,k.a11.hi),p12=-k.a12.lo,p22=std::max(0.,k.a22.hi),b=k.f2l.hi,d1=h1*h1*p12*b*2+1e-300,
            d2=h1*b*2+1e-300;
        bool c=false;
        for(int it=0;it<40&&!c;it++) {
          double e1=h1*(p11*d1+p12*d2)*(1+1e-12)+1e-300,e2=h1*(p22*d2+b)*(1+1e-12)+1e-300;
          if(e1<=d1&&e2<=d2)c=true;
          else {
            d1=std::max(e1,d1)*1.1;
            d2=std::max(e2,d2)*1.1;
          }
        }
        if(!c)return R;
        Dp=d1;
        Ds=d2;
        if(k.a21.hi>0) {
          double cc=(I(k.a21.hi)*I(Dp)/I(k.f2l.lo)).hi;
          R.cone=std::max(R.cone,cc);
          if(!(cc<1))return R;
        }
      }
      I pe=ps(I(qlo))+w*(dps+g),Be=e0+w*(dss+f);
      pu=pe.hi;
      pl=pe.lo;
      Bl=Be.lo;
      Bu=Be.hi;
    }
  }
  double ul=u,tl=t;
  const I c1=I(4)*s2/I(5),c2=s2/I(5);
  auto plx=[&](double x)->double {
    I X(x);
    I r=c1*inv(sq(X)*isqrt(X));
    if(xstart<=0)r=r+c2*inv(sq(I(qhi))*isqrt(I(qhi)));
    return r.lo;
  };
  // p>=4sqrt2/5 x^-5/2 + sqrt2/5 q^-5/2
  int slow=0;
  bool drop=(l1==0&&l2>0&&!mono);
  // drop: corner (pu,sl) abandoned, only {p>=pl, s<=su} kept (upper bound of u)
  while(x>1.) {
    again:R.xf=x;
    if(open)pl=std::min(plx(x),pu);
    S cu;
    if(!drop) {
      cu=solveS(I(x),I(pu),I(Bl),A,u,t);
      if(open&&(!cu.ok||slow>0)) {
        // close to the sonic point: first order steps with the set of all states
        double h=.002*x;
        if(x-h<1)h=x-1;
        double xn=x-h;
        if(h<=0) {
          return R;
        }
        I X(xn,x);
        double ua,ub,ta,tb,D1=0,D2=0,p1=pu,s1=Bl;
        bool ok=false;
        for(int it=0;it<8;it++) {
          int c=near_(X,p1,s1,A,ua,ub,ta,tb);
          if(c<0)return R;
          if(c==0) {
            R.st=2;
            R.ulo=1e300;
            R.uhi=1e300;
            return R;
          }
          I g1=gfun(X,I(ua)),g2=gfun(X,I(ub));
          D1=std::max(g1.hi,g2.hi);
          I br=L1/sq(X)-K.be*sq(sq(I(tb)))*sq(I(tb));
          D2=br.lo>=0?(I(br.lo)/(I(ub)*I(tb))).lo:(I(br.lo)/(I(ua)*I(ta))).lo;
          double np=(I(pu)+I(h)*I(D1)*I(1+1e-12)).hi,ns=D2>=0?Bl:(I(Bl)+I(h)*I(D2)*I(1+1e-12)).lo;
          if(np<=p1&&ns>=s1) {
            ok=true;
            break;
          }
          p1=std::max(p1,np+.1*(np-pu));
          s1=std::min(s1,ns-.1*(Bl-ns));
        }
        if(!ok)return R;
        pu=(I(pu)+I(h)*I(D1)*I(1+1e-12)).hi;
        Bl=(I(Bl)+I(h)*(D2>=0?I(D2)*I(1-1e-12):I(D2)*I(1+1e-12))).lo;
        x=xn;
        slow=slow>0?slow-1:6;
        double q_=thof(x,mid(A),.5*(ua+ub),Bl);
        u=.6*ua+.4*ub;
        t=q_;
        if(++R.n>100000)return R;
        if(x<=1) {
          int c=near_(I(1),pu,Bl,A,ua,ub,ta,tb);
          if(c<0)return R;
          R.st=1;
          R.ulo=ua;
          R.uhi=1e300;
          return R;
        }
        continue;
      }
      if(!cu.ok||(!open&&!mono&&cu.u.hi<.6*J1)) {
        if(open||mono)return R;
        drop=true;
      }
    }
    S cl;
    if(!open) {
      cl=solveS(I(x),I(pl),I(Bu),A,ul,tl);
      if(!cl.ok)return R;
      ul=mid(cl.u);
      tl=mid(cl.t);
    }
    if(drop) {
      cu=cl;
      pu=pl;
      I t6=sq(sq(cl.t))*sq(cl.t),br=L2/sq(I(x))-K.be*t6;
      double pp=pl,ua=ul,ta=tl;
      for(int i=0;i<200&&br.hi>-.02*mag(L2);i++) {
        pp*=1.03;
        S z=solveS(I(x),I(pp),I(Bu),A,ua,ta);
        if(!z.ok)return R;
        ua=mid(z.u);
        ta=mid(z.t);
        t6=sq(sq(z.t))*sq(z.t);
        br=L2/sq(I(x))-K.be*t6;
      }
      if(!(br.hi<0))return R;
      pu=pp;
    }
    u=mid(cu.u);
    t=mid(cu.t);
    if(drop&&cl.u.hi<.5*J1&&trap(x,pl,Bu,l2,A,J1,ul,tl)) {
      R.st=1;
      R.ulo=0;
      R.uhi=.99*J1;
      return R;
    }
    Fv fu=fieldS(cu,L1);
    double rate=mag(fu.f1)/pu+mag(fu.f2)*x+std::fabs(mid(fu.a22))+std::fabs(mid(fu.a11))+2/x;
    double h=eps/rate,xn=x-h;
    if(xn<1+.3*h)xn=1;
    I H=I(x)-I(xn),X(xn,x),h0(0,H.hi),HH=sq(H)*I(.5);
    double umx=drop?0:open?(I(pu)*sq(I(x))/I(1.6)).hi:cl.u.hi;
    if(!((I(2)*I(x)*cu.u*I(umx)*I(1.1)).hi<1)) {
      R.st=0;
      R.xf=-x;
      {
        if(open&&slow==0) {
          slow=6;
          goto again;
        }
        return R;
      }
    }
    // g(u)<=g(u_low)
    if(!open&&!((I(2)*I(x)*sq(cl.u)*I(1.1)).hi<1)) {
      R.xf=-x;
      {
        if(open&&slow==0) {
          slow=6;
          goto again;
        }
        return R;
      }
    }
    // ---- face B=Bl, p in [pl,pu] : lower bound a2 of f at x
    auto faceB=[&](double Bf,I lam,bool low,double ug,double tg,double ptop,double pbot,double&val,I&ur,I&tr,double&pmin)->bool {
      // pieces
      double best=low?1e300:-1e300;
      S prev;
      bool have=false;
      double pprev=0;
      ur=I(1e300,-1e300);
      tr=ur;
      pmin=pbot;
      double uu=ug,tt=tg;
      for(int i=0;i<=NPc;i++) {
        double pi=ptop*std::pow(pbot/ptop,double(i)/NPc);
        if(i==NPc)pi=pbot;
        S s=solveS(I(x),I(pi),I(Bf),A,uu,tt);
        if(!s.ok) {
          if(!open||!low||i==0)return false;
          // remaining p in [pbot,pprev): u<=sqrt((B+1/x)/2) for subsonic states
          I um=I(pprev)*sq(I(x))/I(1.6);
          {
            double ug=um.hi*.8,tg=tt*.8;
            S q_=solveS(I(x),I(pbot),I(Bf),A,ug,tg);
            if(q_.ok&&q_.u.hi<um.hi)um=q_.u;
          }
          I br=lam/sq(I(x))-K.be*sq(sq(prev.t))*sq(prev.t);
          double v=br.lo>0?(br/(um*prev.t)).lo:(br*inv(prev.u)/I(prev.t.lo*.0+1e-9)).lo;
          best=std::min(best,v);
          ur=hull(ur,um);
          pmin=pprev;
          break;
        }
        uu=mid(s.u);
        tt=mid(s.t);
        I f=fval(s,lam);
        best=low?std::min(best,f.lo):std::max(best,f.hi);
        ur=hull(ur,s.u);
        tr=hull(tr,s.t);
        if(have&&pprev!=pi) {
          const S&H_=pprev>pi?prev:s,&L_=pprev>pi?s:prev;
          S m=solveS(I(x),I(std::min(pi,pprev),std::max(pi,pprev)),I(Bf),A,uu,tt);
          bool sg=false;
          if(m.ok) {
            Fv g=fieldS(m,lam);
            sg=(g.a21.lo>=0||g.a21.hi<=0);
          }
          if(!sg) {
            // p up: th up,u down : f between br(th_hi)/u..
            I t6h=sq(sq(H_.t))*sq(H_.t),t6l=sq(sq(L_.t))*sq(L_.t);
            I bh=lam/sq(I(x))-K.be*t6h,bl=lam/sq(I(x))-K.be*t6l;
            // bh at the larger p, bl at the smaller p ; u th decreases, th increases with p
            double v=low?(bh.lo>=0?(I(bh.lo)/(L_.u*H_.t)).lo:(I(bh.lo)/(H_.u*L_.t)).lo):(bl.hi>=0?(I(bl.hi)/(H_.u*L_.t)).hi:(I(bl.hi)/(L_.u*H_.t)).hi);
            best=low?std::min(best,v):std::max(best,v);
          }
        }
        prev=s;
        have=true;
        pprev=pi;
      }
      val=best;
      return true;
    };
    double a2l,a2u=0,pm1,pm2;
    I ur,tr,ur2,tr2;
    if(drop)a2l=0;
    else if(!faceB(Bl,L1,true,u,t,pu,pl,a2l,ur,tr,pm1)) {
      R.st=0;
      {
        if(open&&slow==0) {
          slow=6;
          goto again;
        }
        return R;
      }
    }
    if(!open&&!faceB(Bu,L2,false,ul,tl,pl,pu,a2u,ur2,tr2,pm2)) {
      if(open&&slow==0) {
        slow=6;
        goto again;
      }
      return R;
    }
    double a1u=drop?0:gfun(I(x),I(cu.u.lo)).hi,a1l=open?0:gfun(I(x),I(cl.u.hi)).lo;
    double pl0=pl,pu0_=pu,Bl0_=Bl,Bu0_=Bu;
    // a priori slopes and second order corrections, verified over the step
    double s1u=a1u,s2l=a2l,s1l=a1l,s2u=a2u;
    double b1u=0,b2l=0,b1l=0,b2u=0;
    bool ok=false;
    double M1u=std::fabs(a1u)*.3,M2l=std::fabs(a2l)*.3+1e-9,M1l=std::fabs(a1l)*.3,M2u=std::fabs(a2u)*.3+1e-9;
    // slope margins over the step
    for(int it=0;it<6&&!ok;it++) {
      I S1u(s1u-M1u,s1u+M1u),S2l(s2l-M2l,s2l+M2l),S1l(s1l-M1l,s1l+M1l),S2u(s2u-M2u,s2u+M2u);
      // corner path (pu,Bl)
      S a;
      Fv fa;
      if(!drop) {
        a=solveS(X,I(pu)+h0*S1u,I(Bl)+h0*S2l,A,u,t);
        if(!a.ok) {
          {
            if(open&&slow==0) {
              slow=6;
              goto again;
            }
            return R;
          }
        }
        fa=fieldS(a,L1);
      }
      auto dg=[&](const S&s,const Fv&f,I lam,I s1,I s2,I&d1,I&d2) {
        Fv k=f;
        k.f1=s1;
        k.f2=s2;
        I x=s.x,x2=sq(x),x3=x2*x,iu=inv(s.u),t4=sq(sq(s.t));
        I px=-(I(2)/x3)*(K.g*s.t*iu+s.u),Bx=I(8)*s.A*sq(s.t)*s.t*x*s.u+I(2)*K.g/x;
        (void)t4;
        I r1=s1+px,r2=s2+Bx,ut=s.m11*r1+s.m12*r2,tt=s.m21*r1+s.m22*r2;
        I gx=-(I(4)*iu/(x2*x3)+I(6)*s.u/sq(x2)),fx=-I(2)*lam*iu/(x3*s.t);
        d1=f.f1u*ut-gx;
        d2=f.f2u*ut+f.f2t*tt-fx;
      };
      I d1,d2;
      if(!drop) {
        dg(a,fa,L1,S1u,S2l,d1,d2);
        b1u=d1.hi;
      }
      // face Bl, whole p-range: second derivative of f along sigma-paths, in pieces
      double lo=drop?0:1e300;
      double pb=pl,gu=u,gt=t;
      for(int i=0;i<NPc&&!drop;i++) {
        double ph=pu*std::pow(pb/pu,double(i)/NPc),pq=i+1==NPc?pb:pu*std::pow(pb/pu,(i+1.)/NPc);
        I sl=open?I(0,S1u.hi):hull(S1u,S1l);
        S z=solveS(X,I(pq,ph)+h0*sl,I(Bl)+h0*S2l,A,gu,gt);
        if(!z.ok) {
          if(!open) {
            lo=-1e300;
            break;
          }
          // piece [pq,ph], first order over the whole step: f>=br(th(ph))/u(pq) (br>=0) or br/u(ph) (br<0); u(pq) replaced by u_max if no state at pq
          S y=solveS(X,I(ph)+h0*sl,I(Bl)+h0*S2l,A,gu,gt);
          if(!y.ok) {
            lo=-1e300;
            break;
          }
          gu=mid(y.u);
          gt=mid(y.t);
          I um=(I(ph)+h0*sl)*sq(X)/I(1.6),br=L1/sq(X)-K.be*sq(sq(y.t))*sq(y.t);
          S yl=solveS(X,I(pq)+h0*sl,I(Bl)+h0*S2l,A,gu,gt);
          bool end=!yl.ok;
          if(yl.ok)um=yl.u;
          double v=br.lo>=0?(br/(um*y.t)).lo:(yl.ok?(I(br.lo)/(y.u*yl.t)).lo:-1e300);
          if(v<-1e299) {
            lo=-1e300;
            break;
          }
          if(v<a2l)a2l=v;
          lo=std::min(lo,0.);
          if(end||pq==ph)break;
          continue;
        }
        gu=mid(z.u);
        gt=mid(z.t);
        Fv fz=fieldS(z,L1);
        I e1,e2;
        dg(z,fz,L1,sl,S2l,e1,e2);
        lo=std::min(lo,e2.lo);
        if(pq==ph)break;
      }
      if(lo<-1e299) {
        R.xf=-1000-x;
        {
          if(open&&slow==0) {
            slow=6;
            goto again;
          }
          return R;
        }
      }
      b2l=lo;
      if(!open) {
        S c=solveS(X,I(pl)+h0*S1l,I(Bu)+h0*S2u,A,ul,tl);
        if(!c.ok) {
          if(open&&slow==0) {
            slow=6;
            goto again;
          }
          return R;
        }
        Fv fc=fieldS(c,L2);
        dg(c,fc,L2,S1l,S2u,d1,d2);
        b1l=d1.lo;
        double hi=-1e300;
        auto rec=[&](auto&&self,double p1,double p2,double gu,double gt,int dep)->bool {
          // sup of the second derivative over p in [p1,p2]
          I sl=drop?hull(I(0),S1l):hull(S1u,S1l);
          S z=solveS(X,I(p1,p2)+h0*sl,I(Bu)+h0*S2u,A,gu,gt);
          if(!z.ok) {
            if(dep==0||p1==p2)return false;
            double pm_=std::sqrt(p1*p2);
            S y=solveS(I(x),I(pm_),I(Bu),A,gu,gt);
            if(y.ok) {
              gu=mid(y.u);
              gt=mid(y.t);
            }
            return self(self,p1,pm_,gu,gt,dep-1)&&self(self,pm_,p2,gu,gt,dep-1);
          }
          Fv fz=fieldS(z,L2);
          I e1,e2;
          dg(z,fz,L2,sl,S2u,e1,e2);
          hi=std::max(hi,e2.hi);
          return true;
        };
        {
          double gu=ul,gt=tl;
          for(int i=0;i<NPc;i++) {
            double p1=i?pl*std::pow(pu/pl,double(i)/NPc):pl,p2=i+1<NPc?pl*std::pow(pu/pl,(i+1.)/NPc):pu;
            if(!rec(rec,p1,p2,gu,gt,5)) {
              if(open&&slow==0) {
                slow=6;
                goto again;
              }
              return R;
            }
            if(pl==pu)break;
            S y=solveS(I(x),I(p2),I(Bu),A,gu,gt);
            if(!y.ok) {
              if(open&&slow==0) {
                slow=6;
                goto again;
              }
              return R;
            }
            gu=mid(y.u);
            gt=mid(y.t);
          }
        }
        b2u=hi;
        if(drop) {
          S z=solveS(X,I(pu),I(Bu)+h0*S2u,A,mid(ur2),mid(tr2));
          if(!z.ok) {
            if(open&&slow==0) {
              slow=6;
              goto again;
            }
            return R;
          }
          I br=L2/sq(X)-K.be*sq(sq(z.t))*sq(z.t);
          if(!(br.hi<0)) {
            if(open&&slow==0) {
              slow=6;
              goto again;
            }
            return R;
          }
          b2u=std::max(b2u,0.);
          if(a2u<0&&pu>pl) {
            /* f<=0 above p0 */if(a2u+b2u*H.hi<0&&false) {
              if(open&&slow==0) {
                slow=6;
                goto again;
              }
              return R;
            }
            a2u=std::max(a2u,0.);
          }
        }
      }
      double hh=H.hi;
      ok=std::fabs(b1u)*hh<=M1u&&std::fabs(b2l)*hh+std::fabs(a2l-s2l)<=M2l&&(open||(std::fabs(b1l)*hh<=M1l&&
          std::fabs(b2u)*hh<=M2u));
      if(!ok) {
        M1u=std::max(M1u,std::fabs(b1u)*hh*1.4);
        M2l=std::max(M2l,(std::fabs(b2l)*hh+std::fabs(a2l-s2l))*1.4);
        M1l=std::max(M1l,std::fabs(b1l)*hh*1.4);
        M2u=std::max(M2u,std::fabs(b2u)*hh*1.4);
      }
    }
    if(!ok) {
      R.st=0;
      {
        if(open&&slow==0) {
          slow=6;
          goto again;
        }
        return R;
      }
    }
    if(!drop) {
      pu=(I(pu)+H*I(a1u)+HH*I(b1u)).hi;
      Bl=(I(Bl)+H*I(a2l)+HH*I(b2l)).lo;
    }
    if(!open) {
      pl=(I(pl)+H*I(a1l)+HH*I(b1l)).lo;
      Bu=(I(Bu)+H*I(a2u)+HH*I(b2u)).hi;
    }
    if(mono) {
      // |dp|<=Dp, 0<=ds<=Ds per d lam ; cone kept if a21*Dp<=b on the tube
      Fv f;
      bool any=false;
      double bl_=1e300;
      double P0=std::min(pl0,pl),P1=std::max(pu0_,pu),S0=std::min(Bl0_,Bl),S1=std::max(Bu0_,Bu);
      for(int N=1;N<=16&&!any;N*=2) {
        any=true;
        bl_=1e300;
        for(int i=0;i<N&&any;i++)for(int j=0;j<N&&any;j++) {
          I pp(i?P0*std::pow(P1/P0,double(i)/N)*(1-1e-15):P0,i+1<N?P0*std::pow(P1/P0,(i+1.)/N)*(1+1e-15):P1),
              ss(j?S0+(S1-S0)*j/N-1e-15:S0,j+1<N?S0+(S1-S0)*(j+1)/N+1e-15:S1);
          S z=solveS(X,pp,ss,A,u,t);
          if(!z.ok) {
            any=false;
            break;
          }
          Fv k=fieldS(z,I(l1,l2));
          I br=I(l1,l2)/sq(X)-K.be*sq(sq(z.t))*sq(z.t);
          if(br.hi<=0&&k.a21.hi>0)k.a21=I(k.a21.lo,0);
          if(!(k.a12.hi<0)) {
            any=false;
            break;
          }
          bl_=std::min(bl_,k.f2l.lo);
          if(i+j==0)f=k;
          else {
            f.a11=hull(f.a11,k.a11);
            f.a12=hull(f.a12,k.a12);
            f.a21=hull(f.a21,k.a21);
            f.a22=hull(f.a22,k.a22);
            f.f2l=hull(f.f2l,k.f2l);
          }
        }
        if(any&&f.a21.hi>0&&!((I(f.a21.hi)*I(Dp)*I(1.02)/I(bl_)).hi<1))any=false;
      }
      if(!any) {
        R.xf=-2000-x;
        return R;
      }
      double h1=H.hi,p11=std::max(0.,f.a11.hi),p12=-f.a12.lo,p22=std::max(0.,f.a22.hi),b=f.f2l.hi;
      // growth with nonnegative rates (upper bounds)
      double d1=Dp,d2=Ds;
      for(int k=0;k<40;k++) {
        double e1=(Dp+h1*(p11*d1+p12*d2))*(1+1e-12)+1e-300,e2=(Ds+h1*(p22*d2+b))*(1+1e-12)+1e-300;
        if(e1<=d1&&e2<=d2)break;
        d1=std::max(e1,d1)*(1+1e-6);
        d2=std::max(e2,d2)*(1+1e-6);
        if(k==39)return R;
      }
      double E=f.a22.hi<0?1+h1*f.a22.hi+.5*h1*h1*f.a22.lo*f.a22.lo:1+h1*(d2>0?f.a22.hi:0)*1.0001*(d2/std::max(Ds,1e-300)>1e6?1:1);
      (void)E;
      double n2=f.a22.hi<0?std::min(d2,Ds*std::max(0.,E)*(1+1e-12)+h1*b*(1+1e-12)):d2;
      Dp=d1;
      Ds=std::max(n2,0.);
      double dmax=std::max(d2,Ds);
      (void)dmax;
      if(f.a21.hi>0) {
        double c=(I(f.a21.hi)*I(Dp)/I(f.f2l.lo)).hi;
        R.cone=std::max(R.cone,c);
        if(!(c<1)) {
          R.xf=-3000-x;
          return R;
        }
      }
    }
    x=xn;
    if(++R.n>100000)return R;
  }
  if(!drop) {
    S cu=solveS(I(1),I(pu),I(Bl),A,u,t);
    if(!cu.ok)return R;
    R.ulo=cu.u.lo;
  }
  else R.ulo=0;
  if(!open) {
    S cl=solveS(I(1),I(pl),I(Bu),A,ul,tl);
    if(!cl.ok)return R;
    R.uhi=cl.u.hi;
  }
  else R.uhi=1e300;
  R.st=1;
  return R;
}
