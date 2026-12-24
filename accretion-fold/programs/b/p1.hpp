// PROGRAM B, part 2: Taylor integrator with derivatives.
// independent variable p (scaled momentum flux). State (x,B); (u,th) from p,B,x.
// box q=q0+dq, J=J0+dJ, lam=l0+sQ dq+sJ dJ+e ; |dq|<=rq,|dJ|<=rJ,|e|<=rl. Output G=u(x=1)-J with 1st/2nd derivatives (q,e,J).
#include "sn1.hpp"
const int KT=9;
static int NO=0;
// T: Taylor polynomial in p up to order NO
struct T {
  I c[KT+1];
  T() {
  }
  T(I a) {
    c[0]=a;
  }
  T(double a) {
    c[0]=I(a);
  }
};
static inline T operator+(const T&a,const T&b) {
  T r;
  for(int i=0;i<=NO;i++)r.c[i]=a.c[i]+b.c[i];
  return r;
}
static inline T operator-(const T&a,const T&b) {
  T r;
  for(int i=0;i<=NO;i++)r.c[i]=a.c[i]-b.c[i];
  return r;
}
static inline T operator-(const T&a) {
  T r;
  for(int i=0;i<=NO;i++)r.c[i]=-a.c[i];
  return r;
}
static inline T operator*(const T&a,const T&b) {
  T r;
  for(int i=0;i<=NO;i++) {
    I s=a.c[0]*b.c[i];
    for(int j=1;j<=i;j++)s=s+a.c[j]*b.c[i-j];
    r.c[i]=s;
  }
  return r;
}
static inline T operator*(const I&a,const T&b) {
  T r;
  for(int i=0;i<=NO;i++)r.c[i]=a*b.c[i];
  return r;
}
static inline T sqr(const T&a) {
  T r;
  for(int i=0;i<=NO;i++) {
    I s(0);
    for(int j=0;2*j<i;j++)s=s+a.c[j]*a.c[i-j];
    s=I(2)*s;
    if(i%2==0)s=s+sq(a.c[i/2]);
    r.c[i]=s;
  }
  return r;
}
static inline T recip(const T&a) {
  T r;
  I i0=inv(a.c[0]);
  r.c[0]=i0;
  for(int i=1;i<=NO;i++) {
    I s(0);
    for(int j=1;j<=i;j++)s=s+a.c[j]*r.c[i-j];
    r.c[i]=-(s*i0);
  }
  return r;
}
// Q: Taylor polynomials of a value, two first derivatives (directions i, j) and the mixed second derivative
struct Q {
  T v,i,j,m;
};
// value, d_i, d_j, d_i d_j
static inline Q operator+(const Q&a,const Q&b) {
  return{a.v+b.v,a.i+b.i,a.j+b.j,a.m+b.m};
}
static inline Q operator-(const Q&a,const Q&b) {
  return{a.v-b.v,a.i-b.i,a.j-b.j,a.m-b.m};
}
static inline Q operator*(const Q&a,const Q&b) {
  return{a.v*b.v,a.v*b.i+a.i*b.v,a.v*b.j+a.j*b.v,a.v*b.m+a.m*b.v+a.i*b.j+a.j*b.i};
}
static inline Q operator*(const I&a,const Q&b) {
  return{a*b.v,a*b.i,a*b.j,a*b.m};
}
static inline Q sqr(const Q&a) {
  return{sqr(a.v),I(2)*(a.v*a.i),I(2)*(a.v*a.j),I(2)*(a.v*a.m+a.i*a.j)};
}
static inline Q recip(const Q&a) {
  T r=recip(a.v),r2=sqr(r);
  T k=a.i*a.j;
  return{r,-(a.i*r2),-(a.j*r2),I(2)*(k*(r2*r))-a.m*r2};
}
static inline Q one() {
  return{T(1.),T(0.),T(0.),T(0.)};
}
// p and B of a state
template<class N> static void pB(const N&x,const N&u,const N&t,const N&A,N&p,N&BB) {
  N x2=sqr(x),ix=recip(x),ix2=sqr(ix),t4=sqr(sqr(t)),At=A*t4,gt=K.g*t;
  p=At+(gt*recip(u)+u)*ix2;
  BB=I(.5)*sqr(u)+I(4)*((x2*u)*At)+I(2.5)*gt-ix;
}
// dx/dp and dB/dp; D1 = 1 + 2 x u^2
template<class N> static void PhPs(const N&x,const N&u,const N&t,const N&lam,const N&D1,N&Ph,N&Ps) {
  N x2=sqr(x),x4=sqr(x2),iD=recip(D1);
  Ph=I(-1)*((x4*u)*iD);
  Ps=((lam*x2)-K.be*(x4*(sqr(sqr(t))*sqr(t))))*iD;
}
struct M4 {
  T a,b,c,d,x1,x2,iD;
};
// M^{-1} rows; x-column (p_x,B_x)
// inverse of d(p,B)/d(u,theta) and the column of x-derivatives
static void minv(const T&x,const T&u,const T&t,I A,M4&m) {
  T ix=recip(x),ix2=sqr(ix),iu=recip(u),t2=sqr(t),t3=t2*t,t4=sqr(t2),Ax2=A*sqr(x),gt=K.g*t;
  T pu=ix2*(T(1.)-gt*sqr(iu)),pt=(I(4)*A)*t3+K.g*(ix2*iu),Bu=u+I(4)*(Ax2*t4),Bt=I(16)*(Ax2*(u*t3))+T(I(2.5)*K.g),
      iD=recip(pu*Bt-pt*Bu);
  m.iD=iD;
  m.a=Bt*iD;
  m.b=-(pt*iD);
  m.c=-(Bu*iD);
  m.d=pu*iD;
  m.x1=-(I(2)*((gt*iu+u)*(ix2*ix)));
  m.x2=I(8)*((A*x)*(u*t4))+ix2;
}
struct LV {
  T a,b;
};
struct Dir {
  I l,J;
};
// parameter direction: d lambda, d J
// full jets for a pair; outputs rhs jets and u,t jets
// right-hand sides of the variational equations of first and second order for a pair of parameter directions
static void pairrhs(const T&x,const T&u,const T&t,const M4&m,I lam,I J,const LV&Xi,const LV&Xj,const LV&Y,Dir di,Dir dj,LV&fi,
    LV&fj,LV&fm,Q&uq,Q&tq) {
  Q xq={x,Xi.a,Xj.a,Y.a},Jq={T(J),T(di.J),T(dj.J),T(0.)},lq={T(lam),T(di.l),T(dj.l),T(0.)},Aq=K.al*recip(Jq);
  // first order: (x,B)-part through M^{-1}; explicit J-part in closed form (cancellation done by hand):
  // u_J = 1.5 g A_J th^4/D , th_J = A_J th^4 (4Ax^2th^4+4g th/u-3u)/D ; D=det M, A_J=-A/J
  uq={u,T(0.),T(0.),T(0.)};
  tq={t,T(0.),T(0.),T(0.)};
  Q pp,bb;
  uq.i=m.b*Xi.b-(m.a*m.x1+m.b*m.x2)*Xi.a;
  tq.i=m.d*Xi.b-(m.c*m.x1+m.d*m.x2)*Xi.a;
  uq.j=m.b*Xj.b-(m.a*m.x1+m.b*m.x2)*Xj.a;
  tq.j=m.d*Xj.b-(m.c*m.x1+m.d*m.x2)*Xj.a;
  T r1,r2;
  if(mag(di.J)>0||mag(dj.J)>0) {
    I A=K.al/J,AJ=-(A/J);
    T t4=sqr(sqr(t)),iu=recip(u),b=AJ*(t4*m.iD);
    T uJ=(I(1.5)*K.g)*b,tJ=b*((I(4)*A)*(sqr(x)*t4)+(I(4)*K.g)*(t*iu)-I(3)*u);
    uq.i=uq.i+di.J*uJ;
    tq.i=tq.i+di.J*tJ;
    uq.j=uq.j+dj.J*uJ;
    tq.j=tq.j+dj.J*tJ;
  }
  pB(xq,uq,tq,Aq,pp,bb);
  r1=-pp.m;
  r2=Y.b-bb.m;
  uq.m=m.a*r1+m.b*r2;
  tq.m=m.c*r1+m.d*r2;
  Q D=one()+I(2)*(xq*sqr(uq)),f,g;
  PhPs(xq,uq,tq,lq,D,f,g);
  fi={f.i,g.i};
  fj={f.j,g.j};
  fm={f.m,g.m};
}
static const int NP=5,PI_[NP]={0,0,0,1,1},PJ_[NP]={0,1,2,1,2};
struct LT {
  LV h[2],X[3],P[3],Y[NP];
};
// p-derivatives of x, u, theta
static void base(const T&x,const T&u,const T&t,const M4&m,I lam,T&x1,T&u1,T&t1) {
  T D=T(1.)+I(2)*(x*sqr(u)),f,g;
  PhPs(x,u,t,T(lam),D,f,g);
  x1=f;
  T r1=T(1.)-m.x1*f,r2=g-m.x2*f;
  u1=m.a*r1+m.b*r2;
  t1=m.c*r1+m.d*r2;
}
// NB constants inside T have only c[0] set; higher coefficients default 0 by I()
// all variational equations: fundamental matrix h, first derivatives X (homogeneous part propagated by h, rest P), second derivatives Y
static void allrhs(const T&x,const T&u,const T&t,I lam,I A,I J,const Dir*d,const LT&L,LT&F,bool c2) {
  M4 m;
  minv(x,u,t,A,m);
  Q uq,tq;
  LV z;
  z.a=z.b=T(0.);
  Dir o={I(0),I(0)};
  LV s;
  pairrhs(x,u,t,m,lam,J,L.h[0],L.h[1],z,o,o,F.h[0],F.h[1],s,uq,tq);
  pairrhs(x,u,t,m,lam,J,L.P[0],L.P[1],z,d[0],d[1],F.P[0],F.P[1],s,uq,tq);
  pairrhs(x,u,t,m,lam,J,L.P[2],L.X[2],z,d[2],d[2],F.P[2],F.X[2],s,uq,tq);
  if(!c2)pairrhs(x,u,t,m,lam,J,L.X[0],L.X[1],z,d[0],d[1],F.X[0],F.X[1],s,uq,tq);
  else for(int k=0;k<NP;k++) {
    int i=PI_[k],j=PJ_[k];
    pairrhs(x,u,t,m,lam,J,L.X[i],L.X[j],L.Y[k],d[i],d[j],F.X[i],F.X[j],F.Y[k],uq,tq);
  }
}
// Taylor coefficients up to order ord
static void series(int ord,I p0,I lam,I A,I J,const Dir*d,T&x,T&u,T&t,LT*L,bool c2) {
  (void)p0;
  for(int n=0;n<ord;n++) {
    NO=n;
    M4 m;
    minv(x,u,t,A,m);
    T x1,u1,t1;
    base(x,u,t,m,lam,x1,u1,t1);
    I k=inv(I(n+1.));
    LT F;
    if(L)allrhs(x,u,t,lam,A,J,d,*L,F,c2);
    x.c[n+1]=x1.c[n]*k;
    u.c[n+1]=u1.c[n]*k;
    t.c[n+1]=t1.c[n]*k;
    if(L) {
      auto s=[&](LV&y,const LV&f) {
        y.a.c[n+1]=f.a.c[n]*k;
        y.b.c[n+1]=f.b.c[n]*k;
      };
      for(int j=0;j<2;j++)s(L->h[j],F.h[j]);
      for(int j=0;j<3;j++) {
        s(L->X[j],F.X[j]);
        s(L->P[j],F.P[j]);
      }
      if(c2)for(int j=0;j<NP;j++)s(L->Y[j],F.Y[j]);
    }
  }
}
static I evalT(const T&a,I zc,I h,int m) {
  I s=zc;
  for(int i=m-1;i>=0;i--)s=a.c[i]+h*s;
  return s;
}
static I infl(I a,double f) {
  double m=mid(a),r=rad(a);
  return I(m-r*f-1e-290,m+r*f+1e-290);
}
static I grow(I d,int k) {
  return infl(hull(d,-d*I(.02)),1.15+.1*k);
}
// a set that contains the flow over the step h0 (inclusion test of the first Picard iterate)
static bool apri(I x0,I u0,I t0,I A,I lam,I h0,I&x,I&u,I&t) {
  NO=0;
  M4 m;
  T a,b,c;
  auto f=[&](I x,I u,I t)->bool {
    if(x.lo<=0||u.lo<=0||t.lo<=0)return false;
    BAD=false;
    minv(T(x),T(u),T(t),A,m);
    base(T(x),T(u),T(t),m,lam,a,b,c);
    if(BAD||!(m.a.c[0].hi<0)) {
      BAD=false;
      return false;
    }
    return true;
  };
  if(!f(x0,u0,t0))return false;
  I d[3]={a.c[0],b.c[0],c.c[0]};
  for(int k=0;k<15;k++) {
    I X=x0+h0*grow(d[0],k),U=u0+h0*grow(d[1],k),V=t0+h0*grow(d[2],k);
    if(!f(X,U,V))return false;
    I e1=x0+h0*a.c[0],e2=u0+h0*b.c[0],e3=t0+h0*c.c[0];
    if(in(e1,X)&&in(e2,U)&&in(e3,V)) {
      for(int r=0;r<2;r++) {
        f(e1,e2,e3);
        e1=x0+h0*a.c[0];
        e2=u0+h0*b.c[0];
        e3=t0+h0*c.c[0];
      }
      x=e1;
      u=e2;
      t=e3;
      return true;
    }
    d[0]=hull(d[0],a.c[0]);
    d[1]=hull(d[1],b.c[0]);
    d[2]=hull(d[2],c.c[0]);
  }
  return false;
}
static int cnt(bool c2) {
  return 8+(c2?NP:0);
}
static LV&at(LT&L,int i) {
  return i<2?L.h[i]:i<5?L.X[i-2]:i<8?L.P[i-5]:L.Y[i-8];
}
// the same for the variational equations
static bool apriL(I x,I u,I t,I lam,I A,I J,I h0,const Dir*d,LT&L0,LT&Z,bool c2) {
  NO=0;
  int n=cnt(c2);
  LT F;
  T tx(x),tu(u),tt(t);
  // sequential inclusion: linear part first (h,X,P), then Y given X
  I D[13][2];
  allrhs(tx,tu,tt,lam,A,J,d,L0,F,c2);
  for(int i=0;i<n;i++) {
    D[i][0]=at(F,i).a.c[0];
    D[i][1]=at(F,i).b.c[0];
  }
  for(int k=0;k<25;k++) {
    LT W_;
    for(int i=0;i<n;i++) {
      at(W_,i).a=T(at(L0,i).a.c[0]+h0*grow(D[i][0],k));
      at(W_,i).b=T(at(L0,i).b.c[0]+h0*grow(D[i][1],k));
    }
    allrhs(tx,tu,tt,lam,A,J,d,W_,F,c2);
    bool ok=true;
    LT C;
    for(int i=0;i<n;i++) {
      I a=at(L0,i).a.c[0]+h0*at(F,i).a.c[0],b=at(L0,i).b.c[0]+h0*at(F,i).b.c[0];
      if(!in(a,at(W_,i).a.c[0])||!in(b,at(W_,i).b.c[0]))ok=false;
      at(C,i).a=T(a);
      at(C,i).b=T(b);
    }
    if(ok) {
      allrhs(tx,tu,tt,lam,A,J,d,C,F,c2);
      for(int i=0;i<n;i++) {
        at(Z,i).a=T(at(L0,i).a.c[0]+h0*at(F,i).a.c[0]);
        at(Z,i).b=T(at(L0,i).b.c[0]+h0*at(F,i).b.c[0]);
      }
      return true;
    }
    for(int i=0;i<n;i++) {
      D[i][0]=hull(D[i][0],at(F,i).a.c[0]);
      D[i][1]=hull(D[i][1],at(F,i).b.c[0]);
    }
  }
  return false;
}
struct R2 {
  int st;
  I G,Gc,U[3],UU[NP];
  double xf;
  int n;
  double w,pe;
};
static I BPsi(const S&z,I lam) {
  I x2=sq(z.x),t2=sq(z.t);
  return (lam*x2-K.be*sq(x2)*sq(t2)*t2)*inv(I(1)+I(2)*z.x*sq(z.u));
}
static double n1_=0,n2_=0;
static inline I cap(I a,I b) {
  double l=std::max(a.lo,b.lo),h=std::min(a.hi,b.hi);
  if(!(l<=h)) {
    fprintf(stderr,"EMPTY INTERSECTION\n");
    exit(9);
  }
  return I(l,h);
}
// centred form of the first derivatives F_y e_k and F_par over the box: value at the centre + second derivatives over the box * deviation
// first derivatives in centred form: value at the centre plus second derivatives times deviation
static void centred(I x,I u,I t,I lam,I A,I J,I xc,I uc,I tc,I lc,I Ac,I Jc,I dx,I dB,I dl,I dJ,const Dir*d,LT&L) {
  NO=0;
  M4 m,mc;
  T X(x),U(u),V(t),Xc(xc),Uc(uc),Vc(tc);
  minv(X,U,V,A,m);
  minv(Xc,Uc,Vc,Ac,mc);
  LV z;
  z.a=z.b=T(0.);
  LV e[2]={z,z};
  e[0].a=T(1.);
  e[1].b=T(1.);
  Dir o={I(0),I(0)};
  Dir dk[4]={o,o,{I(1),I(0)},{I(0),I(1)}};
  I dv[4]={dx,dB,dl,dJ};
  Q uq,tq;
  for(int c=0;c<5;c++) {
    LV v=c<2?e[c]:z;
    Dir D=c<2?o:d[c-2];
    LV f0,fj,fm;
    pairrhs(Xc,Uc,Vc,mc,lc,Jc,v,z,z,D,o,f0,fj,fm,uq,tq);
    I a=f0.a.c[0],b=f0.b.c[0];
    for(int k=0;k<4;k++) {
      if(dv[k].lo==0&&dv[k].hi==0)continue;
      LV w=k<2?e[k]:z,fi;
      pairrhs(X,U,V,m,lam,J,v,w,z,D,dk[k],fi,fj,fm,uq,tq);
      a=a+fm.a.c[0]*dv[k];
      b=b+fm.b.c[0]*dv[k];
    }
    LV&q=c<2?L.h[c]:L.P[c-2];
    q.a.c[1]=cap(q.a.c[1],a);
    q.b.c[1]=cap(q.b.c[1],b);
  }
}
// Enclosure of G = u(1) - J with first and second derivatives for one box of (q, lam, J)
static R2 cell(double q0,double rq,double l0,double rl,double J0,double rJ,double sQ,double sJ,double del,double eps,int MX,
    bool c2) {
  R2 R;
  R.st=0;
  R.xf=0;
  R.n=0;
  R.w=0;
  double rr[3]={rq,rl,rJ};
  Dir d[3]={{I(sQ),I(0)},{I(1),I(0)},{I(sJ),I(1)}};
  I Qq=I(q0)+pm(rq),J=I(J0)+pm(rJ),lam=I(l0)+I(sQ)*pm(rq)+I(sJ)*pm(rJ)+pm(rl),A=K.al/J,Ac=K.al/I(J0),lc(l0),s2=isqrt(I(2)),
      dl=del==0?I(0):W(del,del);
  auto ps=[&](I q) {
    return s2*inv(sq(q)*isqrt(q));
  };
  auto Bs=[&](I q) {
    return -(dl*inv(q));
  };
  double u,t,k=(4+std::sqrt(9+7*del))/(1-del)*.85;
  u=std::sqrt(2/q0)/k;
  t=std::pow(mid(ps(I(q0)))/mid(Ac)*.6,.25);
  if(!newt(q0,mid(Ac),mid(ps(I(q0))),mid(Bs(I(q0))),u,t))return R;
  I P0=ps(Qq);
  double pst=P0.hi*(1+1e-15);
  if(rq==0)pst=mid(P0);
  double pc=mid(ps(I(q0)));
  S s0=solve(Qq,P0,Bs(Qq),A,u,t);
  if(!s0.ok) {
    R.xf=q0;
    return R;
  }
  if(rq>0||rJ>0)for(int it=0;it<2;it++) {
    // sharper shock state: mean value form in (q,J)
    S c=solve(I(q0),ps(I(q0)),Bs(I(q0)),Ac,u,t);
    if(!c.ok)return R;
    NO=0;
    M4 m;
    minv(T(Qq),T(s0.u),T(s0.t),A,m);
    I r1=-I(2.5)*P0/Qq-m.x1.c[0],r2=dl/sq(Qq)-m.x2.c[0],us=m.a.c[0]*r1+m.b.c[0]*r2,ts=m.c.c[0]*r1+m.d.c[0]*r2,t4=sq(sq(s0.t)),
        b=-(A/J)*t4*m.iD.c[0];
    I uJ=I(1.5)*K.g*b,tJ=b*(I(4)*A*sq(Qq)*t4+I(4)*K.g*s0.t/s0.u-I(3)*s0.u);
    I nu=c.u+us*pm(rq)+uJ*pm(rJ),nt=c.t+ts*pm(rq)+tJ*pm(rJ);
    s0.u=I(std::max(nu.lo,s0.u.lo),std::min(nu.hi,s0.u.hi));
    s0.t=I(std::max(nt.lo,s0.t.lo),std::min(nt.hi,s0.t.hi));
  }
  // at p=p_s(q): x=q,B=-del/q. d/dq at fixed p: y_q = y_s' - F p_s'   (F=dy/dp); second derivatives from the pair routine
  LV X[3],Y[NP];
  {
    NO=0;
    I dp=-I(2.5)*P0/Qq,ddp=I(8.75)*P0/sq(Qq);
    T x(Qq),u_(s0.u),t_(s0.t);
    I kk=s2/(isqrt(Qq)*s0.u);
    // use u=sqrt2/(k sqrt q): F1 p_s' = (5/2) q^... ; keep the factored form  1-|..| = (k-1)(k-4)/((k^2+4))
    // x_q|_p = 1 - F1 p_s' with F1=-x^4u/(1+2xu^2), p_s'=-(5/2)sqrt2 q^{-7/2}: = 1-5k/(k^2+4) = (k-1)(k-4)/(k^2+4)
    I xq=(kk-I(1))*(kk-I(4))/(sq(kk)+I(4));
    M4 m;
    minv(x,u_,t_,A,m);
    T D=T(1.)+I(2)*(x*sqr(u_)),f,g;
    PhPs(x,u_,t_,T(lam),D,f,g);
    X[0].a=T(xq);
    X[0].b=T(dl/sq(Qq)-g.c[0]*dp);
    X[1].a=X[1].b=X[2].a=X[2].b=T(0.);
    if(c2) {
      // y(p;q)=y_s(q)+int_{ps(q)}^p F(p',y(p';q)) ; y_qq = y_s'' - F ps'' - (dF/dq total along shock) ps' - (F_y y_q) ps'
      // dF along the shock curve: F depends on (p,x,B); directional derivative with p moving: use u,t derivatives directly
      I ddB=-I(2)*dl/(sq(Qq)*Qq);
      // along shock curve: direction (x,p,B)=(1,dp,dl/q^2): r=(dp-p_x, B'-B_x)
      T r1=T(dp)-m.x1,r2=T(dl/sq(Qq))-m.x2;
      T us=m.a*r1+m.b*r2,ts=m.c*r1+m.d*r2;
      auto dirF=[&](const T&dx,const T&du,const T&dt,Dir e,I&o1,I&o2) {
        Q xx={x,dx,T(0.),T(0.)},uu={u_,du,T(0.),T(0.)},tt={t_,dt,T(0.),T(0.)},ll={T(lam),T(e.l),T(0.),T(0.)};
        Q DD=one()+I(2)*(xx*sqr(uu)),f,g;
        PhPs(xx,uu,tt,ll,DD,f,g);
        o1=f.i.c[0];
        o2=g.i.c[0];
      };
      I a1,a2,b1,b2;
      dirF(T(1.),us,ts,d[0],a1,a2);
      LV z,fi,fj,fm;
      z.a=z.b=T(0.);
      Q uq,tq;
      pairrhs(x,u_,t_,m,lam,J,X[0],z,z,d[0],d[1],fi,fj,fm,uq,tq);
      b1=fi.a.c[0];
      b2=fi.b.c[0];
      // F_y y_q + F_lam sQ
      // d[0] contains F_lam*sQ once in dirF and once in fi : y_qq gets both (mixed derivative twice): correct since F_{q}total uses each once
      Y[0].a=T(-f.c[0]*ddp-(a1+b1)*dp);
      Y[0].b=T(ddB-g.c[0]*ddp-(a2+b2)*dp);
      Y[1].a=T(-(fj.a.c[0]*dp));
      Y[1].b=T(-(fj.b.c[0]*dp));
      pairrhs(x,u_,t_,m,lam,J,z,z,z,d[2],d[2],fi,fj,fm,uq,tq);
      Y[2].a=T(-(fi.a.c[0]*dp));
      Y[2].b=T(-(fi.b.c[0]*dp));
      Y[3].a=Y[3].b=Y[4].a=Y[4].b=T(0.);
    }
  }
  I ph[2][2];
  bool cen_=false;
  I cx_,cu_,ct_,dB_;
  auto stepL=[&](I h,I xk,I uk,I tk,I zx,I zu,I zt,int m)->bool {
    LT L,Z;
    for(int j=0;j<2;j++) {
      L.h[j].a=T(j==0?1.:0.);
      L.h[j].b=T(j==1?1.:0.);
    }
    for(int j=0;j<3;j++) {
      L.X[j]=X[j];
      L.P[j].a=L.P[j].b=T(0.);
    }
    if(c2)for(int j=0;j<NP;j++)L.Y[j].a=L.Y[j].b=T(0.);
    if(!apriL(zx,zu,zt,lam,A,J,I(std::min(0.,h.lo),h.hi),d,L,Z,c2))return false;
    T a(xk),b(uk),c(tk);
    if(m>1) {
      series(m-1,I(0),lam,A,J,d,a,b,c,&L,c2);
      if(cen_)centred(xk,uk,tk,lam,A,J,cx_,cu_,ct_,lc,Ac,I(J0),xk-cx_,dB_,lam-lc,pm(rJ),d,L);
    }
    T za(zx),zb(zu),zc(zt);
    series(m,I(0),lam,A,J,d,za,zb,zc,&Z,c2);
    for(int j=0;j<2;j++) {
      ph[0][j]=evalT(L.h[j].a,Z.h[j].a.c[m],h,m);
      ph[1][j]=evalT(L.h[j].b,Z.h[j].b.c[m],h,m);
    }
    auto up=[&](LV&v,const LV&p,const LV&z) {
      I a=v.a.c[0],b=v.b.c[0];
      v.a=T(ph[0][0]*a+ph[0][1]*b+evalT(p.a,z.a.c[m],h,m));
      v.b=T(ph[1][0]*a+ph[1][1]*b+evalT(p.b,z.b.c[m],h,m));
    };
    for(int j=0;j<3;j++)up(X[j],L.P[j],Z.P[j]);
    if(c2)for(int j=0;j<NP;j++)up(Y[j],L.Y[j],Z.Y[j]);
    return true;
  };
  if(rq>0) {
    I w(0,(I(pst)-P0).hi);
    I a,b,c;
    if(!apri(Qq,s0.u,s0.t,A,lam,w,a,b,c)||!stepL(w,Qq,s0.u,s0.t,a,b,c,1)) {
      R.xf=q0;
      return R;
    }
  }
  double xc=q0,Bc=mid(Bs(I(q0))),r1=0,r2=mag(Bs(I(q0))-I(Bc));
  {
    // start error: the exact p_s(q0) against the double pc. The flow is followed over this tiny step in p; on the set
    // (za,zb,zc) that contains it (inclusion test in apri) |x'|<=x^4 u and |B'|<=|lam|x^2+beta x^4 th^6.
    I e=I(pc)-ps(I(q0)),za,zb,zc;
    if(!apri(I(q0),s0.u,s0.t,Ac,lc,hull(I(0),e),za,zb,zc))return R;
    I x4=sq(sq(za)),t2=sq(zc);
    r1=(I(mag(e))*x4*zb).hi;
    r2=(I(r2)+I(mag(e))*(I(mag(lc))*sq(za)+K.be*x4*sq(t2)*t2)).hi;
  }
  auto thin=[&](double p,double pn,double*root)->bool {
    S a=solve(I(xc),I(p),I(Bc),Ac,u,t);
    if(!a.ok)return false;
    u=mid(a.u);
    t=mid(a.t);
    T x(xc),uu(a.u),tt(a.t);
    series(KT-1,I(0),lc,Ac,I(J0),d,x,uu,tt,nullptr,false);
    double h=pn-p;
    if(root) {
      for(int i=0;i<30;i++) {
        double f=0,g=0;
        for(int j=KT-1;j>=0;j--) {
          g=g*h+f;
          f=f*h+mid(x.c[j]);
        }
        double s=(f-1)/g;
        h-=s;
        if(std::fabs(s)<1e-16*p)break;
      }
      pn=p+h;
      *root=pn;
    }
    I H=I(pn)-I(p),h0=I(std::min(0.,H.lo),std::max(0.,H.hi));
    I zx,zu,zt;
    if(!apri(I(xc),a.u,a.t,Ac,lc,h0,zx,zu,zt))return false;
    T A1(zx),A2(zu),A3(zt);
    series(KT,I(0),lc,Ac,I(J0),d,A1,A2,A3,nullptr,false);
    I ex=evalT(x,A1.c[KT],H,KT),eu=evalT(uu,A2.c[KT],H,KT),et=evalT(tt,A3.c[KT],H,KT);
    // B from its own series (better than from u,t): B'=Psi
    NO=0;
    I t4=sq(sq(et));
    I BB=sq(eu)*I(.5)+I(4)*Ac*sq(ex)*eu*t4+I(2.5)*K.g*et-inv(ex);
    double o1=r1,o2=r2;
    xc=mid(ex);
    Bc=mid(BB);
    u=mid(eu);
    t=mid(et);
    n1_=rad(ex);
    n2_=rad(BB);
    (void)o1;
    (void)o2;
    return true;
  };
  if(rq>0) {
    int n=4;
    double p=pc;
    for(int i=1;i<=n;i++) {
      double pn=i==n?pst:pc+(pst-pc)*i/n;
      double xo=xc,Bo=Bc,uo=u,to=t;
      if(!thin(p,pn,nullptr))return R;
      // verified growth of the error: e' = F_y e on the box spanned by both ends of the step and the error (with room R1,R2)
      double H=(I(pn)-I(p)).hi,R1=2*(r1+n1_)+1e-18,R2_=2*(r2+n2_)+1e-18;
      bool ok=false;
      for(int k=0;k<20&&!ok;k++) {
        double mx=2*std::fabs(xc-xo)+R1,mB=2*std::fabs(Bc-Bo)+R2_;
        S z=solve(hull(I(xo),I(xc))+pm(mx),I(p,pn),hull(I(Bo),I(Bc))+pm(mB),Ac,uo,to);
        if(!z.ok)return R;
        NO=0;
        M4 m;
        minv(T(z.x),T(z.u),T(z.t),Ac,m);
        LV z0,e1,e2,h1,h2,s_;
        z0.a=z0.b=T(0.);
        e1=z0;
        e2=z0;
        e1.a=T(1.);
        e2.b=T(1.);
        Q uq,tq;
        Dir o={I(0),I(0)};
        pairrhs(T(z.x),T(z.u),T(z.t),m,lc,I(J0),e1,e2,z0,o,o,h1,h2,s_,uq,tq);
        T f1,f2,f3;
        base(T(z.x),T(z.u),T(z.t),m,lc,f1,f2,f3);
        // room for the centre itself: |F| H <= the margin used above
        I g=lc*sq(z.x)*recip(T(1.)+I(2)*(T(z.x)*sqr(T(z.u)))).c[0];
        (void)g;
        I PsB=f2.c[0];
        (void)PsB;
        LV zz;
        (void)zz;
        double a1=(I(r1)+I(H)*(I(mag(h1.a.c[0]))*I(R1)+I(mag(h2.a.c[0]))*I(R2_))).hi,
            a2=(I(r2)+I(H)*(I(mag(h1.b.c[0]))*I(R1)+I(mag(h2.b.c[0]))*I(R2_))).hi;
        bool room=(I(H)*I(mag(f1.c[0]))).hi<=std::fabs(xc-xo)+mx&&mag(BPsi(z,lc))*H*(1+1e-12)<=std::fabs(Bc-Bo)+mB;
        if(room&&a1<R1&&a2<R2_) {
          r1=(I(a1)+I(n1_)).hi;
          r2=(I(a2)+I(n2_)).hi;
          ok=true;
        }
        else {
          R1=std::max(R1*1.5,a1*1.3);
          R2_=std::max(R2_*1.5,a2*1.3);
        }
      }
      if(!ok)return R;
      p=pn;
    }
  }
  // factors verified in the loop
  double p=pst;
  auto tube=[&](I pI,double&w)->S {
    I x=I(xc)+pm(r1),B=I(Bc)+pm(r2);
    for(int i=0;i<3;i++) {
      x=x+X[i].a.c[0]*pm(rr[i]);
      B=B+X[i].b.c[0]*pm(rr[i]);
    }
    w=rad(x)/mag(x);
    dB_=B-I(Bc);
    return solve(x,pI,B,A,u,t);
  };
  bool last=false;
  while(!last) {
    double w;
    S a=tube(I(p),w);
    R.w=std::max(R.w,w);
    R.xf=xc;
    if(!a.ok)return R;
    NO=0;
    M4 m;
    minv(T(a.x),T(a.u),T(a.t),A,m);
    T f,g,h_;
    base(T(a.x),T(a.u),T(a.t),m,lam,f,g,h_);
    LV z,e1,e2,h1,h2,s;
    z.a=z.b=T(0.);
    e1=z;
    e2=z;
    e1.a=T(1.);
    e2.b=T(1.);
    Q uq,tq;
    Dir o={I(0),I(0)};
    pairrhs(T(a.x),T(a.u),T(a.t),m,lam,J,e1,e2,z,o,o,h1,h2,s,uq,tq);
    double rate=3*std::fabs(mid(f.c[0]))/xc+std::fabs(mid(g.c[0]))/u+std::fabs(mid(h_.c[0]))/t+std::fabs(mid(h1.a.c[0]))+std::fabs(mid(h2.b.c[0]))+.5/p;
    {
      S c=solve(I(xc),I(p),I(Bc),Ac,u,t);
      if(!c.ok)return R;
      cx_=I(xc);
      cu_=c.u;
      ct_=c.t;
      cen_=rq>0||rl>0||rJ>0;
    }
    double h=eps/rate,pn=p+h;
    double xe=xc+mid(f.c[0])*h;
    double root=0;
    if(xe<1.+.0005) {
      last=true;
    }
    I zx,zu,zt;
    double uo=u,to=t;
    (void)uo;
    (void)to;
    double sx=xc,sB=Bc,su=u,st=t;
    if(!thin(p,pn,last?&root:nullptr))return R;
    if(last) {
      pn=root;
    }
    I H=I(pn)-I(p),h0(std::min(0.,H.lo),std::max(0.,H.hi));
    double ux=u,tx=t,nx=xc,nB=Bc;
    xc=sx;
    Bc=sB;
    u=su;
    t=st;
    (void)ux;
    (void)tx;
    if(!apri(a.x,a.u,a.t,A,lam,h0,zx,zu,zt)||!stepL(H,a.x,a.u,a.t,zx,zu,zt,MX))return R;
    xc=nx;
    Bc=nB;
    u=ux;
    t=tx;
    double o1=r1,o2=r2;
    r1=(I(mag(ph[0][0]))*I(o1)+I(mag(ph[0][1]))*I(o2)+I(n1_)).hi;
    r2=(I(mag(ph[1][0]))*I(o1)+I(mag(ph[1][1]))*I(o2)+I(n2_)).hi;
    p=pn;
    if(++R.n>20000)return R;
  }
  // now p=pe with xc~1 ; move every solution of the box to its own p* with x=1
  R.pe=p;
  double w;
  S a=tube(I(p),w);
  if(!a.ok)return R;
  I Lx=a.x-I(1);
  NO=0;
  M4 m;
  minv(T(a.x),T(a.u),T(a.t),A,m);
  T f,g,h_;
  base(T(a.x),T(a.u),T(a.t),m,lam,f,g,h_);
  double we=mag(Lx)/(-f.c[0].hi)*1.3+1e-15*p;
  I zx,zu,zt;
  if(!apri(a.x,a.u,a.t,A,lam,pm(we),zx,zu,zt))return R;
  {
    NO=0;
    M4 m;
    minv(T(zx),T(zu),T(zt),A,m);
    T f;
    base(T(zx),T(zu),T(zt),m,lam,f,g,h_);
    if(!(f.c[0].hi<0)||!((I(we)*(-f.c[0])).lo>mag(Lx)))return R;
  }
  // centre value of u at x=1: first order in (xc-1), radii
  {
    S c=solve(I(xc)+pm(r1),I(p),I(Bc)+pm(r2),Ac,u,t);
    if(!c.ok)return R;
    M4 m;
    minv(T(c.x),T(c.u),T(c.t),Ac,m);
    T f,g,h2;
    base(T(c.x),T(c.u),T(c.t),m,lc,f,g,h2);
    I dpx=(c.x-I(1))/(-f.c[0]);
    double wd=mag(dpx)*1.5+1e-15*p;
    I yx,yu,yt;
    if(!apri(c.x,c.u,c.t,Ac,lc,pm(wd),yx,yu,yt))return R;
    minv(T(yx),T(yu),T(yt),Ac,m);
    base(T(yx),T(yu),T(yt),m,lc,f,g,h2);
    I dd=(c.x-I(1))/(-f.c[0]);
    if(!(mag(dd)<=wd))return R;
    R.Gc=c.u+dd*g.c[0]-I(J0);
  }
  cen_=false;
  if(!stepL(pm(we),a.x,a.u,a.t,zx,zu,zt,1))return R;
  // at p* : x=1 exactly
  {
    T x(I(1)),u_(zu),t_(zt);
    NO=0;
    I up,up1,x1,x2;
    LT L,F;
    for(int j=0;j<3;j++)L.X[j]=X[j];
    if(c2)for(int j=0;j<NP;j++)L.Y[j]=Y[j];
    T sx=x,su=u_,st=t_;
    series(2,I(0),lam,A,J,d,sx,su,st,nullptr,false);
    x1=sx.c[1];
    x2=I(2)*sx.c[2];
    up=su.c[1];
    up1=I(2)*su.c[2];
    I ps_[3],uI[3],uIp[3],xIp[3];
    I ix1=inv(x1);
    // first-order in p series of the X to get their p-derivatives
    for(int i=0;i<3;i++) {
      LV Xs=X[i];
      NO=0;
      M4 m;
      minv(sx,su,st,A,m);
      LV f1,f2,f3,z;
      z.a=z.b=T(0.);
      Q uq,tq;
      pairrhs(sx,su,st,m,lam,J,Xs,z,z,d[i],Dir{I(0),I(0)},f1,f2,f3,uq,tq);
      Xs.a.c[1]=f1.a.c[0];
      Xs.b.c[1]=f1.b.c[0];
      NO=1;
      minv(sx,su,st,A,m);
      pairrhs(sx,su,st,m,lam,J,Xs,z,z,d[i],Dir{I(0),I(0)},f1,f2,f3,uq,tq);
      NO=0;
      uI[i]=uq.i.c[0];
      uIp[i]=uq.i.c[1];
      xIp[i]=Xs.a.c[1];
      ps_[i]=-(X[i].a.c[0]*ix1);
      R.U[i]=uI[i]+up*ps_[i];
    }
    if(c2) {
      M4 m;
      NO=0;
      minv(sx,su,st,A,m);
      for(int k=0;k<NP;k++) {
        int i=PI_[k],j=PJ_[k];
        LV f1,f2,f3;
        Q uq,tq;
        pairrhs(sx,su,st,m,lam,J,X[i],X[j],Y[k],d[i],d[j],f1,f2,f3,uq,tq);
        I pij=-(Y[k].a.c[0]+xIp[i]*ps_[j]+xIp[j]*ps_[i]+x2*ps_[i]*ps_[j])*ix1;
        R.UU[k]=uq.m.c[0]+uIp[i]*ps_[j]+uIp[j]*ps_[i]+up1*ps_[i]*ps_[j]+up*pij;
      }
    }
    R.U[2]=R.U[2]-I(1);
  }
  R.G=R.Gc;
  for(int i=0;i<3;i++)R.G=R.G+R.U[i]*pm(rr[i]);
  R.st=1;
  return R;
}
