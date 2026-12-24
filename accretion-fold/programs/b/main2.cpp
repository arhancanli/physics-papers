// PROGRAM B, main program. usage: main2 M1 M2 0.9 5 1 0.05 ; one line RESULT ... OK pat LR/LFR for a certified cell.
// Main program: for a cell [M1,M2] of accretion rates (Msun/s) certify the whole diagram of stationary solutions, delta=0
// q-cells: U (q too small: no solution for any lam>=0), C (exactly one lam per q; sign of Lambda_q; Lambda_J>0), W (no solution for lam>=f*lam_c), tail q>=qm
#include "tail.hpp"
#include <ctime>
#include <vector>
#include <string>
static double g_,al_,be_;
// floating point: u(1)/J - 1
static double Gfl(double q,double l,double J) {
  // float: u(1)/J-1 ; 10 = choked, -1 = dense
  double A=al_/J,u=std::sqrt(2/q)/6,t=std::pow(std::sqrt(2.)*std::pow(q,-2.5)/A*.6,.25);
  if(!newt(q,A,std::sqrt(2.)*std::pow(q,-2.5),0,u,t))return 10;
  double x=q;
  auto F=[&](double x,double u,double t,double&a,double&b) {
    double x2=x*x,t3=t*t*t,t4=t3*t,pu=(1-g_*t/(u*u))/x2,pt=4*A*t3+g_/(x2*u),Bu=u+4*A*x2*t4,Bt=16*A*x2*u*t3+2.5*g_,D=pu*Bt-pt*Bu,
        R1=(1/(x2*x2)-2*g_*t/(x2*x))/u,R2=(l/x2-be_*t4*t*t)/u+8*A*x*u*t4+1/x2;
    a=(Bt*R1-pt*R2)/D;
    b=(-Bu*R1+pu*R2)/D;
    return D;
  };
  for(int n=0;n<20000;n++) {
    double a,b;
    double D=F(x,u,t,a,b);
    double c2=1+D;
    (void)c2;
    if(!(D<0))return 10;
    double t3=t*t*t;
    double th=6*be_*t3*t*t/(u*(12*A*t3*x*x*u+1.5*g_));
    double r=std::fabs(a)/u+std::fabs(b)/t+2/x+th;
    double h=.04/r;
    bool e=false;
    if(x-h<=1) {
      h=x-1;
      e=true;
    }
    double a2,b2,a3,b3,a4,b4;
    if(!(F(x-h/2,u+h/2*a,t+h/2*b,a2,b2)<0)||!(F(x-h/2,u+h/2*a2,t+h/2*b2,a3,b3)<0)||!(F(x-h,u+h*a3,t+h*b3,a4,b4)<0))return 10;
    u+=h/6*(a+2*a2+2*a3+a4);
    t+=h/6*(b+2*b2+2*b3+b4);
    x-=h;
    if(!(u>0&&t>0))return 10;
    if(u<.02*J)return -1;
    if(e)return u/J-1;
  }
  return -1;
}
// floating point: Lambda(q)
static double Lam(double q,double J,double guess) {
  double l=guess,lo=-1e9,hi=1e9;
  double st=.02*std::fabs(guess)+1e-3;
  double g=Gfl(q,l,J);
  for(int i=0;i<200&&(lo<-1e8||hi>1e8);i++) {
    if(g>0) {
      hi=l;
      l-=st;
    }
    else {
      lo=l;
      l+=st;
    }
    st*=1.5;
    g=Gfl(q,l,J);
    if(g>0)hi=std::min(hi,l);
    else lo=std::max(lo,l);
  }
  for(int i=0;i<60&&hi-lo>1e-13*(std::fabs(hi)+1e-3);i++) {
    l=.5*(lo+hi);
    if(Gfl(q,l,J)>0)hi=l;
    else lo=l;
  }
  return .5*(lo+hi);
}
struct CC {
  int st;
  char kind;
  I LQ,LJ;
  double need,l0;
  I lam;
};
// one derivative box around the curve; second=true: use second derivatives (fold window)
// one box around the curve: sign of Lambda_q, or strict maximum (kind F), and Lambda_J > 0
static CC curvecell(double q0,double rq,double Jc,double rJ,double guess,double rho,double sc,double eps,bool second) {
  CC C;
  C.st=0;
  C.kind='?';
  C.need=0;
  double l0=Lam(q0,Jc,guess),hq=1e-3*q0,hJ=2e-3*Jc,sQ=second?0:(Lam(q0+hq,Jc,l0)-Lam(q0-hq,Jc,l0))/(2*hq),sJ=(Lam(q0,Jc+hJ,
      l0)-Lam(q0,Jc-hJ,l0))/(2*hJ);
  C.l0=l0;
  R2 r=cell(q0,rq,l0,rho,Jc,rJ,sQ,sJ,0,eps,3,second);
  if(!r.st) {
    C.st=-1;
    return C;
  }
  I Uq=r.U[0];
  if(!(r.U[1].lo>0)) {
    C.st=-2;
    return C;
  }
  if(second) {
    R2 k=cell(q0,0,l0,0,Jc,0,sQ,sJ,0,.05,5,false);
    if(!k.st) {
      C.st=-3;
      return C;
    }
    Uq=cap(Uq,k.U[0]+r.UU[0]*pm(rq)+r.UU[1]*pm(rho)+r.UU[2]*pm(rJ));
    r.Gc=cap(r.Gc,k.Gc);
  }
  I b=r.Gc+Uq*pm(rq)+r.U[2]*pm(rJ);
  C.need=(I(mag(b))/I(r.U[1].lo)).hi;
  if(!(C.need<rho)) {
    C.st=-4;
    return C;
  }
  I iU=inv(r.U[1]);
  C.LJ=I(sJ)-r.U[2]*iU;
  C.LQ=I(sQ)-Uq*iU;
  C.lam=I(l0)+pm(rho)+I(std::fabs(sQ))*pm(rq)+I(sJ)*pm(rJ);
  if(!(C.LJ.lo>0)) {
    C.st=-5;
    return C;
  }
  if(C.LQ.lo>0)C.kind='L';
  else if(C.LQ.hi<0)C.kind='R';
  else if(second&&(r.UU[0]+r.UU[1]*C.LQ).lo>0)C.kind='F';
  else {
    C.st=-6;
    return C;
  } (void)sc;
  C.st=1;
  return C;
}
int main(int c,char**v) {
  constants();
  g_=mid(K.g);
  al_=mid(K.al);
  be_=mid(K.be);
  double M1=atof(v[1]),M2=atof(v[2]),f=atof(v[3]);
  int NS=c>4?atoi(v[4]):5;
  int verb=c>5?atoi(v[5]):0;
  double ww=c>6?atof(v[6]):.05,ebr=.02;
  clock_t t0=clock();
  setvbuf(stdout,0,_IOLBF,0);
  double J1=(I(M1)*K.Ju).lo,J2=(I(M2)*K.Ju).hi,Jc=.5*(J1+J2),rJ=std::max(J2-Jc,Jc-J1)*(1+1e-15),lu=mid(K.lu);
  long nrun=0;
  double qc=0,lc=0;
  {
    double best=-1,bq=0,l=20*Jc/.0745*lu;
    for(double q=1.15;q<200;q*=1.12) {
      double y=Lam(q,Jc,l);
      if(y>best) {
        best=y;
        bq=q;
      }
      l=std::max(y,.05*lu);
      if(best>0&&y<.8*best)break;
    }
    double a=bq/1.13,b=bq*1.13;
    for(int i=0;i<40;i++) {
      double m1=a+.382*(b-a),m2=a+.618*(b-a);
      if(Lam(m1,Jc,best)>Lam(m2,Jc,best))b=m2;
      else a=m1;
    }
    qc=.5*(a+b);
    lc=Lam(qc,Jc,best);
  }
  std::string pat,why;
  auto fail=[&](const char*s,double q) {
    printf("RESULT M [%.6f,%.6f] FAIL %s at q %.6f why %s pat %s time %.1f\n",M1,M2,s,q,why.c_str(),pat.c_str(),(clock()-t0)/1e6);
    return 1;
  };
  struct AC {
    double q1,q2,la,lb;
  };
  std::vector<AC> ac;
  // C cells of pass A: U_lam>0 on [la,lb]
  double lamW=f*Lam(qc,J1,lc)*(1-1e-3),sc=lc,qm=20,qC0=0,qC1=0,cmax=0,lcl=1e300,lcub=0;
  int nU=0,nC=0,nW=0;
  // tail
  {
    bool ok=false;
    for(;qm<4000;qm*=1.15) {
      if(qm<qc)continue;
      double y=Lam(qm,Jc,lc*.8);
      if(y>.95*lamW&&Gfl(qm,lamW,Jc)<.1)continue;
      TL r=tail(J1,J2,qm,lamW,3.);
      if(!r.ok)continue;
      I A=K.al/I(J1,J2),X(qm);
      S z=solve(X,isqrt(I(2))*inv(sq(X)*isqrt(X)),I(0),A,.25/std::sqrt(qm),1.);
      if(!z.ok)continue;
      double s0=entr(X,z.u,z.t,A).lo;
      BR b=band(qm,0,lamW,-1,J1,J2,0,.02,4,qm,(I(3)*inv(sq(X)*isqrt(X))).hi,s0);
      if(b.st==2||(b.st==1&&b.ulo>J2)) {
        ok=true;
        break;
      }
    }
    if(!ok)return fail("tail",qm);
  }
  double tA=(clock()-t0)/1e6;
  // pass A: every q in [1,qm]
  if(getenv("SKIPA")) {
    /* test only: result line says SKIPPED */for(qC0=1.02;Gfl(qC0,0,Jc)>.2;qC0*=1.002);
    for(qC1=qc;Lam(qC1,Jc,lc*.95)>.97*lamW;qC1*=1.005);
  }
  else {
    double q=1,w=.004,Lp=0;
    char st='U';
    auto up=[&](double q0,double rq,double lb)->bool {
      double x=lb,D=std::max(.03*lb,.02*sc);
      for(int k=0;k<60;k++) {
        BR b=band(q0,rq,x,-1,J1,J2,0,ebr);
        nrun++;
        if(b.st==2||(b.st==1&&b.ulo>J2))return true;
        bool g2=false;
        for(;D>.004*sc;D*=.5) {
          b=band(q0,rq,x,x+D,J1,J2,0,ebr);
          nrun++;
          if(b.st==1&&b.ulo>J2) {
            g2=true;
            break;
          }
        }
        if(!g2)return false;
        x+=D;
        D*=1.6;
      }
      return false;
    };
    auto low=[&](double q0,double rq,double la)->bool {
      BR b=band(q0,rq,0,la,J1,J2,0,ebr);
      nrun++;
      if(b.st==1&&b.uhi<J1)return true;
      double hi=la;
      for(int k=0;k<12;k++) {
        double lo=hi-std::max(.05*hi,.03*sc);
        if(lo<0)lo=0;
        b=band(q0,rq,lo,hi,J1,J2,0,ebr);
        nrun++;
        if(!(b.st==1&&b.uhi<J1))return false;
        if(lo==0)return true;
        hi=lo;
        b=band(q0,rq,0,hi,J1,J2,0,ebr);
        nrun++;
        if(b.st==1&&b.uhi<J1)return true;
      }
      return false;
    };
    auto mono=[&](auto&&self,double q0,double rq,double a,double b_,int dep)->bool {
      BR b=band(q0,rq,a,b_,J1,J2,0,ebr,4,0,0,0,true);
      nrun++;
      if(b.st==1) {
        cmax=std::max(cmax,b.cone);
        return true;
      }
      if(dep==0)return false;
      double m=.5*(a+b_);
      return self(self,q0,rq,a,m,dep-1)&&self(self,q0,rq,m,b_,dep-1);
    };
    double alp=.02;
    while(q<qm) {
      double qn=std::min(qm,q*(1+w)),q0=.5*(q+qn),rq=(qn-q0)*(1+1e-14)+1e-15;
      bool ok=false;
      why="";
      double grow_=1.25;
      if(st=='U') {
        if(Gfl(q0,0,Jc)<.2) {
          st='C';
          w=.002;
          qC0=q;
          continue;
        }
        ok=up(q0,rq,0.);
        if(ok)nU++;
        else {
          why="U";
          if(w<1e-3) {
            st='C';
            w=.002;
            qC0=q;
            continue;
          }
        }
      }
      else if(st=='C') {
        double l0=Lam(q0,Jc,Lp>0?Lp:.1*lu),h=1e-3*q0,sQ=std::fabs(Lam(q0+h,Jc,l0)-Lam(q0-h,Jc,l0))/(2*h);
        if(q0>qc&&l0<.97*lamW) {
          st='W';
          w=.004;
          qC1=q;
          continue;
        }
        double al=alp;
        while(al*sc<1.2*(sQ*rq+1.2*l0*rJ/Jc))al*=1.2;
        why="C";
        if(l0<.05*sc)al=std::max(al,.03);
        if(l0+al*sc<.01*sc)al=-l0/sc+.012;
        for(int it=0;it<7;it++,al*=1.3) {
          double la=l0-al*sc,lb=l0+al*sc;
          if(lb<=0)continue;
          /* la<0 allowed: then [0,la] is empty */if(la>0&&!low(q0,rq,la)) {
            why="low";
            continue;
          }
          if(!up(q0,rq,lb)) {
            why="up";
            continue;
          }
          if(!mono(mono,q0,rq,la,lb,3)) {
            why="mono";
            break;
          }
          ok=true;
          alp=std::min(al/1.15,.05);
          ac.push_back({q,qn,la,lb});
          break;
        }
        if(ok) {
          nC++;
          Lp=l0;
        }
      }
      else {
        BR b=band(q0,rq,lamW,-1,J1,J2,0,ebr);
        nrun++;
        if(b.st==2||(b.st==1&&b.ulo>J2)) {
          ok=true;
          nW++;
          grow_=1.6;
        }
        else {
          ok=up(q0,rq,lamW);
          if(ok)nW++;
          else why="W";
        }
      }
      if(verb>1||(verb&&!ok))printf("A %c q %.6f w %.5f ok %d %s t %.1f\n",st,q0,w,ok,why.c_str(),(clock()-t0)/1e6);
      if(ok) {
        q=qn;
        w=std::min(w*grow_,st=='W'?.03:st=='U'?.02:.008);
      }
      else {
        w*=.6;
        if(w<2e-5)return fail("A",q);
      }
    }
    if(qC1==0)qC1=qm;
  }
  double tB=(clock()-t0)/1e6;
  double wo=c>7?atof(v[7]):.16;
  // passes B (whole J cell) and C (window, NS parts of the J cell)
  int nB=0,nD=0;
  double qa=qc*(1-ww),qb=std::min(qc*(1+ww),qC1),qA=std::max(qC0,qc*(1-wo)),qB=std::min(qc*(1+wo),qC1),minLJ=1e300,fq1=1e300,
      fq2=0,rmax=0;
  int nNeg=0;
  auto linked=[&](double a,double b,I lam)->bool {
    // boxes that reach below zero must lie in the monotone band of every overlapping C cell
    if(lam.lo>=0||getenv("SKIPA"))return true;
    nNeg++;
    for(auto&c:ac)if(c.q2>=a&&c.q1<=b)if(!(lam.lo>=c.la&&lam.hi<=c.lb))return false;
    return true;
  };
  auto walk=[&](double q1,double q2,double Jm,double rj,bool sec,std::string&pt)->bool {
    double q=q1,w=sec?.001:.003,rho=.0015*sc,gs=q1<qc?-1:lc;
    if(q1<1.01*qC0)gs=.05*lc;
    else gs=lc*.9;
    while(q<q2) {
      double qn=std::min(q2,q*(1+w)),q0=.5*(q+qn),rq=(qn-q0)*(1+1e-14)+1e-15;
      CC C;
      for(int it=0;it<6;it++) {
        C=curvecell(q0,rq,Jm,rj,gs,rho,sc,.05+(sec?.0:.01),sec);
        if(C.st==-4&&C.need<.006*sc) {
          rho=std::max(C.need*1.2,rho*1.05);
          continue;
        }
        if((C.st==-1||C.st==-2)&&rho>4e-4*sc) {
          rho*=.4;
          continue;
        }
        break;
      }
      if(verb>1||(verb&&C.st!=1))printf("%c q %.6f w %.5f st %d kind %c rho %.2g need %.2g LQ [%.3g,%.3g] t %.1f\n",sec?'D':'B',
          q0,w,C.st,C.kind,rho/sc,C.need/sc,C.LQ.lo,C.LQ.hi,(clock()-t0)/1e6);
      if(C.st==1&&!linked(q,qn,C.lam))C.st=-7;
      if(C.st==1) {
        if(sec)nD++;
        else nB++;
        gs=C.l0;
        if(pt.empty()||pt.back()!=C.kind)pt+=C.kind;
        minLJ=std::min(minLJ,(C.LJ*I(Jc)/I(sc)).lo);
        if(C.kind=='F') {
          fq1=std::min(fq1,q);
          fq2=std::max(fq2,qn);
          lcl=std::min(lcl,C.lam.lo);
        }
        lcub=std::max(lcub,C.lam.hi);
        rmax=std::max(rmax,rho/sc);
        q=qn;
        double z=C.need/sc,lim=sec?.0012:.0025;
        rho=std::max(C.need*1.1,2e-5*sc);
        w=z>lim?w*.8:z<.6*lim?std::min(w*1.25,sec?.004:.01):w;
      }
      else {
        w*=.6;
        rho=.0008*sc;
        if(w<1e-5) {
          why=sec?"D":"B";
          why+=std::to_string(C.st);
          pat=pt;
          fail("walk",q);
          return false;
        }
      }
    }
    return true;
  };
  std::string pb;
  if(!walk(qC0,qA,Jc,rJ,false,pb))return 1;
  if(qB<qC1&&!walk(qB,qC1,Jc,rJ,false,pb))return 1;
  if(pb!="LR"&&pb!="L") {
    why="pattern B "+pb;
    return fail("pattern",0);
  }
  double tC=(clock()-t0)/1e6;
  bool good=true;
  for(int k=0;k<NS;k++) {
    double a=J1+(J2-J1)*k/NS,b=k+1<NS?J1+(J2-J1)*(k+1)/NS:J2,m=.5*(a+b);
    std::string p;
    double rr=std::max(b-m,m-a)*(1+1e-14)+1e-18;
    if(!walk(qA,qa,m,rr,false,p)||!walk(qa,qb,m,rr,true,p)||(qb<qB&&!walk(qb,qB,m,rr,false,p)))return 1;
    /* critical points lie in F cells only and are strict maxima, so Lambda_q changes sign once, from + to -,
        for every order of cells that starts with L and ends with R */if(p.size()<3||p.front()!='L'||p.back()!='R'||
        p.find('F')==std::string::npos) {
      good=false;
      why="pattern "+p;
    }
    pat="LFR";
  }
  if(!good)return fail("pattern",qc);
  printf("RESULT M [%.6f,%.6f] %s pat %s/%s cells U%d C%d W%d B%d D%d N%d runs %ld fold q in [%.4f,%.4f] Lc(1e52) in [%.5f,%.5f] float %.5f dL/dlnM/Lc>=%.3f window %.5f qC [%.4f,%.4f] qm %.2f cone %.3f times %.1f %.1f %.1f %.1f\n",M1,M2,getenv("SKIPA")?"SKIPPED":"OK",pb.c_str(),pat.c_str(),nU,nC,nW,nB,nD,nNeg,nrun,fq1,fq2,lcl/lu,lcub/lu,lc/lu,minLJ,lamW/lu,qC0,qC1,qm,cmax,tA,tB,tC,(clock()-t0)/1e6);
  return 0;
}
