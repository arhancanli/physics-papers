/* every_size_2.c: second program for Step 4 of Section 8 of the paper (Theorem 2.4), written from the text of the proof alone, without every_size_1.py.
   Interval arithmetic: every operation is done with rounding towards +infinity on pairs (-lower, upper); the sine is a Taylor series in the same arithmetic.
   Build: cc -O2 -frounding-math -ffp-contract=off -o every_size_2 every_size_2.c -lm        (the program refuses to run if the rounding mode is not active)
   Usage: every_size_2 g1 d Lmin Lmax cells c C     first group:  every even L in the range, all momenta
          every_size_2 g2 d Lmin Lmax cells c C     second group: every even L in the range, facts (a) to (c), sum of B_q over all momenta
          every_size_2 g3 d L1 mesh c C             third group:  all L >= L1 at once, facts (a) to (d)
          every_size_2 selftest
   Exit status 0 only if everything asked for is shown. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <fenv.h>
#pragma STDC FENV_ACCESS ON
typedef struct {double n,h;} I;               /* the interval [-n,h] */
static const double PIL=0x1.921fb54442d18p+1, PIH=0x1.921fb54442d19p+1;
#define LO(a) (-(a).n)
static inline I mk(double l,double h){I r={-l,h};return r;}
static inline I add(I a,I b){I r={a.n+b.n,a.h+b.h};return r;}
static inline I sub(I a,I b){I r={a.n+b.h,a.h+b.n};return r;}
static inline I mul(I a,I b){I r={a.n*(-b.n),a.h*b.h};return r;}      /* both >=0 */
static inline I dvd(I a,I b){I r={a.n/b.h,a.h/(-b.n)};return r;}      /* a>=0, b>0 */
static inline double sqdn(double x){double s=sqrt(x);return -((-s)*(1-0x1p-52));} /* 1-2^-52 is exact */
static inline I sq(I a){double l=LO(a);I r={-sqdn(l>0?l:0),sqrt(a.h)};return r;}
static I num(double x){return mk(x,x);}
static I rat(double p,double q){return dvd(num(p),num(q));}
static I c[15]; static I PI_;
static I beta; static int d; static double nb; /* nb=-beta_low */
static int failed=0;
static void init(int dim){PI_=mk(PIL,PIH);I f=num(1);c[0]=num(1);
  for(int j=1;j<15;j++){f=mul(f,num(2.0*j*(2*j+1)));c[j]=dvd(num(1),f);}
  d=dim;beta=d==2?rat(158,1000):rat(85,1000);nb=beta.n;}
static I sinpt(double x){I z=mul(num(x),num(x)),p=c[14];for(int j=13;j>=0;j--)p=sub(c[j],mul(z,p));
  p.n+=1e-24;p.h+=1e-24;return mul(num(x),p);}     /* 0<=x<=1.6, remainder < 1e-24 */
static I s4(I x){double l=LO(x);if(l<0)l=0;I a=sinpt(l),b=sinpt(x.h);double h=b.h;if(x.h>1.57)h+=1e-15;if(h>1)h=1;
  I s=mk(LO(a),h);return mul(num(4),mul(s,s));}   /* 4 sin^2 on [0,pi/2] */
/* data of one cell in phi */
typedef struct {double pa,pb; I lam,o,K; double lh,mK;} Cell;
static Cell cell(int L,double pa,double pb){Cell e;e.pa=pa;e.pb=pb;
  e.lam=s4(dvd(mk(pa,pb),num(2.0*L)));I kap=mul(beta,e.lam);e.o=sq(sub(num(1),kap));
  I q=add(num(1),e.o);e.K=mul(rat(1,4),mul(e.o,mul(q,q)));e.lh=e.lam.h;e.mK=e.K.n;return e;}
static inline double g(double l,const Cell*e){ /* upper bound of a(l)(1+rho)^2 for all arguments >= l>0 */
  double m=1+nb*l;if(m<=0)return 0;double a=m*m/l;double y=e->lh*m/(-(e->mK*l));if(y>1)y=1;
  double w=-(y-1);double s=sqdn(w);double den=-(-1-s);double t=2/den;return a*t*t;}
static inline double Yq(I lp,I lm,const Cell*e){double D=4.0*d;
  return sqrt(0.25*(g(LO(lp),e)+g(LO(lm),e)+g(-(lp.h-D),e)+g(-(lm.h-D),e)));}
static void tabs(int L,const Cell*e,int kmax,I*p,I*m,I*r){ /* 4 sin^2((2 pi k +- phi)/2L), 4 sin^2(pi k/L) */
  I ph=mk(e->pa,e->pb),tL=num(2.0*L);
  for(int k=0;k<=kmax;k++){I t=mul(num(2.0*k),PI_);r[k]=s4(dvd(t,tL));
    if(k==0){p[0]=m[0]=s4(dvd(ph,tL));continue;}
    m[k]=s4(dvd(sub(t,ph),tL));p[k]=(2*k==L)?m[k]:s4(dvd(add(t,ph),tL));}}
/* lower bound of  (lambda/theta^2)[bracket] - c + C v  on the cell */
static double margin(int L,const Cell*e,double Yh,I cc,I CC,double *br){
  I one=num(1),o=mk(LO(e->o),LO(e->o));I om=sub(one,o);om.n=0;I t1=dvd(mul(om,om),mul(num(4),o));
  I q=add(one,o),den=mul(mul(num(2),beta),mul(mul(o,o),mul(q,q)));I t2=dvd(mul(num(Yh),num(Yh)),den);
  I b=sub(sub(sub(rat(1,2),t1),mul(num(d),beta)),t2);double bl=LO(b);if(br)*br=bl;
  I th=dvd(num(e->pb),num(L));I ra=sub(one,dvd(mul(th,th),num(12)));double rl=bl>=0?LO(ra):1;
  double x=-(-bl*rl);if(bl>=0)x=-((-bl)*rl);
  I v=dvd(num(1),mul(num(e->pb),num(pow(L,d-1))));I Cv=mul(CC,v);
  return -((-x)+cc.h+Cv.n);}
static double phi0(int L,I cc,I CC){I x=dvd(CC,mul(cc,num(pow(L,d-1))));return LO(x);}
static double grid(double a,double b,int i,int n){if(i==0)return a;if(i==n)return b;return a*exp(log(b/a)*i/n);}
#define MX 4100
static I tp[MX],tm[MX],tr[MX];
static void g1(int Lmin,int Lmax,int n,I cc,I CC){int triv=0,bad=0,cnt=0;double worst=9;int wL=0;double wp=0;
  for(int L=Lmin;L<=Lmax;L+=2){double a=phi0(L,cc,CC);if(a>=PIH){triv++;printf("L=%d trivial (v>=c/C)\n",L);continue;}cnt++;
    double lw=9,lp=0;int h=L/2;
    for(int i=0;i<n;i++){Cell e=cell(L,grid(a,PIH,i,n),grid(a,PIH,i+1,n));tabs(L,&e,h,tp,tm,tr);double S=0;
      for(int k=0;k<=h;k++){double w1=(k==0||k==h)?1:2;
        for(int j=0;j<=h;j++){double w2=(j==0||j==h)?1:2;
          if(d==2)S+=w1*w2*Yq(add(tp[k],tr[j]),add(tm[k],tr[j]),&e);
          else for(int i3=0;i3<=j;i3++){double w3=((i3==0||i3==h)?1:2)*(i3<j?2:1);I s=add(tr[j],tr[i3]);
            S+=w1*w2*w3*Yq(add(tp[k],s),add(tm[k],s),&e);}}}
      double Y=S/pow(L,d);double m=margin(L,&e,Y,cc,CC,0);if(m<lw){lw=m;lp=e.pb;}}
    if(!(lw>0)){bad++;failed=1;printf("L=%d NOT SHOWN margin %.3e at phi=%.4f\n",L,lw,lp);}
    if(lw<worst){worst=lw;wL=L;wp=lp;}
    if(L<=8||L%50==0||(d==2&&(L==40||L==42)))printf("L=%d phi0=%.4f smallest margin %.6f at phi=%.4f\n",L,a,lw,lp);}
  printf("RESULT g1 d=%d L=%d..%d: trivial %d, checked %d, not shown %d, smallest margin %.3e (L=%d, phi=%.4f)\n",d,Lmin,Lmax,triv,cnt,bad,worst,wL,wp);}
static inline double aup(double l){double m=1+nb*l;return m<=0?0:m*m/l;}
static void g2(int Lmin,int Lmax,int n,I cc,I CC){int M=d==2?12:6,bad=0,cnt=0;double worst=9;int wL=0;double wp=0;
  double r8=1/sqdn(8.0),r2=1/sqdn(2.0);
  for(int L=Lmin;L<=Lmax;L+=2){cnt++;int h=L/2;Cell e=cell(L,PIL,PIH);tabs(L,&e,h,tp,tm,tr);double D=4.0*d;
    double th=PIH/L,lh=e.lh,mK=e.mK;double SB=0,SR=0;
    for(int k=0;k<=h;k++)for(int j=0;j<=k;j++){double w=((k==0||k==h)?1:2)*((j==0||j==h)?1:2)*(d==2&&j<k?2:1);
      int i1=d==2?0:j;for(int i3=0;i3<=i1;i3++){int mx=k,mn=d==2?j:i3;if(mx<=M||h-mn<=M)continue;
        double ww=w;I E=add(tr[k],tr[j]);
        if(d==3){ww*=((i3==0||i3==h)?1:2);ww*=(k==j&&j==i3)?1:(k==j||j==i3)?3:6;E=add(E,tr[i3]);}
        double el=LO(E),fl=-(E.h-D);double B2=aup(el)+aup(fl),B=sqrt(B2);
        double x=el<fl?el:fl,x2=el<fl?fl:el;                       /* E<=2d at x */
        double r=sqdn(x);double rp=sqdn(x2>2.0*d?x2:2.0*d-1e-12);
        double u=th/r,up=th/rp;if(u>=1)abort();
        double a1=-(u-1),a2=-(up-1);double q1=(2+u)/(-((-a1)*a1*a1)),q2=(2+up)/(-((-a2)*a2*a2));
        double es=th*th*(q1*q1/(-((-x)*x))+q2*q2/(-((-x2)*x2))+0.125);
        double rt=a1*r;rt=-((-a1)*r);double y=lh/(-((mK*rt)*rt));if(y>1)abort();
        double t=2/(-(-1-sqdn(-(y-1))));double rho=t-1;
        /* 1/B <= r/(1-beta E): lower bound of 1-beta E */
        double xu=el<fl?E.h:E.n+D;double om=-(beta.h*xu-1);double inv=sqrt(xu)/om;
        SB+=ww*B;SR+=ww*(rho*B*r2+t*es*inv*r8);}}
    double V=pow(L,d),lw=9,lp=0;double a=phi0(L,cc,CC);double base=(SB*r2+SR);
    for(int i=0;i<n;i++){Cell f=cell(L,grid(a,PIH,i,n),grid(a,PIH,i+1,n));tabs(L,&f,M,tp,tm,tr);double S=0;
      for(int k=0;k<=M;k++)for(int j=0;j<=M;j++){double w=(k?2:1)*(j?2:1);
        if(d==2)S+=w*Yq(add(tp[k],tr[j]),add(tm[k],tr[j]),&f);
        else for(int i3=0;i3<=M;i3++){I s=add(tr[j],tr[i3]);S+=w*(i3?2:1)*Yq(add(tp[k],s),add(tm[k],s),&f);}}
      double Y=(base+2*S)/V,m=margin(L,&f,Y,cc,CC,0);if(m<lw){lw=m;lp=f.pb;}}
    if(!(lw>0)){bad++;failed=1;printf("L=%d NOT SHOWN %.3e phi=%.4f\n",L,lw,lp);}
    if(lw<worst){worst=lw;wL=L;wp=lp;}
    if(L==Lmin||L==Lmax||L%(d==2?1000:200)==0){printf("L=%d far sum of B /V<=%.6f corrections/V<=%.2e smallest margin %.6f at phi=%.4f\n",L,SB/V,SR/V,lw,lp);fflush(stdout);}}
  printf("RESULT g2 d=%d L=%d..%d: checked %d, not shown %d, smallest margin %.3e (L=%d, phi=%.4f)\n",d,Lmin,Lmax,cnt,bad,worst,wL,wp);}
/* upper bound of the integral of B over the Brillouin zone / (2 pi)^d, mesh n per half period */
static double intB(int n){double*lo=malloc((n+1)*sizeof(double)),*hi=malloc((n+1)*sizeof(double));
  for(int k=0;k<=n;k++){I x=s4(dvd(mul(num(k),PI_),num(2.0*n)));lo[k]=LO(x);hi[k]=x.h;}
  double D=4.0*d,S=0;double h=PIH/n;
  double w0=d==2?PIH/2*1.7628/h:PIH/2*1.7628/h; /* mean over the cell at 0 of pi/(2|q|); d=3: |q|>=|(q1,q2)| */
  for(int k=0;k<n;k++)for(int j=0;j<=k;j++){int top=d==2?0:j;for(int i=0;i<=top;i++){
      double w=d==2?(j<k?2:1):((k==j&&j==i)?1:(k==j||j==i)?3:6);
      double el=-(-lo[k]-lo[j]-(d==3?lo[i]:0)),eh=hi[k+1]+hi[j+1]+(d==3?hi[i+1]:0),f=-(eh-D),elu=hi[k]+hi[j]+(d==3?hi[i]:0),ehl=-(-lo[k+1]-lo[j+1]-(d==3?lo[i+1]:0));double b;
      if(k==0||(j==n-1&&(d==2||i==n-1)))b=w0;
      else{double b1=el<2.0*d?aup(el)+aup(-(elu-D)):0,b2=eh>2.0*d?aup(f)+aup(ehl):0;b=sqrt(b1>b2?b1:b2);}
      S+=w*b;}}
  free(lo);free(hi);return S/pow(n,d);}
static double intJ(int n){double*lo=malloc((n+1)*sizeof(double));for(int k=0;k<=n;k++)lo[k]=LO(s4(dvd(mul(num(k),PI_),num(2.0*n))));
  double S=0,h=PIH/n;for(int k=0;k<n;k++)for(int j=0;j<=k;j++){double b=k==0?PIH/2*1.7628/h:1/sqdn(-(-lo[k]-lo[j]));S+=(j<k?2:1)*b;}free(lo);return S/n/n;}
static void g3(int L1,int mesh,I cc,I CC){double r8=1/sqdn(8.0),r2=1/sqdn(2.0);double IB=intB(mesh);int M=d==2?12:6;
  double L=L1;
  /* S<=(1/2)(1/sin(pi/L)+(L/pi) ln cot(pi/2L)) <= (1/2)(1/sin(pi/L)+(L/pi) ln(2L/pi)) */
  I sn=sq(s4(dvd(PI_,num(L))));double S=1/LO(sn)+0.5*L/PIL*(log(2*L/PIL)*(1+1e-14));
  double J=d==3?intJ(3000):0;double bd=d==2?8*S/L/L:6*J/L+24*S/L/L/L;
  Cell e=cell(L1,PIL,PIH);double Kl=-e.mK;double th2=PIH*PIH/L/L;
  /* near momenta, uniform in L>=L1 */
  double near=0;int n=64;static I p[20],m[20],r[20];
  double sb=0; /* lower bound of sum of B_q/L over |k|<=M, k!=0 */
  for(int k=-M;k<=M;k++)for(int j=-M;j<=M;j++)for(int i=(d==3?-M:0);i<=(d==3?M:0);i++){int s=k*k+j*j+i*i;if(!s)continue;
     I R=mul(mul(num(2),PI_),sq(num(s)));I x=dvd(R,num(L));I y=sub(num(1),mul(beta,mul(x,x)));if(LO(y)<=0)abort();I q=dvd(y,R);sb=-((-sb)+q.n);}
  for(int t=0;t<n;t++){Cell f=cell(L1,PIH*t/n,t==n-1?PIH:PIH*(t+1)/n);tabs(L1,&f,M,p,m,r);double S2=0;double ph2=f.pb*f.pb;
    for(int k=0;k<=M;k++)for(int j=0;j<=M;j++)for(int i=0;i<=(d==3?M:0);i++){if(k+j+i==0)continue;double w=(k?2:1)*(j?2:1)*(i?2:1);double z=0;
      for(int sg=0;sg<2;sg++){I l=add(sg?p[k]:m[k],r[j]);if(d==3)l=add(l,r[i]);double X=-(l.n*L*L);if((4.0*d-l.h)*(-nb)<1)abort(); /* image term vanishes */
        double y=ph2/(-((-Kl)*X));if(y>1)y=1;double tt=2/(-(-1-sqdn(-(y-1))));z+=tt*tt/X;}
      S2+=w*sqrt(0.25*z);}
    double R=S2-(-((-sb)*(sqdn(0.5))));if(R>near)near=R;}
  double nearY=2*near*(d==2?1/L:1/L/L);
  /* far momenta: r>=4|k|/L */
  double u1=PIH/(4*(M+1)),a1=-(u1-1),A=(2+u1)*(2+u1)/(-((-a1)*a1*a1))/(-((-a1)*a1*a1));
  double rp=sqdn(2.0*d),up=PIH/L/rp,a2=-(up-1),A2=(2+up)*(2+up)/(-((-a2)*a2*a2))/(-((-a2)*a2*a2))/(4.0*d*d)+0.125;
  double y1=PIH*PIH/(-((-16.0)*(M+1)*(M+1)*a1*a1*Kl)),rho1=2/(-(-1-sqdn(-(y1-1))))-1,cr=rho1/(-((-y1)*(1-1e-15)))*(1+1e-14);
  double om=-(beta.h*2*d-1);
  double c3=cr/(-((-Kl)*a1*a1))*r2+(1+rho1)*r8/om*A;            /* coefficient of theta^2 r^-3 */
  double c1=(1+rho1)*r8/om*A2*sqrt(2.0*d);
  double sum3; if(d==2)sum3=8/(M+0.5);else{sum3=0;for(int q=M+1;q<=L1/2;q++)sum3+=24.0/q+2.0/q/q/q;}
  double far=2*th2*(c3*sum3/64*(d==2?L:1)+c1);
  /* d=3: sum3/L^2 decreases because sum3(L)<=24 ln(L/2M)+const and ln L/L^2 decreases */
  double Y0=IB*r2+bd*r2+nearY+far;double te=1/sqdn(-(th2/12-1));
  I v1=dvd(cc,CC);double sq8=sqrt(8.0);double b0,b1;Cell z=e;
  double mm[2];for(int i=0;i<2;i++){double v=i?v1.h:0;double Y=Y0+sq8*v*te;double br;margin(L1,&z,Y,cc,CC,&br);double ra=-(th2/12-1);
     double x=br>=0?-((-br)*ra):br;mm[i]=-((-x)+(i?0:cc.h));if(i)b1=br;else b0=br;}
  printf("g3 d=%d L>=%d: int B<=%.6f (mesh %d) boundary<=%.6f J<=%.5f near<=%.2e far<=%.2e  Y(v=0)<=%.6f\n",d,L1,IB,mesh,bd,J,nearY,far,Y0);
  if(!(mm[0]>0&&mm[1]>0))failed=1;
  printf("RESULT g3 d=%d L>=%d: bracket at v=0 %.6f, at v=c/C %.6f; margins %.3e %.3e %s\n",d,L1,b0,b1,mm[0],mm[1],mm[0]>0&&mm[1]>0?"OK":"NOT SHOWN");}
static I dec(const char*s){long p=0,q=1;int dot=0;for(;*s;s++){if(*s=='.'){dot=1;continue;}p=p*10+(*s-'0');if(dot)q*=10;}return rat(p,q);}
int main(int ac,char**av){fesetround(FE_UPWARD);
  volatile double x=1,y=3;double up=x/y,dn=-((-x)/y);if(!(up>dn)){puts("ROUNDING MODE NOT ACTIVE");return 2;}
  if(ac<2||(strcmp(av[1],"selftest")&&ac<(strcmp(av[1],"g3")?8:7))){puts("wrong arguments, see the head of every_size_2.c");return 2;}
  if(!strcmp(av[1],"selftest")){init(2);double w=0;for(int i=0;i<=1570;i++){double t=i/1000.0;I s=sinpt(t);double e=sin(t);if(e<LO(s)-3e-16||e>s.h+3e-16){puts("SIN BAD");failed=1;}if(s.h-LO(s)>w)w=s.h-LO(s);}
    printf("selftest: rounding active, widest sine enclosure %.1e\n",w);
    I a=sq(num(2));printf("sqrt2 %d ulp-width %.1e\n",LO(a)*LO(a)<=2&&a.h*a.h>=2,a.h-LO(a));
    for(int n=250;n<=1000;n*=2)printf("d=2 mesh %d int B<=%.6f\n",n,intB(n));return failed;}
  init(atoi(av[2]));
  if(!strcmp(av[1],"g1"))g1(atoi(av[3]),atoi(av[4]),atoi(av[5]),dec(av[6]),dec(av[7]));
  if(!strcmp(av[1],"g2"))g2(atoi(av[3]),atoi(av[4]),atoi(av[5]),dec(av[6]),dec(av[7]));
  if(!strcmp(av[1],"g3"))g3(atoi(av[3]),atoi(av[4]),dec(av[5]),dec(av[6]));
  return failed;}
