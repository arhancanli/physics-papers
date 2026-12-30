// CERTIFYING PROGRAM.  Upper bounds of the six numbers (Section 9), of the contour sum (Section 6) and of the small-nu bounds (Section 8).
// Kernels, class projections and factors in interval arithmetic; after that only sums of products of non-negative numbers, each multiplied by a rounding factor.
// Notation: D number type; I interval; dn/up: safe rounding down/up by 2.4e-16 relative; Con: contour sum; Tab: nodes of the static chain; Box: potential V; w[0..5]: the six numbers.
// Certified upper bounds of the six numbers and of the contour sum (interval arithmetic for all kernels, explicit rounding factors for sums of positive numbers).
// Rounding facts used: IEEE double, round to nearest, unit 2^-53 < 1.2e-16; + - * / sqrt correctly rounded.  No library function is trusted (exp, erfc, sin, cos, E(m) are own series with remainder), except exp and log in the remainder of the contour sum (factor 1.001).
// Input: see main().  A sum of K nonnegative products computed in floating point is >= true*(1-(K+2)*1.2e-16) - K*1e-300; every such sum is multiplied by (1+2e-13) (K <= 1000) and 1e-290 is added.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <string>
#include <queue>
#include <algorithm>
#include <sys/resource.h>
using namespace std;
typedef double D;
typedef vector<D> V;
static inline D dn(D r){
  return r-(fabs(r)*2.4e-16+1e-300);
}
static inline D up(D r){
  return r+(fabs(r)*2.4e-16+1e-300);
}
struct I{
  D a,b;
  I(D x=0):a(x),b(x){
  }
  I(D x,D y):a(x),b(y){
  }
}
;
static inline I operator+(I x,I y){
  return I(dn(x.a+y.a),up(x.b+y.b));
}
static inline I operator-(I x,I y){
  return I(dn(x.a-y.b),up(x.b-y.a));
}
static inline I operator-(I x){
  return I(-x.b,-x.a);
}
static inline I operator*(I x,I y){
  D p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b;
  return I(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));
}
static inline I operator/(I x,I y){
  if(!(y.a>0)){
    fprintf(stderr,"division\n");
    exit(3);
  }
  D p=x.a/y.a,q=x.a/y.b,r=x.b/y.a,s=x.b/y.b;
  return I(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));
}
static I sqr(I x){
  I y=x*x;
  if(x.a<=0&&x.b>=0) y.a=0;
  else if(y.a<0) y.a=0;
  return y;
}
static I Sqrt(I x){
  return I(x.a<=0?0:dn(sqrt(x.a)),up(sqrt(max(x.b,0.))));
}
static const I PI(3.141592653589793,3.1415926535897936), LN2(0.6931471805599452,0.6931471805599454);
static I expd(D x){
  if(x<-690) return I(0,1e-299);
  if(x>690){
    fprintf(stderr,"exp overflow\n");
    exit(3);
  }
  D k=nearbyint(x/0.6931471805599453);
  I r=I(x)-I(k)*LN2;
  I s(1);
  for(int n=20;n>=1;n--) s=I(1)+r*s/I(n);
  s=s+I(-1e-24,1e-24)*I(1);
  s.a=ldexp(s.a,(int)k);
  s.b=ldexp(s.b,(int)k);
  return I(max(0.,dn(s.a)),up(s.b));
}
// |r|<=.35: remainder r^21/21! < 1e-29
static I Exp(I x){
  return I(expd(x.a).a,expd(x.b).b);
}
static I erfcd(D x){
  if(x<0){
    I y=erfcd(-x);
    return I(2)-y;
  }
  I e=Exp(-(I(x)*I(x)));
  if(x<3){
    I t(x),s(x),x2=I(2)*I(x)*I(x);
    int n=1;
    for(;n<80;n++){
      t=t*x2/I(2*n+1);
      s=s+t;
    }
    D q=2*x*x/(2*n+1);
    s=s+I(0,up(t.b*q/(1-q)*1.01));
    I r=I(1)-I(2)/Sqrt(PI)*e*s;
    return I(max(r.a,0.),r.b);
  }
  I z=I(1)/(I(2)*I(x)*I(x)),f=e/(I(x)*Sqrt(PI));
  I hi=f*(I(1)-z+I(3)*z*z),lo=f*(I(1)-z);
  return I(max(lo.a,0.),hi.b);
}
// Mills ratio, alternating
static I Erfc(I x){
  return I(erfcd(x.b).a,erfcd(x.a).b);
}
static I Sin(I x){
  if(fabs(x.b)>1||x.a<0){
    fprintf(stderr,"sin\n");
    exit(3);
  }
  I x2=x*x,s(1);
  for(int n=9;n>=1;n--) s=I(1)-x2*s/I((2*n)*(2*n+1));
  return x*(s+I(-1e-18,1e-18));
}
static I Cos(I x){
  I x2=x*x,s(1);
  for(int n=9;n>=1;n--) s=I(1)-x2*s/I((2*n-1)*(2*n));
  return s+I(-1e-15,1e-15);
}
// u=0: eps = -(2/pi)(x+y)E(m), complementary modulus k'=|x-y|/(x+y); arithmetic-geometric mean, c_{n+1}=(a_n-b_n)/2
static D eps0low(D x,D y){
  x=fabs(x);
  y=fabs(y);
  if(x+y==0) return 0;
  I S=I(x)+I(y);
  if(x==y) return dn((-(I(2)/PI)*S).a);
  I a(1),b=(x>y?I(x)-I(y):I(y)-I(x))/S,m=I(4)*I(x)*I(y)/(S*S),sum=m/I(2);
  D f=1;
  I c(0);
  for(int n=0;n<60;n++){
    c=(a-b)/I(2);
    if(c.a<0) c.a=0;
    I a1=(a+b)/I(2);
    b=Sqrt(a*b);
    a=a1;
    sum=sum+I(f)*c*c;
    f*=2;
    if(c.b<1e-9) break;
  }
  // remaining terms: c_{n+1} <= c_n^2 (a>=1/2 after one step is not needed: c_{n+1}=c_n^2/(4a_{n+1})), a >= k'/2 ... bounded by 4 f c^4/a^2
  sum=sum+I(0,up(4*f*c.b*c.b*c.b*c.b/(a.a*a.a)));
  I A(b.a<a.a?b.a:a.a,a.b);
  I K=PI/(I(2)*A);
  I E=K*(I(1)-sum);
  return dn((-(I(2)/PI)*S*E).a);
}
struct Tab{
  bool fr=false;
  V M,S;
  vector<V> T;
  void read(const char*f){
    if(string(f)=="FREE"){
      fr=true;
      return;
    }
    FILE*p=fopen(f,"r");
    int a,b;
    if(!p||fscanf(p,"%d %d",&a,&b)!=2) exit(2);
    M.resize(a);
    S.resize(b);
    for(D&x:M) if(fscanf(p,"%lf",&x)!=1) exit(2);
    for(D&x:S) if(fscanf(p,"%lf",&x)!=1) exit(2);
    T.assign(a,V(b));
    for(V&r:T) for(D&x:r) if(fscanf(p,"%lf",&x)!=1) exit(2);
    fclose(p);
    for(int k=0;k<b;k++) for(int i=1;i+1<a;i++) for(int j=0;j<i;j++){
      D w=(M[i]-M[j])/(M[a-1]-M[j]);
      T[i][k]=max(T[i][k],T[j][k]*(1-w)+T[a-1][k]*w-1e-13);
    }
  }
  // lower bound of eps_u ; table: < 40 operations on numbers < 40, error < 2e-13, 1e-11 subtracted
  D low(D x,D y,D u)const{
    if(fr) return eps0low(x,y)-u/4;
    x=fabs(x);
    y=fabs(y);
    if(x<y) swap(x,y);
    if(x+u<=0) return 0;
    D m=x>0?min(1.,y/x):0,s=u/(x+u);
    int i=upper_bound(M.begin(),M.end(),m)-M.begin()-1,k=upper_bound(S.begin(),S.end(),s)-S.begin()-1;
    i=min(max(i,0),(int)M.size()-2);
    k=min(max(k,0),(int)S.size()-2);
    D p=(m-M[i])/(M[i+1]-M[i]),q=(s-S[k])/(S[k+1]-S[k]);
    return (x+u)*((1-p)*((1-q)*T[i][k]+q*T[i][k+1])+p*((1-q)*T[i+1][k]+q*T[i+1][k+1]))-1e-11;
  }
}
;
struct Box{
  D a[2],u[2],E[2][2];
  const Tab*t;
  D v(D x,D y)const{
    x=fabs(x);
    y=fabs(y);
    D r=1e300;
    for(int k=0;k<2;k++){
      if(k&&u[1]==u[0]) break;
      D e=2*t->low(x,y,u[k]);
      for(int i=0;i<2;i++) r=min(r,(x-a[i])*(x-a[i])+(y-a[i])*(y-a[i])+e-2*E[i][k]);
    }
    return r-1e-11;
  }
}
;
// < 10 operations on numbers < 1000
// ---- contour: walks rooted at a right-going edge, weight times number of up-going edges.  The letter comes from the bond INSIDE (left of the walk).
struct Con{
  D Vs,Vw,H,Cs,Cw,X,rho,tot;
  void run(){
    rho=tot=9;
    if(X>Cs*Cw){
      D r=up(sqrt(up(X/dn(Cs*Cw))))*(1+1e-12);
      Cs=up(Cs*r);
      Cw=up(Cw*r);
    }
    if(H>=1) return;
    // passage of the dual vertex between bonds x-1 and x: vertical edge upwards has bond x-1 inside, downwards bond x ; eta=+ inside: a bond is strong iff its number (plus offset) is even
    auto strong=[&](int x,int e,int d){
      int v=(d%2)?d:e;
      int in=(v==1)?x-1:x;
      return ((in%2)+2)%2==0;
    }
    ;
    auto wt=[&](int x,int e,int d)->D{
      if(e%2==0&&d%2==0) return H;
      bool s=strong(x,e,d);
      if(e%2&&d%2) return s?Vs:Vw;
      return s?Cs:Cw;
    }
    ;
    const int mv[4][2]={{1,0},{0,1},{-1,0},{0,-1}};
    D N[8][8]={{0}};
    for(int d=0;d<4;d++) for(int e=0;e<4;e++) if((e+2)%4!=d) for(int p=0;p<2;p++) N[2*d+(p+(d%2==0))%2][2*e+p]+=wt(p,e,d);
    V v(8,1.);
    D mn=1;
    for(int it=0;it<6000;it++){
      V r(8,0.);
      D sm=0;
      for(D x:v) sm+=x;
      rho=0;
      for(int i=0;i<8;i++){
        for(int j=0;j<8;j++) r[i]+=N[i][j]*v[j];
        rho=max(rho,r[i]/v[i]);
      }
      D mx=0;
      for(int i=0;i<8;i++){
        r[i]+=1e-9*sm;
        mx=max(mx,r[i]);
      }
      mn=1e300;
      for(int i=0;i<8;i++){
        v[i]=r[i]/mx;
        mn=min(mn,v[i]);
      }
    }
    rho*=1+1e-12;
    if(rho>=0.97) return;
    // closed walks of length l through the root: <= rho^l max v/min v
    D kap=1.0001/mn;
    auto tl=[&](int L){
      return 2*kap*exp((L+1)*log(rho))*((L+2)/2.)/((1-rho)*(1-rho))*1.001;
    }
    ;
    int L=40;
    while(L<600&&tl(L)>2e-3) L+=20;
    int mm=L/2+2,nn=2*mm+1;
    size_t Z=(size_t)nn*nn;
    tot=0;
    for(int off=0;off<2;off++){
      vector<V> A(4,V(Z,0.)),U(4,V(Z,0.));
      A[0][(size_t)mm*nn+mm]=1;
      for(int l=1;l<=L;l++){
        vector<V> A2(4,V(Z,0.)),U2(4,V(Z,0.));
        int R=min(mm-1,l+1);
        for(int e=0;e<4;e++) for(int i=mm-R;i<=mm+R;i++) for(int j=mm-R;j<=mm+R;j++){
          D x=A[e][(size_t)i*nn+j];
          if(x==0) continue;
          D y=U[e][(size_t)i*nn+j];
          for(int d=0;d<4;d++) if((e+2)%4!=d){
            D q=wt(i-mm+off,e,d);
            size_t t=(size_t)(i+mv[d][0])*nn+j+mv[d][1];
            A2[d][t]+=q*x;
            U2[d][t]+=q*(y+(d==1?x:0));
          }
        }
        A.swap(A2);
        U.swap(U2);
        tot+=U[0][(size_t)mm*nn+mm];
      }
    }
    tot=(tot+tl(L))*(1+1e-9);
  }
}
;
// ---- small nu: Agmon weights; phi from Dijkstra, a posteriori cellwise gradient check with margin
static bool smallnu(const Box&B,D nu,D k1,D k2,D c,V Ts,D h,D hi,D&S,D&tot){
  int n=(int)llround(hi/h)+1,ic=(int)llround(c/h);
  V v((size_t)n*n);
  D e=0;
  for(int i=0;i<n;i++) for(int j=0;j<n;j++) v[(size_t)i*n+j]=B.v(i*h,j*h);
  int m=n-1;
  V C((size_t)m*m);
  for(int i=0;i<m;i++) for(int j=0;j<m;j++){
    D x=min(min(v[(size_t)i*n+j],v[(size_t)(i+1)*n+j]),min(v[(size_t)i*n+j+1],v[(size_t)(i+1)*n+j+1]))-h*h/2-1e-10;
    C[(size_t)i*m+j]=x;
    e=max(e,-x);
    bool A=i>=ic&&j<ic,Bq=j>=ic&&i<ic;
    if(x<k1&&!A&&!Bq) return false;
  }
  // beyond hi: V grows (hi > a+1): checked by the caller's choice hi >= a+1.4 and V(hi,.) > k1
  for(int j=0;j<n;j++) if(v[(size_t)(n-1)*n+j]-h*h/4-1e-9<=k1||B.a[1]+1.2>hi) return false;
  int P=n-ic,Q=ic+1;
  auto cell=[&](int p,int q)->D{
    return (p<0||q<0||p>=P-1||q>=Q-1)?1e300:sqrt(max(C[(size_t)(ic+p)*m+(ic-1-q)],k1)-k2);
  }
  ;
  V d((size_t)P*Q,1e300);
  typedef pair<D,int> pr;
  priority_queue<pr,vector<pr>,greater<pr>> q;
  for(int j=0;j<Q;j++){
    d[j]=0;
    q.push({0,j});
  }
  for(int i=1;i<P;i++){
    d[(size_t)i*Q]=0;
    q.push({0,i*Q});
  }
  while(!q.empty()){
    pr t=q.top();
    q.pop();
    int i=t.second/Q,j=t.second%Q;
    if(t.first>d[t.second]) continue;
    for(int a=-1;a<=1;a++) for(int b=-1;b<=1;b++){
      if(!a&&!b) continue;
      int x=i+a,y=j+b;
      if(x<0||y<0||x>=P||y>=Q) continue;
      D s;
      if(a&&b) s=cell(min(i,x),min(j,y));
      else if(a) s=min(cell(min(i,x),j-1),cell(min(i,x),j));
      else s=min(cell(i-1,min(j,y)),cell(i,min(j,y)));
      D nd=t.first+s*h*((a&&b)?1.41421356:1);
      size_t z=(size_t)x*Q+y;
      if(nd<d[z]){
        d[z]=nd;
        q.push({nd,(int)z});
      }
    }
  }
  S=1e300;
  for(int p=0;p<P-1;p++) for(int s=0;s<Q-1;s++) if(C[(size_t)(ic+p)*m+(ic-1-s)]<k1) S=min(S,min(min(d[(size_t)p*Q+s],d[(size_t)(p+1)*Q+s]),min(d[(size_t)p*Q+s+1],d[(size_t)(p+1)*Q+s+1])));
  if(S>1e299) return false;
  D th=1;
  for(int p=0;p<P-1;p++) for(int s=0;s<Q-1;s++){
    D a=d[(size_t)p*Q+s],b=d[(size_t)(p+1)*Q+s],f=d[(size_t)p*Q+s+1],g=d[(size_t)(p+1)*Q+s+1];
    if(min(min(a,b),min(f,g))>=S) continue;
    D gx=max(fabs(b-a),fabs(g-f))/h,gy=max(fabs(f-a),fabs(g-b))/h;
    D G=sqrt(gx*gx+gy*gy);
    if(G>0) th=min(th,cell(p,s)/G);
  }
  S*=th*(1-1e-9);
  if(Ts.empty()) for(D x:{3.,4.,5.,6.,7.,8.,10.,12.,15.}) if(k1-nu-e>1e-6) Ts.push_back(x/(k1-nu-e));
  tot=9;
  for(D T:Ts){
    I g=I(2)*I(S)/I(nu),K=I(k1)+I(e),F=Exp((I(nu)+I(e))*I(T)),a=Exp(-(I(k1)*I(T))),b=K*I(T)*Exp(-(I(k2)*I(T))),z=sqr(K/I(k2)),E1=Exp(-g),E2=Exp(-(I(2)*g)),E4=Exp(-(I(4)*g));
    Con c0;
    c0.Vs=c0.Vw=c0.X=Sqrt(F*(a+(b+z)*E2)).b;
    c0.H=Sqrt(F*(a+I(2)*b*E1+z*(I(2)*E1+E2+E4))).b;
    c0.Cs=c0.Cw=Sqrt(F*(a+K/I(k2)*E1)).b;
    if(max(max(c0.Vs,c0.H),c0.Cs)>.7) continue;
    c0.run();
    tot=min(tot,c0.tot);
    if(c0.rho<0.97&&c0.tot<0.5) return true;
  }
  return false;
}
int main(int argc,char**argv){
  // self test of the special functions and of the contour rule
  if(argc>1&&string(argv[1])=="test"){
    D w=0;
    for(D x:{-3.7,-1.2,-.3,0.,.4,1.7,2.9,3.1,5.,8.}){
      I e=erfcd(x),f=expd(x*7);
      if(!(e.a<=erfc(x)*(1+4e-16)+1e-300&&e.b>=erfc(x)*(1-4e-16))||!(f.a<=exp(x*7)*(1+4e-16)&&f.b>=exp(x*7)*(1-4e-16))) printf("BAD %g\n",x);
      w=max(w,max((e.b-e.a)/e.b,(f.b-f.a)/f.b));
      if(x>=0&&x<1){
        I s=Sin(I(x)),co=Cos(I(x));
        if(s.a>sin(x)+1e-16||s.b<sin(x)-1e-16||co.a>cos(x)+1e-15||co.b<cos(x)-1e-15) printf("BAD sin %g\n",x);
      }
    }
    printf("largest relative width exp, erfc %.1e ; eps0(1,1) %.17g (-4/pi=-1.2732395447351628) eps0(1,0) %.17g (-1) eps0(1.7,1.3) %.15g\n",w,eps0low(1,1),eps0low(1,0),eps0low(1.7,1.3));
    Con c;
    c.Vs=.05;
    c.Vw=.04;
    c.H=.03;
    c.Cs=.2;
    c.Cw=.05;
    c.X=0;
    c.run();
    printf("contour test: rho %.6f sum/2 %.6e (Cs^4+Cw^4 = 1.606250e-03)\n",c.rho,c.tot/2);
    D a[5];
    while(scanf("%lf %lf %lf %lf %lf",a,a+1,a+2,a+3,a+4)==5){
      c.Vs=a[0];
      c.Vw=a[1];
      c.H=a[2];
      c.Cs=a[3];
      c.Cw=a[4];
      c.X=0;
      c.run();
      printf("C %.10e %.10e\n",c.rho,c.tot);
    }
    return 0;
  }
  char tf[500];
  if(scanf("%499s",tf)!=1) return 2;
  Tab tab;
  tab.read(tf);
  int nok=0,nbad=0;
  char kind[20],id[200];
  bool verbose=argc>1&&string(argv[1])=="v";
  const D goal=argc>2?atof(argv[2]):0.45;
  // lines:  RUN id a1 a2 u1 u2  c11 c12 c13  c21.. (4 corners x 3: E = c1 + c2 nu + c3 sqrt(nu), corners (a1,u1),(a1,u2),(a2,u1),(a2,u2))  nu r T m c hi
  //         SMALL id a1 a2 u1 u2 (4 corners x 3) nu k1 k2 c T h hi        ; FREE table and c1 = NAN-free static point: X Y given as "XY X Y" instead of the 12 numbers
  while(scanf("%19s %199s",kind,id)==2){
    Box B;
    B.t=&tab;
    D ce[4][3];
    char w0[40];
    bool st=false;
    D X0=0,Y0=0;
    if(scanf("%lf %lf %lf %lf %39s",&B.a[0],&B.a[1],&B.u[0],&B.u[1],w0)!=5) return 2;
    if(string(w0)=="XY"){
      st=true;
      if(scanf("%lf %lf",&X0,&Y0)!=2) return 2;
    }
    else {
      ce[0][0]=atof(w0);
      for(int i=0;i<12;i++) if(i) if(scanf("%lf",&ce[i/3][i%3])!=1) return 2;
    }
    auto En=[&](int q,I nu)->D{
      if(st){
        // static point: eps0 from above = -(2/pi) S E(m) upper: use lower routine widened: eps0low + 1e-10 (interval width checked below 1e-11)
        D aa=B.a[q/2];
        return up(((sqr(I(X0)-I(aa))+sqr(I(Y0)-I(aa)))/I(2)).b+eps0low(X0,Y0)+1e-10);
      }
      return (I(ce[q][0])+I(ce[q][1])*nu+I(ce[q][2])*Sqrt(nu)).b;
    }
    ;
    if(B.a[0]<0){
      printf("a<0\n");
      return 2;
    }
    if(string(kind)=="SMALL"){
      D nu,k1,k2,c,T,h,hi,S=0,tot=9;
      if(scanf("%lf %lf %lf %lf %lf %lf %lf",&nu,&k1,&k2,&c,&T,&h,&hi)!=7) return 2;
      for(int q=0;q<4;q++) if(!st&&ce[q][1]<0){
        printf("coefficient\n");
        return 2;
      }
      for(int q=0;q<4;q++) B.E[q/2][q%2]=max(En(q,I(nu)),En(q,I(0)));
      bool ok=smallnu(B,nu,k1,k2,c,V(1,T),h,hi,S,tot);
      D q0=k2/k1,bt=tot;
      for(D f:{1.,.85,1.2,.7,1.45,.5}) for(int dc:{0,1,-1,2,-2,4,-4}) for(D rk:{q0,.45,.6,.75}) if(!ok){
        ok=smallnu(B,nu,f*k1,rk*f*k1,c+dc*h,V(),h,hi,S,tot);
        bt=min(bt,tot);
      }
      tot=bt;
      ok?nok++:nbad++;
      printf("SMALL %s nu<= %.17g S %.5f tot %.4f %s\n",id,nu,S,tot,ok?"OK":"FAIL");
      fflush(stdout);
      continue;
    }
    D nu,r,T,c,hi;
    int m;
    if(scanf("%lf %lf %lf %d %lf %lf",&nu,&r,&T,&m,&c,&hi)!=6) return 2;
    for(int q=0;q<4;q++){
      B.E[q/2][q%2]=En(q,I(nu));
      if(!st&&ce[q][1]<0){
        printf("coefficient\n");
        return 2;
      }
    }
    const D delta=T/(m+1),t=delta/2;
    const D dx=nu*sqrt(delta/(8*0.6));
    const int n=(int)ceil(hi/dx),W1=n>230?6:7,W2=n>230?8:10,ne=n+W2,ng=ne+W1;
    const D eta=0.55*dx*dx;
    const I Dc=I(nu)*I(nu)/I(4),It(t),Ie(eta),Idx(dx),Id(delta);
    D h=min(0.02,sqrt(0.05/T));
    int k1=(int)ceil((n*dx+0.45)/0.25),kn=(int)ceil(0.25/h);
    if(kn<13) kn=13;
    // h = 0.25/kn as binary fractions are not needed: positions are doubles, cells are between neighbouring doubles
    V z,hz;
    for(int i=56;i>k1;i--) z.push_back(-i*0.25);
    for(int i=-k1*kn;i<=k1*kn;i++) z.push_back(i==0?0.:(i*0.25)/kn);
    for(int i=k1+1;i<=56;i++) z.push_back(i*0.25);
    int nz=z.size();
    hz.assign(nz,0);
    for(int i=0;i<nz;i++) hz[i]=1.0000001*max(i?z[i]-z[i-1]:0.,i+1<nz?z[i+1]-z[i]:0.);
    V VV((size_t)nz*nz);
    D vmin=0;
    for(int i=0;i<nz;i++) for(int j=0;j<nz;j++){
      D x;
      if(z[i]<0||z[j]<0) continue;
      x=B.v(z[i],z[j]);
      VV[(size_t)i*nz+j]=x;
    }
    for(int i=0;i<nz;i++) for(int j=0;j<nz;j++){
      int a=z[i]<0?nz-1-i:i,b=z[j]<0?nz-1-j:j;
      D x=VV[(size_t)a*nz+b];
      VV[(size_t)i*nz+j]=x;
      vmin=min(vmin,x-(hz[i]*hz[i]+hz[j]*hz[j])/4-1e-10);
    }
    const D KA[6]={0.05,0.5,1.2,2.5,5,10};
    const size_t G=(size_t)ng*ng;
    V al(G,-1e300),be1(G),be2(G),ka(G);
    const D amax=B.a[1];
    const D hx=n*dx,so=max(0.05,2*(hx-amax)-2.);
    D Vo=1e300;
    for(int i=0;i<nz;i++) for(int j=0;j<nz;j++) Vo=min(Vo,VV[(size_t)i*nz+j]-(hz[i]*hz[i]+hz[j]*hz[j])/4-so*(fabs(z[i])-hx));
    Vo-=1e-9;
    for(int gi=0;gi<ng;gi++) for(int gj=0;gj<ng;gj++){
      D g1=(gi+.5)*dx,g2=(gj+.5)*dx,d=0.04;
      size_t q=(size_t)gi*ng+gj;
      if(max(gi,gj)>=n){
        bool f=gi>=n;
        al[q]=Vo+so*(((f?gi:gj)+.5)*dx-hx)-1e-12;
        be1[q]=f?so:0;
        be2[q]=f?0:so;
        ka[q]=0;
        continue;
      }
      D l1=max(g1-d,0.),l2=max(g2-d,0.);
      D s1=(B.v(g1+d,g2)-B.v(l1,g2))/(g1+d-l1),s2=(B.v(g1,g2+d)-B.v(g1,l2))/(g2+d-l2),v0=B.v(g1,g2),best=-1e300;
      for(int ik=0;ik<6;ik++){
        D k=KA[ik],lo=1e300;
        for(int i=0;i<nz;i++){
          D A=-s1*(z[i]-g1)+(k/2)*(z[i]-g1)*(z[i]-g1)-(1+k/2)*hz[i]*hz[i]/4;
          const D*Vi=&VV[(size_t)i*nz];
          D lo1=1e300;
          for(int j=0;j<nz;j++){
            D x=z[j]-g2;
            D w=Vi[j]-s2*x+(k/2)*x*x-(1+k/2)*hz[j]*hz[j]/4;
            lo1=w<lo1?w:lo1;
          }
          lo=min(lo,lo1+A);
        }
        // numbers below 5000, < 20 operations: error < 2e-11
        D sc=lo-k*nu*nu*delta/4;
        if(sc>best){
          best=sc;
          al[q]=lo-1e-9;
          ka[q]=k;
        }
        if(best>v0-4e-4-0.1*max(v0-.5,0.)) break;
      }
      be1[q]=s1;
      be2[q]=s2;
    }
    D C0=-1e300,bm=0,am=-1e300,amn=0;
    for(int q=0;q<4;q++) C0=max(C0,2*B.E[q/2][q%2]+B.u[q%2]/2);
    for(size_t q=0;q<G;q++){
      bm=max(bm,max(fabs(be1[q]),fabs(be2[q])));
      am=max(am,al[q]);
      amn=min(amn,al[q]);
    }
    bool far=true;
    for(D x=14;x<600;x+=.25) if((x-amax)*(x-amax)-2*(x+.25)-(1+2*amax)-C0-am-2*bm*(x+.25+ng*dx)<=1e-3) far=false;
    // beyond 600 the quadratic term wins (slopes < 100)
    if(bm>100) far=false;
    const int o=2*W1+1,oo=2*W2+1;
    const I r2=I(1)/(I(4)*PI*Dc*It);
    // upper bounds of the one-coordinate kernels
    auto ker=[&](D b,D k,V&out,int R){
      int s=2*R+1;
      if(k==0){
        I P=I(1)/(Dc*It)+I(1)/Ie,f=r2/Sqrt(Ie*P),cc=I(b)*I(b)*Dc*It*It*It/I(6);
        for(int i=0;i<s;i++) for(int j=0;j<s;j++){
          I y=I(i-R)*Idx,y2=I(j-R)*Idx,L=(y+y2)/(I(2)*Dc*It)-I(b)*It;
          out[i*s+j]=(f*Exp(-((sqr(y)+sqr(y2))/(I(4)*Dc*It))-I(b)*It*(y+y2)/I(2)+cc+sqr(L)/(I(2)*P))).b;
        }
        return;
      }
      I Om=Sqrt(I(2)*Dc*I(k)),sn=Sin(Om*It),co=Cos(Om*It),w0=I(b)/I(k),A=Om/(I(4)*Dc*sn),P=I(4)*A*co+I(1)/Ie,f=A/PI/Sqrt(Ie*P),c1=sqr(w0)/(I(2)*Ie)+It*I(b)*I(b)/I(k);
      for(int i=0;i<s;i++) for(int j=0;j<s;j++){
        I y=I(i-R)*Idx-w0,y2=I(j-R)*Idx-w0,L=I(2)*A*(y+y2)-w0/Ie;
        out[i*s+j]=(f*Exp(sqr(L)/(I(2)*P)-A*co*(sqr(y)+sqr(y2))-c1)).b;
      }
    }
    ;
    // Poisson factors: variance of y between two kernels >= 1/(1/(Dc t)) (the cosine kernels are flatter)
    I ev=I(2)*Exp(-(I(2)*PI*PI*Dc*It/(Idx*Idx)))*I(1.02),ee=I(2)*Exp(-(I(2)*PI*PI*Ie/(Idx*Idx)))*I(1.02),cs=I(1)/(sqr(I(1)-ev)*sqr(I(1)-ee)),dx4=sqr(Idx)*sqr(Idx);
    auto fo=[](int i){
      return i<0?-1-i:i;
    }
    ;
    const size_t NR=(size_t)ne*ne;
    vector<float> M(NR*oo*oo,0.f);
    V k1v(o*o),k2v(o*o);
    const size_t row1=(size_t)ne*oo*oo;
    vector<V> buf(o);
    // buf[y1 mod o]: rows with left index y1, complete after gi = y1 + W1
    for(V&x:buf) x.assign(row1,0.);
    auto flush=[&](int y1){
      if(y1<0||y1>=ne) return;
      V&x=buf[y1%o];
      float*F=&M[(size_t)y1*row1];
      for(size_t k=0;k<row1;k++){
        D v=x[k]*(1+1e-13)+1e-290;
        float f=(float)v;
        if((D)f<v||f==0.f) f=nextafterf(f,HUGE_VALF);
        F[k]=f;
        x[k]=0;
      }
    }
    ;
    for(int gi=-W1;gi<ng+W1;gi++){
      if(gi<ng) for(int gj=-W1;gj<ng;gj++){
        size_t q=(size_t)fo(gi)*ng+fo(gj);
        ker(gi<0?-be1[q]:be1[q],ka[q],k1v,W1);
        ker(gj<0?-be2[q]:be2[q],ka[q],k2v,W1);
        D w=(Exp(-(Id*I(al[q])))*dx4*cs).b;
        for(int i=0;i<o;i++){
          int y1=gi+i-W1;
          if(y1<0||y1>=ne) continue;
          for(int j=0;j<o;j++){
            int y2=gj+j-W1;
            if(y2<0||y2>=ne) continue;
            D*Mr=&buf[y1%o][(size_t)y2*oo*oo];
            for(int a=0;a<o;a++){
              int e1=a-i;
              if(abs(e1)>W2) continue;
              D w1=w*k1v[i*o+a];
              for(int b=0;b<o;b++){
                int e2=b-j;
                if(abs(e2)>W2) continue;
                Mr[(e1+W2)*oo+e2+W2]+=w1*k2v[j*o+b];
              }
            }
          }
        }
      }
      flush(gi-W1);
    }
    // row y1 receives lattice points gi with |gi-y1| <= W1 : complete now
    D tail;
    { int R=5*W1,s=2*R+1;
    V kk((size_t)s*s);
    ker(-bm,10,kk,R);
    D ws=0,wb=0;
    for(int i=-R;i<=R;i++) for(int j=-R;j<=R;j++){
      D x=kk[(i+R)*s+j+R];
      ws+=x;
      if(abs(i)>W1||abs(j)>W1||abs(i-j)>W2) wb+=x;
    }
    I d2=sqr(Idx);
    tail=8.2*(I(ws)*d2*I(wb)*d2*Exp(-(Id*I(amn)))*cs).b+1e-100;
  }
  D ring=0;
  for(int i=0;i<ne;i++) for(int j=0;j<ne;j++) if(max(i,j)>=n){
    D s=0;
    const float*Mr=&M[((size_t)i*ne+j)*oo*oo];
    for(int k=0;k<oo*oo;k++) s+=Mr[k];
    ring=max(ring,s*(1+2e-13));
  }
  D mass=max(ring+tail,(Exp(-(Id*I(Vo))+I(so)*I(so)*I(nu)*I(nu)*Id*Id*Id/I(4))*cs).b)*(1+1e-12);
  const int np=ne+2*W2;
  V pad((size_t)np*np),tmp(NR);
  const D F1=1+2e-13;
  auto step=[&](V&p,D&po){
    D st0=po,mx=0;
    for(int i=0;i<ne;i++) for(int j=0;j<ne;j++){
      D x=p[(size_t)i*ne+j];
      mx=max(mx,x);
      if(max(i,j)>=n-W1-W2) st0=max(st0,x);
    }
    for(int i=0;i<np;i++) for(int j=0;j<np;j++){
      int a=fo(i-W2),b=fo(j-W2);
      pad[(size_t)i*np+j]=(a>=ne||b>=ne)?po:p[(size_t)a*ne+b];
    }
    const int BL=16;
    int nb=(ne+BL-1)/BL;
    V bm2((size_t)nb*nb,po);
    for(int i=0;i<ne;i++) for(int j=0;j<ne;j++){
      D&rr=bm2[(size_t)(i/BL)*nb+j/BL];
      rr=max(rr,p[(size_t)i*ne+j]);
    }
    for(int i=0;i<ne;i++) for(int j=0;j<ne;j++){
      const float*Mr=&M[((size_t)i*ne+j)*oo*oo];
      D s=0;
      for(int a=0;a<oo;a++){
        const D*q=&pad[(size_t)(i+a)*np+j];
        for(int b=0;b<oo;b++) s+=Mr[a*oo+b]*q[b];
      }
      D lm=po;
      for(int a=max(0,i/BL-3);a<=min(nb-1,i/BL+3);a++) for(int b=max(0,j/BL-3);b<=min(nb-1,j/BL+3);b++) lm=max(lm,bm2[(size_t)a*nb+b]);
      tmp[(size_t)i*ne+j]=(s+tail*lm+1e-30*mx)*F1+1e-290;
    }
    p.swap(tmp);
    po=((mass+tail)*st0+1e-30*mx)*F1;
  }
  ;
  I s2=I(2)*Dc*It,rt=Sqrt(I(2)*s2);
  auto mk=[&](char cl){
    V Q((size_t)ne*(ne+1),0.0);
    for(int i=0;i<ne;i++) for(int j=-ne-80;j<ne+80;j++){
      I y=(I(i)+I(.5))*Idx,y2=(I(j)+I(.5))*Idx,df=y-y2,g=Exp(-(sqr(df)/(I(4)*s2)))/Sqrt(I(4)*PI*s2)*Idx;
      if(g.b<1e-60) {
        Q[(size_t)i*(ne+1)+min(fo(j),ne)]+=g.b;
        continue;
      }
      I mid=(y+y2)/I(2),U=Erfc((I(c)-mid)/rt)/I(2),L=Erfc((I(c)+mid)/rt)/I(2),f(1);
      if(cl=='S') f=U+L;
      if(cl=='W'){
        f=Erfc((mid-I(c))/rt)/I(2)-L;
        if(f.b<0) f.b=0;
        f.b+=1e-18;
      }
      Q[(size_t)i*(ne+1)+min(fo(j),ne)]+=(g*f).b;
    }
    for(D&x:Q) x=x*F1+1e-290;
    return Q;
  }
  ;
  // variance of the bridge at its middle: s2/2, so P(x>c)=erfc((c-mid)/sqrt(s2))/2 : rt must be sqrt(s2)
  rt=Sqrt(s2);
  V QS=mk('S'),QW=mk('W'),QF=mk('F');
  const D pf=(I(1)/sqr(I(1)-ev)).b;
  auto proj=[&](char A,char Bc,V&p,D&po){
    const V&Q1=A=='S'?QS:A=='W'?QW:QF,&Q2=Bc=='S'?QS:Bc=='W'?QW:QF;
    D st0=po,mx=0;
    for(int i=0;i<ne;i++) for(int j=0;j<ne;j++){
      mx=max(mx,p[(size_t)i*ne+j]);
      if(max(i,j)>=n-W1-W2) st0=max(st0,p[(size_t)i*ne+j]);
    }
    V a((size_t)ne*(ne+1),0.0);
    for(int i=0;i<ne;i++) for(int k=0;k<=ne;k++){
      D q=Q1[(size_t)i*(ne+1)+k];
      for(int j=0;j<=ne;j++) a[(size_t)i*(ne+1)+j]+=q*((k==ne||j==ne)?po:p[(size_t)k*ne+j]);
    }
    for(int i=0;i<ne;i++) for(int j=0;j<ne;j++){
      D s=0;
      for(int k=0;k<=ne;k++) s+=a[(size_t)i*(ne+1)+k]*Q2[(size_t)j*(ne+1)+k];
      tmp[(size_t)i*ne+j]=(s*pf+1e-30*mx)*(1+1e-12)+1e-290;
    }
    p.swap(tmp);
    po=(st0*pf+1e-30*mx)*F1;
  }
  ;
  const char*nm[6]={"SSSS","WWWW","SWWS","SSFW","WWFS","SSWW"};
  D w[6];
  I lg2=I(2)*I(nu)*I(T)-I(2)*Id*I(vmin);
  // two slabs: zero point and dropped window
  auto growth=[&](D q)->D{
    D de=0;
    if(!st) for(int s=0;s<4;s++){
      I lo=I(nu)/I(q);
      I y1=I(ce[s][0])+I(ce[s][1])*lo+I(ce[s][2])*Sqrt(lo),y2=I(ce[s][0])+I(ce[s][1])*I(nu)+I(ce[s][2])*Sqrt(I(nu));
      de=max(de,(y1-y2).b);
    }
    return Exp(I(T)*((I(q)-I(1))*I(nu)+(I(q)*I(q)-I(1))*I(-vmin)+I(2)*I(q)*I(q)*I(de))/I(2)).b;
  }
  ;
  for(int k=0;k<6;k++){
    const char*q=nm[k];
    bool two=k>1;
    V p(NR,1.0);
    D po=1e-13,L=1e300,old=0;
    for(int i=0;i<ne;i++) for(int j=0;j<ne;j++) p[(size_t)i*ne+j]=exp(-max(al[(size_t)i*ng+j],0.)/nu)+1e-13;
    for(int it=0;it<20;it++){
      V p0=p;
      D po0=po;
      for(int s=0;s<m;s++) step(p,po);
      proj(q[2],q[3],p,po);
      if(two){
        for(int s=0;s<m;s++) step(p,po);
        proj(q[0],q[1],p,po);
      }
      L=po/po0;
      D mx=0;
      for(size_t i=0;i<NR;i++){
        L=max(L,p[i]/p0[i]);
        mx=max(mx,p[i]);
      }
      for(size_t i=0;i<NR;i++) p[i]=max(p[i]/mx,1e-13);
      po=max(po/mx,1e-13);
      if(it&&fabs(L/old-1)<3e-3) break;
      old=L;
    }
    I W=two?I(up(L))*Exp(lg2):sqr(I(up(L)))*Exp(lg2);
    w[k]=Sqrt(Sqrt(W)).b;
  }
  // Lambda^(1/4)
  Con co;
  D gr=1;
  auto sumat=[&](D q){
    gr=growth(q);
    D z[6];
    for(int k=0;k<6;k++) z[k]=(I(w[k])*I(gr)).b;
    co.Vs=z[0];
    co.Vw=z[1];
    co.H=z[2];
    co.Cs=z[3];
    co.Cw=z[4];
    co.X=z[5];
    co.run();
    return co.rho<0.97&&co.tot<goal;
  }
  ;
  if(r<=0){
    r=1;
    if(sumat(1)){
      D lo=1,hi=3;
      for(int it=0;it<12;it++){
        D mi=(lo+hi)/2;
        if(sumat(mi)) lo=mi;
        else hi=mi;
      }
      r=lo;
    }
  }
  sumat(r);
  struct rusage ru;
  getrusage(RUSAGE_SELF,&ru);
  bool ok=far&&co.rho<0.97&&co.tot<0.5;
  ok?nok++:nbad++;
  printf("RUN %s nu %.17g r %.17g Vs %.4f Vw %.4f H %.4f Cs %.4f Cw %.4f X %.4f rho %.4f tot %.4f %s",id,nu,r,co.Vs,co.Vw,co.H,co.Cs,co.Cw,co.X,co.rho,co.tot,ok?"OK":"FAIL");
  if(verbose) printf(" | n %d vmin %.1e tail %.1e mass %.2f grow %.4f rss %.0f",n,vmin,tail,mass,gr,ru.ru_maxrss/(ru.ru_maxrss>50000000?1e6:1e3));
  printf("\n");
  fflush(stdout);
}
printf("RESULT certified %d OK %d FAIL %s\n",nok,nbad,nbad?"BAD":"PASS");
return nbad?1:0;
}
