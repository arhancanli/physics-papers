// REF4: an independent program for Lemma B (disc field, two-sided), written 1 Jan 2027 without code from quad8/cone8/ref3.
// What is different: directions are single Riccati functions q in two charts, (q,1) or (1,q), |q|<=1; no Taylor model with a truncated tail, but second order automatic
// differentiation in ball arithmetic, f(v)=f(0)+grad f(0) v + (second coefficients somewhere in the box) (Lagrange remainder); every source cell is cut into the
// boxes that really go to one target cell; the integrand is log|Ac^t'| - log|c'^t'| + log||c'|| - log||c|| (T keeps the measure, so the last two cancel; they make it
// independent of the chart); the disc recursion is solved on stored numbers sup|g/a|, sup|d/a|, sup|b/a| of the frame matrix [c' t']^-1 A [c t] = [a b; g d].
// Ball = complex centre + radius; every product and sum adds eps * sizes, eps = 1e-14 (at least 5 times what is needed).
// usage: ref4 E De s NX NY TL lam dlam w dw P      env MB; WRONG=1 changes the sign of the second term of Ac, At (must fail); DAMAGE=1 halves the radii at the end (must fail)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstdint>
#include <vector>
#include <map>
#include <algorithm>
#include <sys/resource.h>
using std::vector; using std::max; using std::min;
static const double PI2=6.283185307179586477, EP=1e-14, UPF=1+1e-14;
struct C{double x,y;}; static inline C operator+(C a,C b){return{a.x+b.x,a.y+b.y};} static inline C operator-(C a,C b){return{a.x-b.x,a.y-b.y};}
static inline C operator*(C a,C b){return{a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x};} static inline C operator*(double k,C a){return{k*a.x,k*a.y};}
static inline double ab(C a){return std::sqrt(a.x*a.x+a.y*a.y);} static inline C inv(C a){double d=a.x*a.x+a.y*a.y;return{a.x/d,-a.y/d};}
static const int I_[10]={0,1,2,3,1,1,1,2,2,3},J_[10]={0,0,0,0,1,2,3,2,3,3};
static double E0,De,s,lam,dlam,w,dw,ep,em; static int P,WRONG=0;
// ---------- plain data (no rigour needed: any field is allowed) ----------
struct D{C c[10];};
static D mulD(const D&p,const D&q){D t;t.c[0]=p.c[0]*q.c[0];for(int k=1;k<10;k++){t.c[k]=p.c[0]*q.c[k]+p.c[k]*q.c[0];if(k>3){t.c[k]=t.c[k]+p.c[I_[k]]*q.c[J_[k]];if(I_[k]!=J_[k])t.c[k]=t.c[k]+p.c[J_[k]]*q.c[I_[k]];}}return t;}
static D invD(const D&f){D g;C h=inv(f.c[0]);g.c[0]=h;C h2=h*h,h3=h2*h;for(int k=1;k<10;k++){g.c[k]=(-1.)*(f.c[k]*h2);if(k>3)g.c[k]=g.c[k]+(I_[k]==J_[k]?1.:2.)*(f.c[I_[k]]*f.c[J_[k]]*h3);}return g;}
static void direction(double x,double y,bool past,D&q,int&ch){for(auto&z:q.c)z={0,0};q.c[0]={.3,.1};ch=1;
  for(int j=P;j>=(past?1:0);j--){double m=past?-j:j,X=past?x-std::fmod(j*y-.5*j*(j+1.)*w,1.):x+std::fmod(j*y+.5*j*(j-1.)*w,1.),co=std::cos(PI2*X),si=std::sin(PI2*X);
    C Z={lam*co*(ep+em),lam*si*(em-ep)},Z1={-PI2*lam*si*(ep+em),PI2*lam*co*(em-ep)},Z2=(-PI2*PI2/2)*Z;D V;V.c[0]=Z;V.c[0].x-=E0;V.c[1]=Z1;V.c[2]=m*Z1;V.c[3]={-1,0};V.c[4]=Z2;V.c[5]=(2*m)*Z2;V.c[6]={0,0};V.c[7]=(m*m)*Z2;V.c[8]=V.c[9]={0,0};
    if(ch==1){D d;for(int k=0;k<10;k++)d.c[k]=V.c[k]-q.c[k];if(ab(d.c[0])>=1)q=invD(d);else{q=d;ch=0;}}
    else{D n=mulD(V,q);n.c[0].x-=1;if(ab(n.c[0])>=ab(q.c[0])){q=mulD(q,invD(n));ch=1;}else q=mulD(n,invD(q));}}
  if(!past)ch=1-ch;} // future: the recursion runs on the swapped vector.  ch=1: (1,q), ch=0: (q,1)
// ---------- balls ----------
struct B{double x,y,r;}; static inline double au(const B&b){return std::sqrt(b.x*b.x+b.y*b.y)*UPF;} static inline double upb(const B&b){return (au(b)+b.r)*UPF;}
template<int N>struct J{B c[N];bool one;};
template<int N>static J<N> zero(){J<N> z;for(auto&b:z.c)b={0,0,0};z.one=false;return z;}
template<int N>static J<N> unit(){J<N> z=zero<N>();z.c[0].x=1;z.one=true;return z;}
template<int N>static J<N> mul(const J<N>&p,const J<N>&q){if(p.one)return q;if(q.one)return p;double a[N],b[N];for(int k=0;k<N;k++){a[k]=au(p.c[k]);b[k]=au(q.c[k]);}J<N> t;t.one=false;
  auto acc=[&](int k,int i,int j){const B&u=p.c[i],&v=q.c[j];t.c[k].x+=u.x*v.x-u.y*v.y;t.c[k].y+=u.x*v.y+u.y*v.x;t.c[k].r+=a[i]*v.r+u.r*(b[j]+v.r)+EP*a[i]*b[j];};
  for(int k=0;k<N;k++){t.c[k]={0,0,0};acc(k,0,k);if(k){acc(k,k,0);if(k>3){acc(k,I_[k],J_[k]);if(I_[k]!=J_[k])acc(k,J_[k],I_[k]);}}t.c[k].r*=UPF;}return t;}
static inline B addb(const B&u,double k,const B&v){B z={u.x+k*v.x,u.y+k*v.y,0};z.r=(u.r+std::fabs(k)*v.r+EP*(std::fabs(u.x)+std::fabs(u.y)+std::fabs(k)*(std::fabs(v.x)+std::fabs(v.y))))*UPF;return z;}
static inline B mulb(const B&u,const B&v){double a=au(u),b=au(v);return{u.x*v.x-u.y*v.y,u.x*v.y+u.y*v.x,(a*v.r+u.r*(b+v.r)+EP*a*b)*UPF};}
template<int N>static J<N> lin(const J<N>&p,double k,const J<N>&q){J<N> z;z.one=false;for(int i=0;i<N;i++)z.c[i]=addb(p.c[i],k,q.c[i]);return z;}
static bool invb(const B&f,B&h){double a=std::sqrt(f.x*f.x+f.y*f.y)*(1-1e-14);if(!(a>f.r*1.0000001)||!(a>1e-9))return false;double d=f.x*f.x+f.y*f.y;h={f.x/d,-f.y/d,(f.r/(a*(a-f.r))+EP/a)*(1+1e-12)};return true;}
template<int N>static bool invJ(const J<N>&f,J<N>&g){B h;if(!invb(f.c[0],h))return false;B h2=mulb(h,h),h3=mulb(h2,h);g.one=false;g.c[0]=h;for(int k=1;k<N;k++){g.c[k]=mulb(f.c[k],h2);g.c[k].x=-g.c[k].x;g.c[k].y=-g.c[k].y;
  if(k>3)g.c[k]=addb(g.c[k],I_[k]==J_[k]?1:2,mulb(mulb(f.c[I_[k]],f.c[J_[k]]),h3));}return true;}
// field polynomial at (X0+-ex, Y0+-ey) and over the box HX,HY,De; shear: X=X0+a+b, Y=Y0+b, else X=X0+a, Y=Y0+b
static void pull(const float*d,double X,double ex,double Y,double ey,double HX,double HY,bool shear,J<4>&c,J<10>&b){C q[10];double n[10];for(int k=0;k<10;k++){q[k]={d[2*k],d[2*k+1]};n[k]=ab(q[k])*UPF;}double x=std::fabs(X)+ex,y=std::fabs(Y)+ey;
  C p0=q[0]+X*(q[1]+X*q[4]+Y*q[5])+Y*(q[2]+Y*q[7]),px=q[1]+(2*X)*q[4]+Y*q[5],py=q[2]+X*q[5]+(2*Y)*q[7],pe=q[3]+X*q[6]+Y*q[8];
  B b0={p0.x,p0.y,(ex*(n[1]+2*n[4]*x+n[5]*y)+ey*(n[2]+n[5]*x+2*n[7]*y)+EP*(n[0]+x*(n[1]+x*n[4]+y*n[5])+y*(n[2]+y*n[7])))*UPF},bx={px.x,px.y,(ex*2*n[4]+ey*n[5]+EP*(n[1]+2*x*n[4]+y*n[5]))*UPF},
    by={py.x,py.y,(ex*n[5]+ey*2*n[7]+EP*(n[2]+x*n[5]+2*y*n[7]))*UPF},be={pe.x,pe.y,(ex*n[6]+ey*n[8]+EP*(n[3]+x*n[6]+y*n[8]))*UPF};
  auto put=[&](B*o,const B&v0,const B&vx,const B&vy,const B&ve){o[0]=v0;o[1]=vx;o[2]=shear?addb(vx,1,vy):vy;o[3]=ve;};put(c.c,b0,bx,by,be);c.one=false;
  B v0=b0,vx=bx,vy=by,ve=be;v0.r=(v0.r+upb(bx)*HX+upb(by)*HY+upb(be)*De+n[4]*HX*HX+n[5]*HX*HY+n[6]*HX*De+n[7]*HY*HY+n[8]*HY*De+n[9]*De*De)*UPF;vx.r=(vx.r+2*n[4]*HX+n[5]*HY+n[6]*De)*UPF;vy.r=(vy.r+n[5]*HX+2*n[7]*HY+n[8]*De)*UPF;ve.r=(ve.r+n[6]*HX+n[8]*HY+2*n[9]*De)*UPF;
  put(b.c,v0,vx,vy,ve);b.one=false;auto K=[&](int k,C z,double sz){b.c[k]={z.x,z.y,EP*sz};};
  if(shear){K(4,q[4],n[4]);K(5,2*q[4]+q[5],2*n[4]+n[5]);K(6,q[6],n[6]);K(7,q[4]+q[5]+q[7],n[4]+n[5]+n[7]);K(8,q[6]+q[8],n[6]+n[8]);K(9,q[9],n[9]);}else for(int k=4;k<10;k++)K(k,q[k],n[k]);}
static void potential(double x,double A,J<4>&c,J<10>&b){double S=ep+em,co=std::cos(PI2*x),si=std::sin(PI2*x),R=1e-13*S,M3=(lam+dlam)*S*PI2*PI2*PI2;C Z={co*S,si*(em-ep)},Z1={-PI2*si*S,PI2*co*(em-ep)};
  c=zero<4>();c.c[0]={lam*Z.x-E0,lam*Z.y,dlam*S+R+1e-15*std::fabs(E0)};c.c[1]={lam*Z1.x,lam*Z1.y,(dlam*S+R)*PI2};c.c[3]={-1,0,0};b=zero<10>();for(int k=0;k<4;k++)b.c[k]=c.c[k];b.c[4]={-PI2*PI2/2*lam*Z.x,-PI2*PI2/2*lam*Z.y,(dlam*S+R)*PI2*PI2/2*UPF};
  double q=upb(b.c[4]);b.c[0].r=(b.c[0].r+upb(c.c[1])*A+q*A*A+M3*A*A*A/6+De)*UPF;b.c[1].r=(b.c[1].r+2*q*A+M3*A*A/2)*UPF;b.c[4].r=(b.c[4].r+M3*A/2)*UPF;}
struct Vec4{J<4> u,v;};struct Vec10{J<10> u,v;};
static double sup(const J<4>&c,const J<10>&b,const double*g){double z=upb(c.c[0]);for(int k=1;k<4;k++)z+=upb(c.c[k])*g[k];for(int k=4;k<10;k++)z+=upb(b.c[k])*g[k];return z*UPF;}
struct Poly{double c[10],err,a,b,g[10];}; // quadratic in (v - v*), error on the box g
static bool addlog(Poly&p,double k,const J<4>&c,const J<10>&b){B h,H;if(!invb(c.c[0],h)||!invb(b.c[0],H))return false;double m=std::sqrt(c.c[0].x*c.c[0].x+c.c[0].y*c.c[0].y),l=std::log(m),q=std::fabs(k);p.c[0]+=k*l;p.err+=q*(c.c[0].r/(m*(1-1e-13)-c.c[0].r)*(1+1e-12)+2e-14*(1+std::fabs(l)));
  for(int i=1;i<4;i++){B z=mulb(c.c[i],h);p.c[i]+=k*z.x;p.err+=q*(z.r+EP*std::fabs(z.x))*p.g[i];}B u[4];for(int i=1;i<4;i++)u[i]=mulb(b.c[i],H);
  for(int i=4;i<10;i++){B z=addb(mulb(b.c[i],H),I_[i]==J_[i]?-.5:-1.,mulb(u[I_[i]],u[J_[i]]));p.c[i]+=k*z.x;p.err+=q*(z.r+EP*std::fabs(z.x))*p.g[i];}return true;}
struct F{float q[2][20];unsigned char ch[2];}; struct Row{vector<F> f;long use;};
static int NX,NY;static double hx,hy;static vector<unsigned char> M;static vector<uint32_t> st;static std::map<int,Row> cache;static long clk=0;
static const F*row(int k){auto it=cache.find(k);if(it==cache.end()){while(cache.size()>8){auto o=cache.begin();for(auto i=cache.begin();i!=cache.end();++i)if(i->second.use<o->second.use)o=i;cache.erase(o);}
    Row&R=cache[k];long a=(long)k*NX;R.f.resize(st[a+NX]-st[a]);for(int i=0;i<NX;i++){int m=M[a+i];for(int v=0;v<m;v++)for(int u=0;u<m;u++){F&f=R.f[st[a+i]-st[a]+v*m+u];for(int h=0;h<2;h++){D q;int c;direction((i+(u+.5)/m)*hx,(k+(v+.5)/m)*hy,h==0,q,c);f.ch[h]=c;for(int t=0;t<10;t++){f.q[h][2*t]=q.c[t].x;f.q[h][2*t+1]=q.c[t].y;}}}}
    it=cache.find(k);}it->second.use=++clk;return it->second.f.data();}
template<int N>static void vec(const J<N>&q,int ch,J<N>&u,J<N>&v){if(ch){u=unit<N>();v=q;}else{u=q;v=unit<N>();}}
template<int N>static J<N> conjn(const J<N>&q){J<N> c=q;for(auto&b:c.c)b.y=-b.y;J<N> n=mul(q,c);n.c[0]=addb(n.c[0],1,B{1,0,0});return n;} // 1+|q|^2
struct Pair{uint32_t to;float g1,g2,g3;};static vector<Pair*> CH;static size_t np=0;static void push(Pair p){if((np>>18)>=CH.size())CH.push_back((Pair*)malloc(sizeof(Pair)<<18));CH[np>>18][np&262143]=p;np++;}
static double peak(){rusage r;getrusage(RUSAGE_SELF,&r);
#ifdef __APPLE__
  return r.ru_maxrss/1e6;
#else
  return r.ru_maxrss/1e3;
#endif
}
static inline float fu(double v){return (float)(v*(1+3e-7)+1e-30);}
int main(int n,char**v){if(n<12)return 2;E0=atof(v[1]);De=atof(v[2])+1e-12;s=atof(v[3]);NX=atoi(v[4]);NY=atoi(v[5]);double TL=atof(v[6]);lam=atof(v[7]);dlam=atof(v[8])+1e-13;w=atof(v[9]);dw=atof(v[10])+1e-13;P=atoi(v[11]);ep=std::exp(s);em=std::exp(-s);
  double MB=getenv("MB")?atof(getenv("MB")):280;WRONG=getenv("WRONG")?1:0;double sg=WRONG?1:-1;hx=1./NX;hy=1./NY;long NB=(long)NX*NY;M.resize(NB);st.resize(NB+1);uint64_t N=0;int mx=0;double mang=9;
  for(long q=0;q<NB;q++){D c,t;int cc,ct;double x=(q%NX+.5)*hx,y=(q/NX+.5)*hy;direction(x,y,true,c,cc);direction(x,y,false,t,ct);double mi=9;for(int i=-1;i<=1;i++)for(int j=-1;j<=1;j++)for(int k=-1;k<=1;k++){double u[4]={1,i*hx/2,j*hy/2,k*De};C qc={0,0},qt={0,0};for(int l=0;l<10;l++){double z=u[I_[l]]*u[J_[l]];if(l<4)z=u[l];qc=qc+z*c.c[l];qt=qt+z*t.c[l];}
      C d=cc?(ct?qt-qc:C{1,0}-qc*qt):(ct?qc*qt-C{1,0}:qc-qt);mi=min(mi,ab(d));}
    double li=(ab(c.c[1])+ab(t.c[1]))*hx/2+(ab(c.c[2])+ab(t.c[2]))*hy/2;int m=(int)std::ceil(li/(TL*(mi+1e-9)));m=max(1,min(m,24));M[q]=m;mx=max(mx,m);st[q]=(uint32_t)N;N+=m*m;}st[NB]=(uint32_t)N;
  if(N*100./1e6>MB){printf("REF4 E=%s N %llu too many FAIL\n",v[1],(unsigned long long)N);return 8;}
  vector<unsigned short> cnt(N);double lo=0,hi=0,sl=0;long bad=0;double why[4]={0,0,0,0};vector<Poly> ps;vector<double> area;
  for(int k=0;k<NY&&!bad;k++){double rl=0,rh=0,rs=0;const F*src=row(k);for(int i=0;i<NX;i++){long bn=(long)k*NX+i;int m=M[bn];double A=hx/2/m*(1+1e-12),Bb=hy/2/m*(1+1e-12);
    for(int vv=0;vv<m;vv++)for(int uu=0;uu<m;uu++){const F&f=src[st[bn]-st[(long)k*NX]+vv*m+uu];uint32_t id=st[bn]+vv*m+uu;double xc=(i+(uu+.5)/m)*hx,yc=(k+(vv+.5)/m)*hy;size_t p0=np;ps.clear();area.clear();
      double Xl=(xc+yc-A-Bb)*NX-1e-7,Xh=(xc+yc+A+Bb)*NX+1e-7,Yl=(yc+w-Bb-dw)*NY-1e-7,Yh=(yc+w+Bb+dw)*NY+1e-7;
      for(int kk=(int)std::floor(Yl);kk<=(int)std::floor(Yh);kk++){int km=((kk%NY)+NY)%NY;const F*tr=row(km);row(k);for(int ii=(int)std::floor(Xl);ii<=(int)std::floor(Xh);ii++){int im=((ii%NX)+NX)%NX;long nb=(long)km*NX+im;int mm=M[nb];double A1=hx/2/mm*(1+1e-12)+1e-10,B1=hy/2/mm*(1+1e-12)+1e-10;
        int u0=max(0,(int)std::floor((Xl-ii)*mm-1e-6)),u1=min(mm-1,(int)std::floor((Xh-ii)*mm+1e-6)),w0=max(0,(int)std::floor((Yl-kk)*mm-1e-6)),w1=min(mm-1,(int)std::floor((Yh-kk)*mm+1e-6));
        for(int q=w0;q<=w1;q++)for(int u=u0;u<=u1;u++){double al=xc+yc-(ii+(u+.5)/mm)*hx,be=yc+w-(kk+(q+.5)/mm)*hy;double b0=max(-Bb,-be-B1-dw),b1=min(Bb,-be+B1+dw);if(b0>b1)continue;double a0=max(-A,-al-A1-b1),a1=min(A,-al+A1-b0);if(a0>a1)continue;
          const F&t=tr[st[nb]-st[(long)km*NX]+q*mm+u];Poly p;for(double&z:p.c)z=0;p.err=0;p.a=(a0+a1)/2;p.b=(b0+b1)/2;double ga=(a1-a0)/2*(1+1e-10)+1e-15,gb=(b1-b0)/2*(1+1e-10)+1e-15;double g[10]={1,ga,gb,De};for(int l=4;l<10;l++)g[l]=g[I_[l]]*g[J_[l]];for(int l=0;l<10;l++)p.g[l]=g[l];
          J<4> V,c,h,c_,h_;J<10> V2,c2,h2,c_2,h_2;potential(xc+p.a,ga,V,V2);pull(f.q[0],p.a,1e-15,p.b,1e-15,ga,gb,false,c,c2);pull(f.q[1],p.a,1e-15,p.b,1e-15,ga,gb,false,h,h2);
          double X0=al+p.a+p.b,Y0=be+p.b;pull(t.q[0],X0,4e-15,Y0,dw+4e-15,ga+gb,gb,true,c_,c_2);pull(t.q[1],X0,4e-15,Y0,dw+4e-15,ga+gb,gb,true,h_,h_2);
          auto work=[&](auto&V,auto&c,auto&h,auto&c_,auto&h_,auto&al_,auto&be_,auto&ga_,auto&de_,auto&dd){typename std::remove_reference<decltype(V)>::type cu,cv,hu,hv,c_u,c_v,h_u,h_v;vec(c,f.ch[0],cu,cv);vec(h,f.ch[1],hu,hv);vec(c_,t.ch[0],c_u,c_v);vec(h_,t.ch[1],h_u,h_v);
            auto W=lin(mul(V,cu),sg,cv),U=lin(mul(V,hu),sg,hv);al_=lin(mul(W,h_v),-1,mul(cu,h_u));be_=lin(mul(U,h_v),-1,mul(hu,h_u));ga_=lin(mul(c_u,cu),-1,mul(c_v,W));de_=lin(mul(c_u,hu),-1,mul(c_v,U));dd=lin(mul(c_u,h_v),-1,mul(c_v,h_u));};
          J<4> a,b,G,d,dd,ia;J<10> a2,bb2,G2,d2,dd2,ia2;work(V,c,h,c_,h_,a,b,G,d,dd);work(V2,c2,h2,c_2,h_2,a2,bb2,G2,d2,dd2);
          if(!invJ(a,ia)||!invJ(a2,ia2)){bad++;why[0]++;continue;}double g1=sup(mul(G,ia),mul(G2,ia2),g),g2=sup(mul(d,ia),mul(d2,ia2),g),g3=sup(mul(b,ia),mul(bb2,ia2),g);
          if(!addlog(p,1,a,a2)||!addlog(p,-1,dd,dd2)||!addlog(p,.5,conjn(c_),conjn(c_2))||!addlog(p,-.5,conjn(c),conjn(c2))||!(g1<1e6)||!(g2<1e6)||!(g3<1e6)||!(p.err<1e3)){bad++;why[1]++;continue;}
          mang=min(mang,ab(C{dd.c[0].x,dd.c[0].y}));push(Pair{(uint32_t)(st[nb]+q*mm+u),fu(g1),fu(g2),fu(g3)});ps.push_back(p);area.push_back(min(1.,ga*gb/(A*Bb)));}}}
      if(bad)continue;if(ps.empty()||np-p0>65535){bad++;why[2]++;continue;}cnt[id]=np-p0;size_t br=0;for(size_t j=0;j<ps.size();j++)if(area[j]>area[br])br=j;const Poly&r=ps[br];const double*c=r.c;
      double R[10]={c[0]-c[1]*r.a-c[2]*r.b+c[4]*r.a*r.a+c[5]*r.a*r.b+c[7]*r.b*r.b,c[1]-2*c[4]*r.a-c[5]*r.b,c[2]-c[5]*r.a-2*c[7]*r.b,c[3]-c[6]*r.a-c[8]*r.b,c[4],c[5],c[6],c[7],c[8],c[9]};double mn=1e9,Mx=-1e9,sn=0,sp=0;
      for(size_t j=0;j<ps.size();j++){const Poly&q=ps[j];double a=q.a,b=q.b,d0=q.c[0]-(R[0]+R[1]*a+R[2]*b+R[4]*a*a+R[5]*a*b+R[7]*b*b),d[10]={0,q.c[1]-(R[1]+2*R[4]*a+R[5]*b),q.c[2]-(R[2]+R[5]*a+2*R[7]*b),q.c[3]-(R[3]+R[6]*a+R[8]*b)};for(int l=4;l<10;l++)d[l]=q.c[l]-R[l];
        double e=q.err+1e-12;for(int l=1;l<10;l++)e+=std::fabs(d[l])*q.g[l];mn=min(mn,d0-e);Mx=max(Mx,d0+e);sn+=area[j]*max(0.,e-d0);sp+=area[j]*max(0.,d0+e);}
      double wt=1./((double)m*m),me=R[0]+R[4]*A*A/3+R[7]*Bb*Bb/3;rl+=wt*(me+max(mn,-sn)+min(0.,R[9])*De*De);rh+=wt*(me+min(Mx,sp)+max(0.,R[9])*De*De);rs+=wt*R[3];}}
    lo+=rl;hi+=rh;sl+=rs;if(peak()>MB){bad++;why[3]++;}}
  if(bad){printf("REF4 E=%s +-%s s=%s mesh %dx%d N %llu FAIL in the cells: a=0 %g, log %g, count %g, memory %g peak %.0f\n",v[1],v[2],v[3],NX,NY,(unsigned long long)N,why[0],why[1],why[2],why[3],peak());return 1;}
  vector<float> r(N,1e-6f);long ch=1;int it=0;bool ok=false;double rmax=0;for(it=0;it<3000&&ch;it++){ch=0;size_t p=0;for(uint64_t c=0;c<N;c++)for(int j=0;j<cnt[c];j++,p++){const Pair&q=CH[p>>18][p&262143];double t=r[c],de=(1-(double)q.g3*t)*(1-1e-12);if(!(de>1e-6)){it=100000;break;}double R=((double)q.g1+(double)q.g2*t)/de*(1+1e-12);if(R>r[q.to]){r[q.to]=(float)(R*1.01+1e-6);ch++;if(R>1e5){it=100000;break;}}}}
  if(getenv("DAMAGE"))for(auto&z:r)z*=.5f;{long viol=0;size_t p=0;double a=0,b=0;for(long q=0;q<NB;q++){double wt=1./((double)M[q]*M[q]),x=0,y=0;for(uint32_t c=st[q];c<st[q+1];c++){double t=r[c],G=0;rmax=max(rmax,t);for(int j=0;j<cnt[c];j++,p++){const Pair&z=CH[p>>18][p&262143];double de=(1-(double)z.g3*t)*(1-1e-12);if(!(de>1e-6)||!(((double)z.g1+(double)z.g2*t)/de*(1+1e-12)<=r[z.to]))viol++;G=max(G,(double)z.g3*t);}if(G>=1){viol++;continue;}x+=std::log1p(-G);y+=std::log1p(G);}a+=wt*x;b+=wt*y;}
    lo+=a;hi+=b;ok=viol==0&&it<100000;}
  double pad=1e-9+NB*1e-15;printf("REF4 E=%s +-%s lam=%s+-%s w=%s+-%s s=%s mesh %dx%d TL %g m<=%d N %llu pairs %zu: %s lower %.9f slope %.9f upper %.9f | ang %.4f rmax %.3g sweeps %d peak %.0f MB\n",v[1],v[2],v[7],v[8],v[9],v[10],v[3],NX,NY,TL,mx,(unsigned long long)N,np,ok?"PASS":"FAIL",ok?lo/NB-pad:-99.,ok?sl/NB:0.,ok?hi/NB+pad:99.,mang,rmax,it,peak());return ok?0:1;}
