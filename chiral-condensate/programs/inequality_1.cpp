// Program 1 for Proposition 5.1: F(c1>=c2>=c3>=0, u=sqrt(tau) in [0,6]) > 0 at beta = BETA for given rational a, b, mu.
// y = cos phi is eliminated: sqrt(3Z) <= (3Z/lam+lam)/2 with ONE constant lam > 0 per box makes F linear in y, so y = +1 and y = -1 suffice.
// Interval arithmetic with outward widening after every operation, automatic differentiation, centred form, bisection, two charts.
// usage: inequality_1 BETAnum BETAden a b mu (integers, in units of 1e-6) T0 MAXBOXES        certificate; T0: the charts meet at c1 = T0/(1-T0)
//        inequality_1 ... MAXBOXES c1 c2 c3 u y                                              one evaluation of F, printed as an interval
#include <cstdio>
#include <cmath>
#include <vector>
#include <cstdlib>
#include <algorithm>
using namespace std;
const double E=2.3e-16, TN=1e-300;
struct I{double l,h; I(double a=0):l(a),h(a){} I(double a,double b):l(a),h(b){}};
static inline double dn(double x){return x-fabs(x)*E-TN;} static inline double up(double x){return x+fabs(x)*E+TN;}
static inline I operator+(I a,I b){return I(dn(a.l+b.l),up(a.h+b.h));} static inline I operator-(I a){return I(-a.h,-a.l);} static inline I operator-(I a,I b){return a+(-b);}
static inline I operator*(I a,I b){double p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h;return I(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));}
static inline I inv(I a){if(a.l<=0&&a.h>=0)return I(-INFINITY,INFINITY);return I(dn(1/a.h),up(1/a.l));}
static inline I isqrt(I a){return I(a.l<=0?0:dn(sqrt(a.l)),a.h<=0?0:up(sqrt(a.h)));}
static inline I rat(double p,double q){return I(p)*inv(I(q));}
const int D=4; bool singular=false;
struct A{I v; I g[D]; A(){} A(I x):v(x){} A(double x):v(x){}};
static inline A operator+(const A&a,const A&b){A r;r.v=a.v+b.v;for(int i=0;i<D;i++)r.g[i]=a.g[i]+b.g[i];return r;}
static inline A operator-(const A&a,const A&b){A r;r.v=a.v-b.v;for(int i=0;i<D;i++)r.g[i]=a.g[i]-b.g[i];return r;}
static inline A operator*(const A&a,const A&b){A r;r.v=a.v*b.v;for(int i=0;i<D;i++)r.g[i]=a.g[i]*b.v+a.v*b.g[i];return r;}
static inline A sq(const A&a){A r;r.v=a.v*a.v; if(r.v.l<0)r.v.l=0; for(int i=0;i<D;i++)r.g[i]=I(2)*a.v*a.g[i];return r;}
static inline A asqrt(const A&a){A r;r.v=isqrt(a.v); if(a.v.l<=0){singular=true;return r;} I k=inv(I(2)*r.v); for(int i=0;i<D;i++)r.g[i]=a.g[i]*k;return r;}
// power series int (T+Tbar)^n chi_r / n! / dim r, exact multiplicities
const int NM=34; double mult[NM+1][40][40]; double fac[NM+2];
void tab(){for(auto&p:mult)for(auto&q:p)for(double&x:q)x=0; mult[0][0][0]=1;
 for(int n=0;n<NM;n++)for(int p=0;p<=n;p++)for(int q=0;p+q<=n;q++){double m=mult[n][p][q]; if(m==0)continue; int s[6][2]={{p+1,q},{p-1,q+1},{p,q-1},{p,q+1},{p+1,q-1},{p-1,q}}; for(auto&e:s)if(e[0]>=0&&e[1]>=0)mult[n+1][e[0]][e[1]]+=m;}
 fac[0]=1;for(int n=1;n<=NM+1;n++)fac[n]=fac[n-1]*n;} // multiplicities below 6^n: exact in double for n<=20; larger n: relative error 1e-15, covered by the tail allowance
A ser(int p,int q,const A&x,int n0){ // x>=0, x<=1/2 ; value and derivative; tail sum_{n>NM} (6x)^n/n! < 1e-20
 double d=(p+1)*(q+1)*(p+q+2)/2; I v(0,1e-13),dv(0,1e-12); I pw(1.0),pm(0.0);
 for(int n=0;n<=NM;n++){double m=mult[n][p][q]; if(n>=n0&&m>0){I c=I(m)*inv(I(fac[n]))*inv(I(d)); v=v+c*pw; if(n>0)dv=dv+c*I(n)*pm;} pm=pw; pw=pw*x.v;}
 A r; r.v=v; for(int i=0;i<D;i++)r.g[i]=dv*x.g[i]; return r;}
I a0,b0,mu0,BETA; I sq3=isqrt(I(3)); int chart;
struct Mon{A p[3][3]; A q[3][3][3]; };
double Zc; A F(const A*x,int variant,double ys,double lam){
 A c[3][3]; A r2,r3;
 if(chart==0){ A c1=x[0],c2=x[0]*x[1],c3=c2*x[2]; A cc[3]={c1,c2,c3}; for(int j=0;j<3;j++){c[j][0]=A(1.0);c[j][1]=cc[j];c[j][2]=sq(cc[j]);} r2=x[1]; r3=x[1]*x[2]; }
 else for(int j=0;j<3;j++){A w=A(1.0)-x[j]; c[j][0]=sq(w);c[j][1]=x[j]*w;c[j][2]=sq(x[j]);}
 const A y(ys); const A&u=x[3];
 A tp[3][3]; for(int j=0;j<3;j++)for(int k=0;k<3;k++)tp[j][k]=c[1][j]*c[2][k];
 A M[3][3][3]; for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int k=0;k<3;k++)M[i][j][k]=c[0][i]*tp[j][k];
 auto m=[&](int j,int ej,int k,int ek,int l,int el){int e[3];e[j]=ej;e[k]=ek;e[l]=el;return M[e[0]][e[1]][e[2]];};
 auto md=[&](int j,int ej,int k,int ek,int l,int el){int e[3];e[j]=ej;e[k]=ek;e[l]=el; if(chart)return M[e[0]][e[1]][e[2]]; if(e[0]>=1)return M[e[0]-1][e[1]][e[2]]; if(e[1]>=1)return r2*M[0][e[1]-1][e[2]]; return r3*M[0][0][e[2]-1];};
 A one=M[0][0][0],e1=M[2][0][0]+M[0][2][0]+M[0][0][2],e2=M[2][2][0]+M[2][0][2]+M[0][2][2],e3=M[2][2][2],s3=M[1][1][1],s2=M[1][1][0]+M[1][0][1]+M[0][1][1];
 A s31=M[2][1][1]+M[1][2][1]+M[1][1][2],c21=M[2][1][0]+M[2][0][1]+M[1][2][0]+M[0][2][1]+M[1][0][2]+M[0][1][2];
 A b=A(b0)+A(mu0)*(sq(u)-A(6.0)),a=A(a0),mm=A(I(10)*mu0); A X=A(BETA*inv(I(6)))*u; I th=inv(I(3));
 A s; if(u.v.h<=3.4641)s=A(sq3)*X; else s=A(BETA); // sigma_1 <= min(6, sqrt3 u)
 A n3=ser(1,0,X,0),n8=ser(1,1,s,2),n83=ser(1,1,s,3),n6=ser(2,0,s,0),n15=ser(2,1,s,0),n10=ser(3,0,s,0),n3o=variant?ser(1,0,s,0):A(sq3)*n3;
 A Il=A(1.0)+sq(X)-A(th)*sq(X)*X;
 A Af=one+A(th)*(e1+e2)+e3+A(2.0)*s3*y;
 A A0=e1*(A(1.0)+A(th)*(b-a))+e2*A(th)*(A(4.0)-A(2.0)*a+b)+e3*(A(3.0)-A(3.0)*a+b)+s3*y*(A(2.0)*b-A(3.0)*a)+b*one;
 A k0=A(2.0)*b-a,k1=A(2.0)+b-A(1.5)*a,k2=A(4.0)+A(2.0)*b-A(5.0)*a,k3=A(2.0)+A(2.0)*b-A(4.0)*a,k4=A(2.0)*(b-a);
 A Z(0.0),Q(0.0);
 for(int j=0;j<3;j++){int k=(j+1)%3,l=(j+2)%3;
  A al=md(j,1,k,0,l,0)*k0+(md(j,1,k,2,l,0)+md(j,1,k,0,l,2))*k1+md(j,1,k,2,l,2)*k2, be=md(j,2,k,1,l,1)*k3+md(j,0,k,1,l,1)*k4;
  Z=Z+sq(al+A(ys)*be);
  Q=Q+A(2.0)*(m(j,1,k,0,l,0)+A(0.5)*(m(j,1,k,2,l,0)+m(j,1,k,0,l,2))+m(j,1,k,2,l,2)+m(j,0,k,1,l,1)+m(j,2,k,1,l,1));}
 Zc=3*0.5*(Z.v.l+Z.v.h); A R=lam>0?A(0.5)*(A(3.0)*A(inv(I(lam)))*Z+A(lam))*n3:asqrt(A(3.0)*Z)*n3; if(chart==0)R=R*x[0];
 A w1=A(I(2)*th)*e1+A(2.0)*s2,w2=A(I(2)*th)*e2+A(2.0)*s31,Q6=A(3.0)*s3+A(0.5)*c21,x2=A(0.375)*sq(X);
 A r=Il*(A0-A(inv(I(6)))*mm*Q)-R-A(3.0)*mm*Af*n3;
 r=r-(a-b)*(x2*e1+w1*n83)-(A(2.0)*a-b)*(x2*e2+w2*n83)-(A(I(8)*th)*e2+A(2.0)*s31)*n8-(A(3.0)*a-A(2.0)*b)*Q6*n6;
 r=r-mm*(A(0.5)*Q*(A(I(8)*th)*n8+n3o+A(2.0)*n6)+A(0.125)*(w1+w2)*(A(3.0)*n3o+A(6.0)*n6+A(15.0)*n15)+A(inv(I(6)))*Q6*(A(8.0)*n8+A(10.0)*n10+A(3.0)*n3o+A(15.0)*n15));
 return r;}
struct Box{double l[D],h[D];};
int main(int argc,char**argv){
 tab(); BETA=rat(atof(argv[1]),atof(argv[2])); a0=rat(atof(argv[3]),1e6); b0=rat(atof(argv[4]),1e6); mu0=rat(atof(argv[5]),1e6); double T0=atof(argv[6]),maxb=atof(argv[7]);
 if(argc>12){chart=0; A x[D]; double c1=atof(argv[8]),c2=atof(argv[9]),c3=atof(argv[10]); double q[4]={c1,c2/c1,c3/c2,atof(argv[11])}; for(int i=0;i<D;i++)x[i]=A(q[i]); A r=F(x,q[3]>3.4641,atof(argv[12]),0); printf("%.10f %.10f\n",r.v.l,r.v.h); return 0;}
 { I bmax=b0+I(30)*mu0; if(!((a0-bmax).l>0&&(I(3)*a0-I(2)*bmax).l>0)){puts("sign conditions on a,b,mu fail");return 1;} }
 double C0=1.001*T0/(1-T0),total=0; bool ok=true; // the two charts overlap
 for(chart=0;chart<2&&ok;chart++){ vector<Box> st; double cnt=0,minw=1e9,vol=0,tv=0;
  for(int part=0;part<2;part++){Box b; double U0=part?3.4641:0,U1=part?6:3.4641; double lo0[4]={0,0,0,U0},hi0[4]={C0,1,1,U1},lo1[4]={T0,0,0,U0},hi1[4]={1,1,1,U1}; double w=1; for(int i=0;i<D;i++){b.l[i]=chart?lo1[i]:lo0[i];b.h[i]=chart?hi1[i]:hi0[i];w*=b.h[i]-b.l[i];} tv+=w; st.push_back(b);}
  while(!st.empty()&&ok){ Box b=st.back(); st.pop_back(); double wv=1; for(int i=0;i<D;i++)wv*=b.h[i]-b.l[i]; if(chart&&(b.h[0]<b.l[1]||b.h[1]<b.l[2])){vol+=wv;continue;} cnt++;
   if(fmod(cnt,1e6)==0){printf("  %.0f boxes, volume done %.4f\n",cnt,vol/tv);fflush(stdout);}
   if(cnt>maxb){printf("box limit, open box c %g..%g %g..%g %g..%g u %g..%g\n",b.l[0],b.h[0],b.l[1],b.h[1],b.l[2],b.h[2],b.l[3],b.h[3]);ok=false;break;}
   int var=b.l[3]>=3.4641; bool good=false; double sp[D]; for(int i=0;i<D;i++)sp[i]=0; A c[D]; for(int i=0;i<D;i++)c[i]=A(0.5*(b.l[i]+b.h[i]));
   A f1=F(c,var,1,0); double z1=Zc; A f2=F(c,var,-1,0); double z2=Zc; if(f1.v.h<=0||f2.v.h<=0){printf("REFUTED at %g %g %g u %g values %g %g chart %d\n",c[0].v.l,c[1].v.l,c[2].v.l,c[3].v.l,f1.v.h,f2.v.h,chart);ok=false;break;}
   double cand[3]={sqrt(max(z1,1e-6)),sqrt(max(0.75*z1+0.25*z2,1e-6)),sqrt(max(0.5*(z1+z2),1e-6))};
   for(int q=0;q<3&&!good;q++){ double lam=cand[q]; bool all=true; double s1[D]={0,0,0,0};
    for(int sg=1;sg>=-1&&all;sg-=2){ A x[D]; for(int i=0;i<D;i++){x[i]=A(I(b.l[i],b.h[i]));x[i].g[i]=I(1);} A r=F(x,var,sg,lam); if(r.v.l>0)continue;
     A cx[D]; double cc[D]; for(int i=0;i<D;i++){cc[i]=0.5*(b.l[i]+b.h[i]); if(r.g[i].l>=0)cc[i]=b.l[i]; else if(r.g[i].h<=0)cc[i]=b.h[i]; cx[i]=A(cc[i]);}
     A f=F(cx,var,sg,lam); I t=f.v; for(int i=0;i<D;i++){I k=r.g[i]*(I(b.l[i],b.h[i])-I(cc[i])); if(r.g[i].l>=0||r.g[i].h<=0)k.l=max(k.l,0.0); t=t+k;}
     if(t.l<=0){all=false; for(int i=0;i<D;i++)s1[i]=(b.h[i]-b.l[i])*(max(fabs(r.g[i].l),fabs(r.g[i].h))+1e-3);} }
    if(all)good=true; else if(q==0)for(int i=0;i<D;i++)sp[i]=s1[i]; }
   if(good){vol+=wv;continue;} int k=0; for(int i=1;i<D;i++)if(sp[i]>sp[k])k=i; double mid=0.5*(b.l[k]+b.h[k]); minw=min(minw,b.h[k]-b.l[k]); Box p=b,q=b; p.h[k]=mid;q.l[k]=mid; st.push_back(p);st.push_back(q);}
  printf("chart %d boxes %.0f smallest width %g volume done %.6f\n",chart,cnt,minw,vol/tv); total+=cnt; fflush(stdout);}
 printf("RESULT %s beta=%s/%s a=%s b=%s mu=%s (/1e6) boxes %.0f\n",ok?"CERTIFIED F>0":"NOT CERTIFIED",argv[1],argv[2],argv[3],argv[4],argv[5],total); return ok?0:2;}
