// THIRD PROGRAM (floating point, double-double), written without use of programs A and B and with another principle:
// the conserved polynomial J at rf phase 0 is the unique formal autonomous Hamiltonian whose flow of time pi is the map over one rf period.
// 1. jets (degree <= n) of the exact period map of r''+(a+2q cos2t) r = a_z r/|r|^3 by an extrapolated Verlet scheme;
// 2. formal logarithm of that map, degree by degree: J_3..J_n and the first remainder term, of degree n+1;
// 3. exact orbits over one period: change of J;  4. twist matrix from J_3, J_4.
// usage: period_map q kappa delta/q^2 n [seed]     with the environment variable DUMP=file the coefficients of J are written
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <array>
#include <random>
#include <algorithm>
#include <sys/resource.h>
using namespace std;
struct D{double h,l;D(double a=0,double b=0):h(a),l(b){}};
static inline D ts(double a,double b){double s=a+b,t=s-a;return D(s,(a-(s-t))+(b-t));}
static inline D qs(double a,double b){double s=a+b;return D(s,b-(s-a));}
static inline D operator+(D a,D b){D s=ts(a.h,b.h),t=ts(a.l,b.l);s.l+=t.h;s=qs(s.h,s.l);s.l+=t.l;return qs(s.h,s.l);}
static inline D operator-(D a){return D(-a.h,-a.l);} static inline D operator-(D a,D b){return a+(-b);}
static inline D operator*(D a,D b){double p=a.h*b.h,e=fma(a.h,b.h,-p);e+=a.h*b.l+a.l*b.h;return qs(p,e);}
static inline D operator/(D a,D b){double q1=a.h/b.h;D r=a-b*D(q1);double q2=r.h/b.h;r=r-b*D(q2);double q3=r.h/b.h;return qs(q1,q2)+D(q3);}
D sqrtD(D a){double x=sqrt(a.h);D y(x);for(int i=0;i<2;i++)y=(y+a/y)*D(0.5);return y;}
const D PI(3.141592653589793116e+00,1.224646799147353207e-16);
void sincosD(D x,D&s,D&c){ // Taylor after halving
 D y=x;int k=0;while(fabs(y.h)>0.05){y=y*D(0.5);k++;} D y2=y*y,t=y,S=y;for(int i=1;i<14;i++){t=-(t*y2)/D((2.0*i)*(2*i+1));S=S+t;} t=D(1);D v(0);for(int i=1;i<14;i++){t=-(t*y2)/D((2.0*i-1)*(2*i));v=v+t;} // v=cos-1
 while(k--){D s2=S*(v+D(1))*D(2);v=(v*v+v*D(2))*D(2);S=s2;} s=S;c=v+D(1);}
D acosD(D c){D x(acos(c.h));for(int i=0;i<3;i++){D s,k;sincosD(x,s,k);x=x+(k-c)/s;}return x;}
struct C{D r,i;C(D a=D(0),D b=D(0)):r(a),i(b){}};
static inline C operator+(C a,C b){return C(a.r+b.r,a.i+b.i);} static inline C operator-(C a,C b){return C(a.r-b.r,a.i-b.i);}
static inline C operator*(C a,C b){return C(a.r*b.r-a.i*b.i,a.r*b.i+a.i*b.r);} static inline C operator*(C a,D b){return C(a.r*b,a.i*b);}
C operator/(C a,C b){D n=b.r*b.r+b.i*b.i;C t=a*C(b.r,-b.i);return C(t.r/n,t.i/n);}
static inline bool nz(const C&a){return a.r.h!=0||a.i.h!=0;} double ab(C a){return hypot(a.r.h,a.i.h);}
int N,NM; typedef array<int,6> Ex; vector<Ex> mon; vector<int> dg,key,tab; int B6[6]; vector<int> first; // first[d]=first index of degree d
typedef vector<C> P;
struct Sp{vector<int> id;vector<C> c;}; Sp sp(const P&a){Sp s;for(int i=0;i<NM;i++)if(nz(a[i])){s.id.push_back(i);s.c.push_back(a[i]);}return s;}
P mul(const P&a,const P&b){P r(NM);Sp A=sp(a),B=sp(b);for(size_t i=0;i<A.id.size();i++){int da=dg[A.id[i]],ka=key[A.id[i]];for(size_t j=0;j<B.id.size();j++){if(da+dg[B.id[j]]>N)break;int t=tab[ka+key[B.id[j]]];r[t]=r[t]+A.c[i]*B.c[j];}}return r;}
P pw32(const P&f){ // f^(-3/2), f0>0 real; recurrence by degree
 P g(NM);D f0=f[0].r;g[0]=C(D(1)/(f0*sqrtD(f0)));vector<vector<int>> nzf(N+1);for(int i=1;i<NM;i++)if(nz(f[i]))nzf[dg[i]].push_back(i);
 for(int d=1;d<=N;d++){for(int k=1;k<=d;k++)for(int i:nzf[k]){D w(-1.5*k-(d-k));C x=f[i]*w;for(int j=first[d-k];j<first[d-k+1];j++)if(nz(g[j])){int t=tab[key[i]+key[j]];g[t]=g[t]+x*g[j];}}for(int t=first[d];t<first[d+1];t++)g[t]=g[t]*(D(1)/(f0*D(d)));}return g;}
P brk(const P&a,const P&b,int maxd){P r(NM);Sp A=sp(a),B=sp(b);for(size_t i=0;i<A.id.size();i++){int I=A.id[i];const Ex&x=mon[I];for(size_t j=0;j<B.id.size();j++){int J=B.id[j];if(dg[I]+dg[J]-2>maxd)break;const Ex&y=mon[J];C p;bool h=false;for(int k=0;k<3;k++){int w=x[2*k]*y[2*k+1]-x[2*k+1]*y[2*k];if(!w)continue;if(!h){p=A.c[i]*B.c[j];h=true;}int t=tab[key[I]+key[J]-B6[2*k]-B6[2*k+1]];r[t]=r[t]+p*D(w);}}}return r;}
D ax[3],qx[3],az;
void acc(D t,const array<P,3>&u,array<P,3>&f){P s(NM);for(int j=0;j<3;j++){P m=mul(u[j],u[j]);for(int i=0;i<NM;i++)s[i]=s[i]+m[i];}P g=pw32(s);D S,Co;sincosD(t*D(2),S,Co);for(int j=0;j<3;j++){f[j]=mul(u[j],g);D k=ax[j]+D(2)*qx[j]*Co;for(int i=0;i<NM;i++)f[j][i]=f[j][i]*az-u[j][i]*k;}}
void accp(D t,const D*u,D*f){D s=u[0]*u[0]+u[1]*u[1]+u[2]*u[2];D g=az/(s*sqrtD(s));D S,Co;sincosD(t*D(2),S,Co);for(int j=0;j<3;j++)f[j]=(g-ax[j]-D(2)*qx[j]*Co)*u[j];}
int main(int c,char**v){double q=atof(v[1]),ka=atof(v[2]),dl=atof(v[3]);int n=atoi(v[4]);N=n;
 int bs=N+2;B6[5]=1;for(int k=4;k>=0;k--)B6[k]=B6[k+1]*bs;tab.assign((size_t)B6[0]*bs,-1);
 for(int d=0;d<=N;d++){first.push_back(mon.size());for(int a=0;a<=d;a++)for(int b=0;a+b<=d;b++)for(int e=0;a+b+e<=d;e++)for(int f=0;a+b+e+f<=d;f++)for(int g=0;a+b+e+f+g<=d;g++){Ex x={a,b,e,f,g,d-a-b-e-f-g};int k=0;for(int i=0;i<6;i++)k+=x[i]*B6[i];tab[k]=mon.size();mon.push_back(x);dg.push_back(d);key.push_back(k);}}first.push_back(mon.size());NM=mon.size();
 D Q(q);az=D(ka)*Q*Q;ax[0]=az*D(-0.5)+D(dl)*Q*Q;ax[1]=az*D(-0.5)-D(dl)*Q*Q;ax[2]=az;qx[0]=Q;qx[1]=-Q;qx[2]=D(0);
 // linear part first: monodromy by same integrator on numbers (extrapolated Verlet)
 const int K=11; int ns[K];for(int k=0;k<K;k++)ns[k]=4*(k+1)+4;
 D be[3],xi[3],om[3];D kk[3]={ax[0]-az,ax[1]-az,ax[2]*D(3)}; // Coulomb force lowers the radial constants by a_z
 for(int j=0;j<3;j++){D Tb[K][4];for(int k=0;k<K;k++){int M=ns[k];D h=PI/D(M);D m[4]={D(1),D(0),D(0),D(1)};/*u1,p1,u2,p2*/for(int s=0;s<M;s++){D S,Co;sincosD(h*D(s)*D(2),S,Co);D w0=kk[j]+D(2)*qx[j]*Co;sincosD(h*D(s+1)*D(2),S,Co);D w1=kk[j]+D(2)*qx[j]*Co;for(int e=0;e<4;e+=2){m[e+1]=m[e+1]-w0*m[e]*h*D(0.5);m[e]=m[e]+m[e+1]*h;m[e+1]=m[e+1]-w1*m[e]*h*D(0.5);}}for(int e=0;e<4;e++)Tb[k][e]=m[e];}
  for(int l=1;l<K;l++)for(int k=K-1;k>=l;k--){double r=(double)ns[k]/ns[k-l];D den=D((double)ns[k]*ns[k]-(double)ns[k-l]*ns[k-l])/D((double)ns[k-l]*ns[k-l]);for(int e=0;e<4;e++)Tb[k][e]=Tb[k][e]+(Tb[k][e]-Tb[k-1][e])/den;}
  D*m=Tb[K-1];D co=(m[0]+m[3])*D(0.5);be[j]=acosD(co)/PI;om[j]=sqrtD(-m[1]/m[2]);xi[j]=D(1)/sqrtD(D(2)*om[j]);
  printf("beta%c=%.15f omega_eff=%.10f rev %.1e det-1 %.1e\n","xyz"[j],be[j].h,om[j].h,(m[0]-m[3]).h,(m[0]*m[3]-m[1]*m[2]-D(1)).h);}
 // jets of the map
 vector<array<P,6>> Tb(K);for(int k=0;k<K;k++){int M=ns[k];D h=PI/D(M);array<P,3>u,p,f;for(int j=0;j<3;j++){u[j].assign(NM,C());p[j].assign(NM,C());int e1=tab[B6[2*j]],e2=tab[B6[2*j+1]];u[j][e1]=C(xi[j]);u[j][e2]=C(xi[j]);p[j][e1]=C(D(0),xi[j]*om[j]);p[j][e2]=C(D(0),-(xi[j]*om[j]));}u[2][0]=C(D(1));
  acc(D(0),u,f);for(int s=0;s<M;s++){for(int j=0;j<3;j++)for(int i=0;i<NM;i++){p[j][i]=p[j][i]+f[j][i]*(h*D(0.5));u[j][i]=u[j][i]+p[j][i]*h;}acc(h*D(s+1),u,f);for(int j=0;j<3;j++)for(int i=0;i<NM;i++)p[j][i]=p[j][i]+f[j][i]*(h*D(0.5));}
  for(int j=0;j<3;j++){Tb[k][j]=u[j];Tb[k][3+j]=p[j];}}
 double lasterr=0;for(int l=1;l<K;l++)for(int k=K-1;k>=l;k--){D den=D((double)ns[k]*ns[k]-(double)ns[k-l]*ns[k-l])/D((double)ns[k-l]*ns[k-l]);D iv=D(1)/den;for(int e=0;e<6;e++)for(int i=0;i<NM;i++){C dd=(Tb[k][e][i]-Tb[k-1][e][i])*iv;if(l==K-1)lasterr=max(lasterr,ab(dd));Tb[k][e][i]=Tb[k][e][i]+dd;}}
 printf("jets done, monomials %d, last extrapolation correction %.1e\n",NM,lasterr);fflush(stdout);
 P Pj[3];for(int j=0;j<3;j++){P u=Tb[K-1][j],p=Tb[K-1][3+j];if(j==2)u[0]=u[0]-C(D(1));Pj[j].assign(NM,C());for(int i=0;i<NM;i++){C a=u[i]*(D(1)/xi[j]),b=p[i]*(D(1)/(xi[j]*om[j]));Pj[j][i]=(a+C(b.i,-b.r))*D(0.5);if(ab(Pj[j][i])<1e-24)Pj[j][i]=C();}}
 // weights: sup of |monomial| on H2<=1
 auto wt=[&](const Ex&x,int d){double w=0;for(int j=0;j<3;j++){int s=x[2*j]+x[2*j+1];if(s)w+=0.5*s*(log((double)s/d)-log(be[j].h));}return exp(w);};
 P J(NM);for(int j=0;j<3;j++)J[tab[B6[2*j]+B6[2*j+1]]]=C(be[j]);
 double Rl=0;double mind=1e9;Ex mx{};vector<double> Jn(n+2,0);
 for(int s=3;s<=n+1;s++){ // exp(pi L_J) eta_j up to degree s-1
  P De[3];double worst=0;for(int j=0;j<3;j++){P f(NM),S(NM);f[tab[B6[2*j]]]=C(D(1));S=f;double pr=0;for(int k=1;k<200;k++){P g=brk(f,J,s-1);D w=PI/D(k);double mxx=0;for(int i=0;i<NM;i++){f[i]=nz(g[i])?C(-(g[i].i),g[i].r)*w:C();mxx=max(mxx,ab(f[i]));S[i]=S[i]+f[i];}if(mxx<1e-30)break;}
   De[j]=P(NM);for(int i=0;i<first[s];i++){C d=Pj[j][i]-S[i];if(dg[i]==s-1)De[j][i]=d;else worst=max(worst,ab(d)/(1+ab(S[i])));}}
  // solve for the degree-s generator
  double cons=0,sum=0,rem=0;map: ;
  for(int a0=0;a0<=s;a0++)for(int a1=0;a0+a1<=s;a1++)for(int b0=0;a0+a1+b0<=s;b0++)for(int b1=0;a0+a1+b0+b1<=s;b1++)for(int g0=0;a0+a1+b0+b1+g0<=s;g0++){Ex x={a0,a1,b0,b1,g0,s-a0-a1-b0-b1-g0};if((a0+a1)%2||(b0+b1)%2)continue;
   D th=be[0]*D(a0-a1)+be[1]*D(b0-b1)+be[2]*D(x[4]-x[5]);C fac;D S,Co;if(x[0]==x[1]&&x[2]==x[3]&&x[4]==x[5])fac=C(PI);else{if(fabs(th.h)<1e-13)fac=C(PI);else{sincosD(PI*th,S,Co);fac=C(S/th,(D(1)-Co)/th);}}
   int kx=0;for(int i=0;i<6;i++)kx+=x[i]*B6[i];C best;bool have=false;for(int j=0;j<3;j++)if(x[2*j+1]){D S2,C2;sincosD(PI*be[j],S2,C2);C den=C(D(0),D(x[2*j+1]))*C(C2,S2)*fac;C val=De[j][tab[kx-B6[2*j+1]]]/den;if(!have){best=val;have=true;}else cons=max(cons,ab(val-best)/(1e-3+ab(best)));}
   if(!have){// all eta: use conjugate of the swapped monomial
     int j=x[0]?0:x[2]?1:2;Ex y={x[1],x[0],x[3],x[2],x[5],x[4]};int ky=0;for(int i=0;i<6;i++)ky+=y[i]*B6[i];D S2,C2;sincosD(PI*be[j],S2,C2);C f2=C(fac.r,-fac.i);C den=C(D(0),D(y[2*j+1]))*C(C2,S2)*f2;C val=De[j][tab[ky-B6[2*j+1]]]/den;best=C(val.r,-val.i);}
   double w=wt(x,s);sum+=ab(best)*w;C ch=best*C(D(0),th)*fac;rem+=ab(ch)*w/PI.h;if(s<=n){J[tab[kx]]=best;}
   if(s<=n){double t=th.h/2;double m=round(t);if(m!=0||fabs(t)>0.5){double dd=fabs(th.h-2*m);if(m!=0&&dd<mind){mind=dd;mx=x;}}}}
  Jn[s]=sum;printf("deg %2d |J_s| %.4g  J-rate if stopped before s: %.4g  consistency %.1e  lower-degree match %.1e\n",s,sum,rem,cons,worst);fflush(stdout);if(s==n+1)Rl=rem;}
 printf("smallest |k.beta-2m|, m!=0, |k|<=%d: %.5f at (%d,%d)(%d,%d)(%d,%d)\n",n,mind,mx[0],mx[1],mx[2],mx[3],mx[4],mx[5]);
 // leading-order time estimate on spheres, H2<=E
 double Eu=1.5*az.h;for(double rho:{0.01,0.02,0.03,0.05}){double E0=Eu*rho*rho,k=0;double best=0,bd=0;for(double fE=1.05;fE<12;fE*=1.02){double E1=E0*fE,k0=0,k1=0;for(int s=3;s<=n;s++){k0+=Jn[s]*pow(E0,s/2.0-1);k1+=Jn[s]*pow(E1,s/2.0-1);}if(k1>=1)break;double y0=E0*(1+k0)/(1-k1);if(y0>=E1)continue;double T=(1-k1)*(pow(y0,-(n-1)/2.0)-pow(E1,-(n-1)/2.0))/((n-1)/2.0*Rl);if(T>best){best=T;bd=fE;}}printf("rho %.2f: leading-term N = %.3g rf periods (E1/E0 %.2f)\n",rho,best/PI.h,bd);}
 // exact orbits, one period
 mt19937_64 rg(c>5?atoi(v[5]):1);normal_distribution<double> ga;Sp Js=sp(J);
 auto ev=[&](const C*e){vector<vector<C>> pp(6,vector<C>(N+1));for(int k=0;k<6;k++){pp[k][0]=C(D(1));for(int i=1;i<=N;i++)pp[k][i]=pp[k][i-1]*e[k];}D r(0);for(size_t i=0;i<Js.id.size();i++){const Ex&x=mon[Js.id[i]];C t=Js.c[i];for(int k=0;k<6;k++)if(x[k])t=t*pp[k][x[k]];r=r+t.r;}return r;};
 for(double rho:{0.01,0.03,0.05,0.08}){double E=Eu*rho*rho,mr=0,mk=0,mh=0;for(int tr=0;tr<60;tr++){double g[6],w=0;for(int i=0;i<6;i++)g[i]=ga(rg);if(tr%4==1)g[0]=g[1]=0;if(tr%4==2)g[2]=g[3]=0;if(tr%4==3)g[4]*=.3;for(int j=0;j<3;j++)w+=be[j].h*(g[2*j]*g[2*j]+g[2*j+1]*g[2*j+1]);w=sqrt(E/w);
   D u0[3],p0[3];C e[6];D H(0);for(int j=0;j<3;j++){C z(D(g[2*j]*w),D(g[2*j+1]*w));e[2*j]=z;e[2*j+1]=C(z.r,-z.i);u0[j]=D(2)*xi[j]*z.r+(j==2?D(1):D(0));p0[j]=D(-2)*xi[j]*om[j]*z.i;H=H+be[j]*(z.r*z.r+z.i*z.i);}
   D J0=ev(e);D X[K][6];for(int k=0;k<K;k++){int M=ns[k];D h=PI/D(M);D u[3],p[3],f[3];for(int j=0;j<3;j++){u[j]=u0[j];p[j]=p0[j];}accp(D(0),u,f);for(int s=0;s<M;s++){for(int j=0;j<3;j++){p[j]=p[j]+f[j]*h*D(0.5);u[j]=u[j]+p[j]*h;}accp(h*D(s+1),u,f);for(int j=0;j<3;j++)p[j]=p[j]+f[j]*h*D(0.5);}for(int j=0;j<3;j++){X[k][j]=u[j];X[k][3+j]=p[j];}}
   for(int l=1;l<K;l++)for(int k=K-1;k>=l;k--){D den=D((double)ns[k]*ns[k]-(double)ns[k-l]*ns[k-l])/D((double)ns[k-l]*ns[k-l]);for(int i=0;i<6;i++)X[k][i]=X[k][i]+(X[k][i]-X[k-1][i])/den;}
   D H1(0);for(int j=0;j<3;j++){D uu=X[K-1][j]-(j==2?D(1):D(0));C z(uu/(D(2)*xi[j]),-X[K-1][3+j]/(D(2)*xi[j]*om[j]));e[2*j]=z;e[2*j+1]=C(z.r,-z.i);H1=H1+be[j]*(z.r*z.r+z.i*z.i);}
   D J1=ev(e);mr=max(mr,fabs((J1-J0).h)/E/PI.h);mk=max(mk,fabs((J0-H).h)/E);mh=max(mh,fabs((H1-H).h)/E);}
  printf("rho %.2f E %.4g: 60 exact orbits, one period: max|dJ|/(pi E) %.3g, leading bound %.3g, max|J-H2|/E %.3g (sum bound %.3g), max |dH2|/E %.2g\n",rho,E,mr,Rl*pow(E,(n-1)/2.0),mk,[&]{double k=0;for(int s=3;s<=n;s++)k+=Jn[s]*pow(E,s/2.0-1);return k;}(),mh);}
 // twist matrix
 P J3(NM),ch(NM);for(int i=first[3];i<first[4];i++)if(nz(J[i])){const Ex&x=mon[i];D th=be[0]*D(x[0]-x[1])+be[1]*D(x[2]-x[3])+be[2]*D(x[4]-x[5]);J3[i]=J[i];ch[i]=J[i]/C(D(0),th);}P b=brk(J3,ch,4);double T[3][3];for(int i=0;i<3;i++)for(int j=0;j<3;j++){int k=B6[2*i]+B6[2*i+1]+B6[2*j]+B6[2*j+1];C z=J[tab[k]]+C(-(b[tab[k]].i),b[tab[k]].r)*D(0.5);T[i][j]=(i==j?2:1)*z.r.h;}
 double det=T[0][0]*(T[1][1]*T[2][2]-T[1][2]*T[2][1])-T[0][1]*(T[1][0]*T[2][2]-T[1][2]*T[2][0])+T[0][2]*(T[1][0]*T[2][1]-T[1][1]*T[2][0]);
 printf("T = [%.6f %.6f %.6f; %.6f %.6f; %.6f] det %.6g  det/(T11 T22 |T33|) %.4f\n",T[0][0],T[0][1],T[0][2],T[1][1],T[1][2],T[2][2],det,det/fabs(T[0][0]*T[1][1]*T[2][2]));
 if(getenv("DUMP")){FILE*o=fopen(getenv("DUMP"),"w");for(int i=0;i<NM;i++)if(nz(J[i]))fprintf(o,"%d %d %d %d %d %d %d %.20g %.3g\n",dg[i],mon[i][0],mon[i][1],mon[i][2],mon[i][3],mon[i][4],mon[i][5],J[i].r.h,J[i].i.h);fclose(o);}
 struct rusage ru;getrusage(RUSAGE_SELF,&ru);printf("RESULT done rss %.0f MB\n",ru.ru_maxrss/1048576.0);}
