// Program A, integrals: the matrix of the form Q of Section 3 of the paper (mode Q) and the energy quotient (mode E) for correlated Gaussians, D=1 (line) or 2 (plane), in ball arithmetic.
// usage: a_form FILE MODE THREADS [PART NPARTS];  MODE Q or E
#include <array>
#include "ball.h"
#include <vector>
#include <thread>
#include <atomic>
#include <cstring>
#ifndef D
#define D 1
#endif
using namespace std;
static const int MD=6;struct G{double a,b,c,s[2][D],co[MD];};
struct St{B m[2][D],c11,c12,c22;};
static int nK;static double Ks[4][D];static double lam_m;static B lam;
static const double H=.45;static int J0=-10,NJ=26;static const int J1=15;
static B pj2[40],wj[40],pp1,c0,pen1,pen2,pen3;static double eps0;static B EPS;
static double SG=.1;
static inline B covu(const St&S,int e){return e?S.c12-S.c22:S.c11-S.c12;}
static inline B vs(const St&S){return S.c11+S.c22-dbl(S.c12);}
static inline B d2K(const St&S,int e,int K){B s;for(int k=0;k<D;k++)s=s+sqr(S.m[e][k]-B(Ks[K][k]));return s;}
struct W1{B om,tau;};
static inline W1 wt(B p2,B v,B d2){B q=dbl(p2),id=inv(B(1)+q*v);W1 w;w.tau=q*id;w.om=id*bsqrt(id)*bexp(-(p2*d2*id));return w;}
static inline void upd(const St&S,int e,int K,B tau,St&T){B g0=tau*(e?S.c12:S.c11),g1=tau*(e?S.c22:S.c12);for(int k=0;k<D;k++){B d=S.m[e][k]-B(Ks[K][k]);T.m[0][k]=S.m[0][k]-g0*d;T.m[1][k]=S.m[1][k]-g1*d;}
 B a=e?S.c12:S.c11,b=e?S.c22:S.c12;T.c11=S.c11-g0*a;T.c12=S.c12-g0*b;T.c22=S.c22-g1*b;}
static inline B phi(B X,B*F){return dbl((X+B(1))*F[0]-X*F[1]);}
static inline B fu(B s2,B m2){ // E|u|
 if(!(s2.m>4*s2.r)){double a=sqrt(m2.mag())*G_,lo=m2.m>m2.r?sqrt((m2.m-m2.r)*(1-1e-15))*(1-1e-15):0,hi=a+1.7320508075688776*sqrt(fmax(0.,s2.m)+s2.r)*G_*(1+1e-15);return B(.5*(lo+hi),.5*(hi-lo)*G_+hi*U_*2);}
 B F[2],X=m2*inv(dbl(s2));boys(X,1,F);return bsqrt(s2)*C2P*phi(X,F);}
struct Q{B al,M11,M12,M22;const double*s0,*s1;};
struct Uu{B s2,f,g,lap,mu[D];};
static inline void ustate(const St&S,Uu&u){B m2;for(int k=0;k<D;k++){u.mu[k]=S.m[0][k]-S.m[1][k];m2=m2+sqr(u.mu[k]);}u.s2=vs(S);B is=inv(u.s2),F[2],X=half(m2*is);boys(X,1,F);B cs=bsqrt(u.s2)*C2P;u.f=cs*phi(X,F);B t=cs*is;u.g=t*(F[0]-F[1]);u.lap=dbl(t*F[0]);}
static inline B Euq(const Q&q,const St&S,const Uu&u){B y,l;B w0=covu(S,0),w1=covu(S,1),z0=q.M11*w0+q.M12*w1,z1=q.M12*w0+q.M22*w1;
 for(int k=0;k<D;k++){B a=S.m[0][k]-B(q.s0[k]),b=S.m[1][k]-B(q.s1[k]);y=y+q.M11*sqr(a)+dbl(q.M12*a*b)+q.M22*sqr(b);l=l+(z0*a+z1*b)*u.mu[k];}
 return (q.al-dbl(y+B(3)*(q.M11*S.c11+dbl(q.M12*S.c12)+q.M22*S.c22)))*u.f-dbl(dbl(l*u.g)+(z0*w0+z1*w1)*u.lap);}
static inline B Eq(const Q&q,const St&S,B al){B y;for(int k=0;k<D;k++){B a=S.m[0][k]-B(q.s0[k]),b=S.m[1][k]-B(q.s1[k]);y=y+q.M11*sqr(a)+dbl(q.M12*a*b)+q.M22*sqr(b);}return al-dbl(y+B(3)*(q.M11*S.c11+dbl(q.M12*S.c12)+q.M22*S.c22));}
static B Euqq(const Q&p,const Q&q,const St&S){ // E |u| p q, closed form: condition on u=x1-x2
 B m[D],m2;for(int k=0;k<D;k++){m[k]=S.m[0][k]-S.m[1][k];m2=m2+sqr(m[k]);}B s2=vs(S),is=inv(s2),X=half(m2*is),F[5];boys(X,4,F);B cs=bsqrt(s2)*C2P,X2=dbl(X);
 B f0=phi(X,F),f1=F[0]-F[1],f2=F[2]-F[1],f3=F[2]-F[3],f4=F[4]-F[3];B a0=f0+f1,a1=f1+f2,a2=f2+f3,a3=f3+f4,b0=a0+a1,b1=a1+a2,b2=a2+a3;
 B r0=X2*b0+B(3)*a0,r1=dbl(b0)+X2*b1+B(3)*a1,r2=B(4)*b1+X2*b2+B(3)*a2,k0=r0+r1,k1=r1+r2;
 B g0=covu(S,0)*is,g1=covu(S,1)*is;B w0=covu(S,0),w1=covu(S,1);B C11=S.c11-w0*g0,C12=S.c12-w0*g1,C22=S.c22-w1*g1;
 const Q*qq[2]={&p,&q};B al[2],be[2][D],ga[2],Mb0[2][D],Mb1[2][D],Mg0[2],Mg1[2];
 for(int i=0;i<2;i++){const Q&h=*qq[i];Mg0[i]=h.M11*g0+h.M12*g1;Mg1[i]=h.M12*g0+h.M22*g1;ga[i]=g0*Mg0[i]+g1*Mg1[i];B a=B(3)*(h.M11*C11+dbl(h.M12*C12)+h.M22*C22);
  for(int k=0;k<D;k++){B x=S.m[0][k]-B(h.s0[k])-g0*m[k],y=S.m[1][k]-B(h.s1[k])-g1*m[k];Mb0[i][k]=h.M11*x+h.M12*y;Mb1[i][k]=h.M12*x+h.M22*y;a=a+x*Mb0[i][k]+y*Mb1[i][k];be[i][k]=dbl(g0*Mb0[i][k]+g1*Mb1[i][k]);}al[i]=h.al-dbl(a);}
 // trace of M_k C' M_l C'
 B P00=p.M11*C11+p.M12*C12,P01=p.M11*C12+p.M12*C22,P10=p.M12*C11+p.M22*C12,P11=p.M12*C12+p.M22*C22,R00=q.M11*C11+q.M12*C12,R01=q.M11*C12+q.M12*C22,R10=q.M12*C11+q.M22*C12,R11=q.M12*C12+q.M22*C22;
 B tr=P00*R00+P01*R10+P10*R01+P11*R11;
 auto CC=[&](B a,B b,B c,B d){return a*(C11*c+C12*d)+b*(C12*c+C22*d);};
 B t0=al[0]*al[1]+B(24)*tr,t2=B(16)*CC(Mg0[0],Mg1[0],Mg0[1],Mg1[1])-dbl(al[0]*ga[1]+al[1]*ga[0]),t4=B(4)*ga[0]*ga[1],l1,l3,vv,mk,ml;
 for(int k=0;k<D;k++){t0=t0+B(16)*CC(Mb0[0][k],Mb1[0][k],Mb0[1][k],Mb1[1][k]);
  l1=l1+m[k]*(B(16)*(CC(Mb0[0][k],Mb1[0][k],Mg0[1],Mg1[1])+CC(Mg0[0],Mg1[0],Mb0[1][k],Mb1[1][k]))-dbl(al[0]*be[1][k]+al[1]*be[0][k]));
  l3=l3+m[k]*B(4)*(be[0][k]*ga[1]+be[1][k]*ga[0]);vv=vv+be[0][k]*be[1][k];mk=mk+m[k]*be[0][k];ml=ml+m[k]*be[1][k];}
 return cs*(t0*f0+a0*l1+B(4)*(s2*a0*vv+b0*mk*ml)+s2*r0*t2+s2*k0*l3+s2*s2*(X2*(k0+k1)+B(3)*k0)*t4);}
static bool modeE;
static void pairel(const G&g,const G&h,B&out,B&nrm){
 B P11=B(g.a)+B(h.a),P12=B(g.b)+B(h.b),P22=B(g.c)+B(h.c),det=P11*P22-sqr(P12),id=inv(det);St S;S.c11=half(P22*id);S.c12=-half(P12*id);S.c22=half(P11*id);B ex;
 for(int k=0;k<D;k++){B r0=B(g.a)*B(g.s[0][k])+B(g.b)*B(g.s[1][k])+B(h.a)*B(h.s[0][k])+B(h.b)*B(h.s[1][k]),r1=B(g.b)*B(g.s[0][k])+B(g.c)*B(g.s[1][k])+B(h.b)*B(h.s[0][k])+B(h.c)*B(h.s[1][k]);
  S.m[0][k]=(P22*r0-P12*r1)*id;S.m[1][k]=(P11*r1-P12*r0)*id;
  auto e=[&](const G&t){B a=S.m[0][k]-B(t.s[0][k]),b=S.m[1][k]-B(t.s[1][k]);return B(t.a)*sqr(a)+dbl(B(t.b)*a*b)+B(t.c)*sqr(b);};ex=ex+e(g)+e(h);}
 B id32=id*bsqrt(id),p3=PI_*sqr(PI_);
 // Far pairs: exponents<=2e5, |b|<=2e5, |coordinates|<=21 (checked at input), so the norm of the exponent matrix is <=4e5, all states have variances <=5 and every bracket below is <1e34 in absolute value
 if(ex.m-ex.r>115){double e=1.3e-50*p3.mag()*id32.mag()*1e34;out=B(0,e);nrm=B(0,e);return;}
 B N=bexp(-ex)*p3*id32;nrm=N;
 auto mk=[&](const G&t){Q q;q.al=B(3)*(B(t.a)+B(t.c));q.M11=sqr(B(t.a))+sqr(B(t.b));q.M12=B(t.b)*(B(t.a)+B(t.c));q.M22=sqr(B(t.c))+sqr(B(t.b));q.s0=t.s[0];q.s1=t.s[1];return q;};
 Q p=mk(g),q=mk(h);B vv[2]={S.c11,S.c22};B V,Vt;
 B dd[2][4];for(int e=0;e<2;e++)for(int K=0;K<nK;K++){dd[e][K]=d2K(S,e,K);B F[1];boys(half(dd[e][K]*inv(vv[e])),0,F);V=V+C2P*bsqrt(inv(vv[e]))*F[0];}
 if(modeE){Uu u;ustate(S,u);out=N*(Eq(q,S,q.al)-V+half(u.lap));return;}
 B Eql=Eq(q,S,q.al-lam);B sh=lam+B(2*nK)*c0;p.al=p.al-sh;q.al=q.al-sh;
 B tot=Euqq(p,q,S),pen;
 for(int e=0;e<2;e++)for(int K=0;K<nK;K++){
  for(int j=0;j<NJ;j++){W1 w=wt(pj2[j],vv[e],dd[e][K]);B o=wj[j]*w.om;Vt=Vt+o;St T;upd(S,e,K,w.tau,T);Uu u;ustate(T,u);tot=tot-o*(Euq(p,T,u)+Euq(q,T,u));
   if(o.mag()<1e-30){tot.r=(tot.r+1e-22)*G_;continue;} // the rest of this j: at most o*(2*6*sum w)*E|u|, sum w<3e3, E|u|<100
   // same proton, same electron: exponent p^2+q^2, unordered pairs
   for(int i=0;i<=j;i++){W1 x=wt(pj2[j]+pj2[i],vv[e],dd[e][K]);B wu=covu(S,e),t=x.tau;B s2=u.s2,m2;/*recompute from S*/s2=vs(S)-t*sqr(wu);for(int k=0;k<D;k++)m2=m2+sqr(S.m[0][k]-S.m[1][k]-t*wu*(S.m[e][k]-B(Ks[K][k])));B r=wj[i]*wj[j]*x.om*fu(s2,m2);tot=tot+(i==j?r:dbl(r));}
   for(int e2=e;e2<2;e2++)for(int L=(e2==e?K+1:0);L<nK;L++){B v2=e2?T.c22:T.c11,wu=covu(T,e2),d2,mu[D],dl[D];for(int k=0;k<D;k++){dl[k]=T.m[e2][k]-B(Ks[L][k]);d2=d2+sqr(dl[k]);mu[k]=T.m[0][k]-T.m[1][k];}
     B su,wu2=sqr(wu);for(int i=0;i<NJ;i++){W1 x=wt(pj2[i],v2,d2);B m2,tw=x.tau*wu;for(int k=0;k<D;k++)m2=m2+sqr(mu[k]-tw*dl[k]);su=su+wj[i]*x.om*fu(u.s2-x.tau*wu2,m2);}
     tot=tot+dbl(o*su);}}
  W1 a=wt(-B(SG),vv[e],dd[e][K]),b=wt(pp1,vv[e],dd[e][K]);pen=pen+pen1+pen2*a.om+pen3*b.om;}
 out=N*(tot+Eql+V-dbl(Vt+B(2*nK)*c0)+pen);}
int main(int c,char**v){if(c<4)return 1;FILE*f=fopen(v[1],"r");if(!f)return 1;modeE=v[2][0]=='E';int nt=atoi(v[3]),part=c>5?atoi(v[4]):0,np=c>5?atoi(v[5]):1;int dim,n,nd;double z;
 if(fscanf(f,"%d%d",&dim,&nK)!=2||dim!=D)bad("dimension");for(int i=0;i<nK;i++)for(int k=0;k<D;k++)if(fscanf(f,"%lf",&Ks[i][k])!=1)return 1;if(fscanf(f,"%lf%lf%d%d",&z,&eps0,&n,&nd)!=4||nd<1||nd>MD)return 1;
 vector<G>g(n);for(auto&h:g){if(fscanf(f,"%lf%lf%lf",&h.a,&h.b,&h.c)!=3)return 1;for(int i=0;i<2;i++)for(int k=0;k<D;k++)if(fscanf(f,"%lf",&h.s[i][k])!=1)return 1;for(int i=0;i<nd;i++){if(fscanf(f,"%lf",&h.co[i])!=1)return 1;if(!(fabs(h.co[i])<1e12))bad("coefficient");}
  if(!(h.a>0&&h.c>0&&h.a*h.c>h.b*h.b*(1+1e-9)&&h.a<2e5&&h.c<2e5&&fabs(h.b)<2e5&&h.a>.1&&h.c>.1&&(h.a*h.c-h.b*h.b)>.05*(h.a+h.c)))bad("function");for(int i=0;i<2;i++)for(int k=0;k<D;k++)if(!(fabs(h.s[i][k])<=21))bad("centre");}fclose(f);
 B Up;for(int i=0;i<nK;i++)for(int j=0;j<i;j++){B s;for(int k=0;k<D;k++)s=s+sqr(B(Ks[i][k])-B(Ks[j][k]));Up=Up+bsqrt(inv(s));}lam=B(z)-Up;if(!(fabs(lam.m)<100))bad("lambda");
 // Gaussian sum: 1/r = sum_j w_j exp(-p_j^2 r^2), p_j=exp(jH), w_j=2H/sqrt(pi) p_j up to relative error EPS=2 sum_k cosh(pi^2 k/H)^(-1/2)
 {double ext=0;for(int i=0;i<nK;i++)for(int j=0;j<i;j++){double s=0;for(int k=0;k<D;k++)s+=(Ks[i][k]-Ks[j][k])*(Ks[i][k]-Ks[j][k]);ext=fmax(ext,sqrt(s));}if(ext>4.5){J0=-14;NJ=30;SG=.01;}} // longer sum for wide arrangements
 for(int j=0;j<NJ;j++){pj2[j]=B(exp(2*H*(j+J0)));wj[j]=B(2*H/1.7724538509055161*exp(H*(j+J0)));}
 B hh(H);double ph=exp(H*(J0-1));B p1=bexp(hh*B(J0-1));c0=B((B(2)*hh*inv(SPI)*p1*inv(B(1)-bexp(-hh))).m); c0.r=0; // the number c0 itself is a double; its error 1e-16 is inside EPS/r + c1 r^2
 EPS=B(2.02)*bexp(half(-(sqr(PI_)*inv(hh))))*bsqrt(B(2))+B(1e-9);B c1=c0*sqr(p1)*B(1.0001);(void)ph;
 pp1=B(.9999)*bexp(dbl(hh*B(J1+1)));B k=B(8.*nK*3)*inv(B(eps0));pen1=k*sqr(EPS);pen2=k*sqr(c1)*B(SG==.1?1345.:1345000.);pen3=k*B(1.02);
 typedef array<B,MD*MD+1> AR;vector<AR>R(nt);atomic<int>nx(0);auto work=[&](int id){AR s;for(;;){int i=nx++;if(i>=n)break;if(i%np!=part)continue;for(int j=0;j<=i;j++){B t,o;for(int x=0;x<2;x++){G h=g[j];if(x){swap(h.a,h.c);for(int k=0;k<D;k++)swap(h.s[0][k],h.s[1][k]);}B a,b;pairel(g[i],h,a,b);t=t+a;o=o+b;}
   double w=i==j?1:2;for(int p=0;p<nd;p++)for(int q=0;q<=p;q++)s[p*MD+q]=s[p*MD+q]+B(w*.5)*(B(g[i].co[p])*B(g[j].co[q])+B(g[i].co[q])*B(g[j].co[p]))*t;s[MD*MD]=s[MD*MD]+B(w)*(B(g[i].co[0])*B(g[j].co[0]))*o;}}R[id]=s;};
 vector<thread>T;for(int i=0;i<nt;i++)T.emplace_back(work,i);for(auto&t:T)t.join();AR s;for(auto&r:R)for(int k=0;k<=MD*MD;k++)s[k]=s[k]+r[k];
 printf("PART %d %d n %d nd %d z %.17g eps0 %.17g Q",part,np,n,nd,z,eps0);for(int p=0;p<nd;p++)for(int q=0;q<=p;q++)printf(" %.17g %.3g",s[p*MD+q].m,s[p*MD+q].r*1.01);printf(" N11 %.17g %.3g\n",s[MD*MD].m,s[MD*MD].r*1.01);
 if(np==1){if(modeE){B e=Up+s[0]*inv(s[MD*MD]);printf("RESULT E upper %.12f radius %.2g\n",e.hi(),e.r);}
  else{ // -Q positive definite: ball Cholesky
   bool ok=true;B L[MD][MD];for(int p=0;p<nd&&ok;p++)for(int q=0;q<=p&&ok;q++){B x=-s[p*MD+q];for(int k=0;k<q;k++)x=x-L[p][k]*L[q][k];if(q<p)L[p][q]=x*inv(L[q][q]);else if(x.lo()>0)L[p][p]=bsqrt(x);else ok=false;}
   printf("RESULT Q %s directions %d z %.10f\n",ok?"NEGATIVE":"NOT",nd,z);}}}
