// check.cpp: makes and checks the certificate; written from the text of the theorem alone. Blockade ring: words without neighbouring 1 (ring), H = (1/2) sum P sx P - De sum n.
// Interval arithmetic in double numbers (every operation rounded outwards by one unit; exp and log of the C library are widened by 1e-15 relative).
// usage: check make PIECES > CELLS | check cells CELLS | check box BOX | check ends | check controls        c++ -O3 -march=native -o check check.cpp
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <map>
#include <algorithm>
#include <sys/resource.h>
using namespace std;
static double dn(double x){return nextafter(x,-INFINITY);} static double up(double x){return nextafter(x,INFINITY);}
struct No{};
static void need(bool c){if(!c) throw No();}
struct I{double a,b; I(double x=0):a(x),b(x){} I(double x,double y):a(x),b(y){}};
static I operator+(I x,I y){return I(dn(x.a+y.a),up(x.b+y.b));} static I operator-(I x){return I(-x.b,-x.a);} static I operator-(I x,I y){return x+(-y);}
static I operator*(I x,I y){double p=x.a*y.a,q=x.a*y.b,r=x.b*y.a,s=x.b*y.b; return I(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));}
static I operator/(I x,I y){need(y.a>0||y.b<0); double p=x.a/y.a,q=x.a/y.b,r=x.b/y.a,s=x.b/y.b; return I(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));}
static I Exp(I x){return I(max(0.,exp(x.a)*(1-1e-15)),up(exp(x.b)*(1+1e-15)));}
static I Log(I x){need(x.a>0); double p=log(x.a),q=log(x.b); return I(dn(p-1e-15*fabs(p)),up(q+1e-15*fabs(q)));}
static I Sqrt(I x){need(x.a>=0); return I(max(0.,dn(sqrt(x.a))),up(sqrt(x.b)));}
static I Pow(I x,I y){ if(x.b<=0) return I(0); if(x.a<=0) return I(0,Exp(y*Log(I(x.b))).b); return Exp(y*Log(x)); }
static I sq(I x){return x*x;}
static double P0(I x){return max(0.,x.b);}                                    // upper bound, not below 0
/* ------------------------------------------------ traces */
struct Ring{int n; vector<uint32_t> w; vector<int> nb,off,rep,mul; vector<double> cnt;};
static Ring make(int n,bool blk){ Ring R; R.n=n; uint32_t M=(1u<<n)-1; vector<int> ix(M+1,-1);
  auto rot=[&](uint32_t s){return ((s<<1)|(s>>(n-1)))&M;}; auto good=[&](uint32_t s){return !blk||!(s&rot(s));};
  for(uint32_t s=0;s<=M;s++) if(good(s)){ix[s]=R.w.size(); R.w.push_back(s);} R.off.push_back(0);
  for(uint32_t s:R.w){ R.cnt.push_back(__builtin_popcount(s)); for(int j=0;j<n;j++) if(ix[s^(1u<<j)]>=0) R.nb.push_back(ix[s^(1u<<j)]); R.off.push_back(R.nb.size()); }
  vector<char> seen(R.w.size(),0); long tot=0;
  for(size_t i=0;i<R.w.size();i++) if(!seen[i]){ int m=0; uint32_t s=R.w[i],r=0; for(int j=0;j<n;j++) if(s>>j&1) r|=1u<<(n-1-j);
    for(int k=0;k<n;k++){ if(!seen[ix[s]]){seen[ix[s]]=1;m++;} if(!seen[ix[r]]){seen[ix[r]]=1;m++;} s=rot(s); r=rot(r);} R.rep.push_back(i); R.mul.push_back(m); tot+=m; }
  if(tot!=(long)R.w.size()){puts("FAIL orbits");exit(1);} return R; }
static const int W=8;
struct Val{I L,G;};                                                          // log Z and d log Z / d De
/* M = V + De N (De >= 0) or V + |De|(n/2 - N): entries >= 0. Tr M^k for k <= 2K by M^k e_s for one word s per orbit; then the exponential series with a tail bound. */
static void heat(const Ring&R,const double*De,const vector<double>&beta,vector<Val>*out){ int n=R.n,d=R.w.size(); double bm=*max_element(beta.begin(),beta.end()),rs=0;
  vector<double> dg((size_t)d*W),x((size_t)d*W),y((size_t)d*W); double SC=1;
  for(int p=0;p<d;p++) for(int l=0;l<W;l++){ dg[p*W+l]=De[l]>=0?De[l]*R.cnt[p]:-De[l]*(n/2.-R.cnt[p]); rs=max(rs,dg[p*W+l]+.5*(R.off[p+1]-R.off[p])); }
  double hf=.5;
  auto mul=[&](const double*x,double*y){ for(int p=0;p<d;p++){ double h[W]={0}; for(int q=R.off[p];q<R.off[p+1];q++){const double*z=x+(size_t)R.nb[q]*W; for(int l=0;l<W;l++) h[l]+=z[l];} for(int l=0;l<W;l++) y[p*W+l]=hf*h[l]+dg[p*W+l]*x[p*W+l]; } };
  fill(x.begin(),x.end(),1.); double lam=0; for(int k=0;k<60;k++){ mul(x.data(),y.data()); double mx=0; for(int l=0;l<W;l++){double a=0,b=0; for(int p=0;p<d;p++){a+=x[p*W+l]*y[p*W+l]; b+=x[p*W+l]*x[p*W+l];} mx=max(mx,a/b); double s=0; for(int p=0;p<d;p++) s=max(s,y[p*W+l]); for(int p=0;p<d;p++) x[p*W+l]=y[p*W+l]/s;} lam=mx; }
  SC=ldexp(1.,(int)lround(log2(lam))); for(double&z:dg) z/=SC; hf=.5/SC; lam/=SC;      // exact scaling by a power of 2
  double X=bm*SC*lam; int K=(int)((X+10*sqrt(X)+60)/2); vector<double> t((2*K+1)*W,0.),tn((2*K+1)*W,0.);
  for(size_t o=0;o<R.rep.size();o++){ double w=R.mul[o]; fill(x.begin(),x.end(),0.); for(int l=0;l<W;l++){x[(size_t)R.rep[o]*W+l]=1; t[l]+=w; tn[l]+=w*R.cnt[R.rep[o]];}
    for(int k=1;k<=K;k++){ mul(x.data(),y.data()); double a[W]={0},b[W]={0},e[W]={0},f[W]={0}; for(int p=0;p<d;p++){double c=R.cnt[p]; for(int l=0;l<W;l++){double u=x[p*W+l]*y[p*W+l],v=y[p*W+l]*y[p*W+l]; a[l]+=u;b[l]+=v;e[l]+=c*u;f[l]+=c*v;}}
      for(int l=0;l<W;l++){t[(2*k-1)*W+l]+=w*a[l];t[2*k*W+l]+=w*b[l];tn[(2*k-1)*W+l]+=w*e[l];tn[2*k*W+l]+=w*f[l];} x.swap(y); } }
  int K2=2*K; double eps=(K2*(n+2.)+d+R.rep.size()+3.*K2+10)*1.2e-16; I E(1-eps,1+eps);
  for(int l=0;l<W;l++){ double tk=t[K2*W+l]; if(!(tk>1e-200&&tk<1e200)){puts("FAIL scale");exit(1);}     // errors from underflow: below dim^2 K2 (n+4) 2^-1074, far below eps*tk
    double mu=exp(log(tk*(1+eps))/K2)*(1+1e-13);                                              // >= the norm of M/SC
    for(size_t i=0;i<beta.size();i++){ double z=beta[i]*SC,c=ldexp(1.,-600),S=0,T=0; for(int k=0;k<=K2;k++){ if(k) c=c*z/k; S+=c*t[k*W+l]; T+=c*tn[k*W+l]; }
      double q=z*mu/(K2+1); if(!(q<.99)||!(S<1e300)){puts("FAIL series");exit(1);} double tl=c*tk*(1+2*eps)*q/(1-q)*(1+1e-12); if(tl>1e-7*S){puts("FAIL tail");exit(1);}
      I s=I(S)*E+I(0,tl),r=I(T)*E+I(0,tl*n/2); Val v; v.L=Log(s)+I(600)*Log(I(2)); if(De[l]<0) v.L=v.L+I(beta[i])*I(De[l])*I(n)/I(2); v.G=I(beta[i])*r/s; out[l].push_back(v); } } }
/* ------------------------------------------------ the two rules */
static double ff(double u){need(u<.5); return (sq(I(u))/(I(2)*sq(I(1)-I(u)))).b;}
struct Out{double gap; int J; double split,C;};                               // split: E_1 - E_0 on the shortest rings; E_1 - E_0 <= C exp(-N/1000)
/* one level: bound of E_1 - E_0 for EVERY N >= 2n, even or odd */
static double oneLevel(double p,double q,double b,bool odd=true){ double g=INFINITY; I B(b); need(p<.5&&q<.5);
  for(int j=0;j<60;j++,B=B*I(2)){ I A=I(1)-(I(1)-I(q))*sq(I(1)-I(p)); double p1=ff(P0(A)); double q1=ff(P0(I(1)-(I(1)-I(p1))*sq(I(1)-I(q))));
    I r=I(p)/(I(1)-I(p)),r1=I(p1)/(I(1)-I(p1)),T=sq((I(1)-I(q))/(I(1)+r1))/sq(I(1)+sq(r)); if(odd) T=T*(I(1)-r1); need(T.a>.5); I y=Sqrt(I(2)*I(T.a)-I(1)); y.b=min(y.b,1-1e-16); g=min(g,(Log((I(1)+y)/(I(1)-y))/B).a);
    if(p<1e-9&&q<1e-9){ double m=max(max(p,q),1e-60); return min(g,(Log(I(1)/(I(5)*I(m))-I(1))/B).a); } p=p1;q=q1; }
  throw No(); }
/* Lemma: sum X <= S1, sum X^2 >= S2, sum X(1-X) <= G */
static void squeeze(I S1,I S2,I G,double&s,double&x0,double&x1){ double g=P0(G); need(g<.25); need((I(3)-I(2)*I(g)-S1).a>0); s=(I(g)/(I(1)-I(2)*I(g))).b; I r=I(S2.a)-sq(I(s)); need((r-I(1)).a>0); x0=Sqrt(r/I(2)).a; x1=Sqrt(r-I(1)).a; }
static double outside(double v,double e,double t){ v=max(v,0.);e=max(e,0.); need(v<.04&&t<.55); double r=.4; I V(v),E(e),T(t);
  for(int i=0;i<60;i++){ I R(r); r=min(r,((V*(I(1)-R)+E*T*T/(I(1)-R))/(I(1)-R-T)).b); } for(int i=0;i<60;i++){ I R(r); r=min(r,((V+I(3)*R*R+(E*T*T+I(2)*T*R*R)/sq(I(1)-R))/I(2)).b); } return r; }
struct Dat{double u,d,e1,e2,v;};
/* G <= (1+e)(2-del+y)^2/2 - (k/2)(1+(1-del)^2)^2 for all 0 <= del <= m; the second term is taken at the same number m, so no rounding of m can hurt */
static I width(double e,double y,I k,double m){ I c=I(1)-I(m),low=I((k*sq(I(1)+c*c)/I(2)).a); if((I(2)*k*c*(I(1)+c*c)-(I(1)+I(e))*(I(2)+I(y))).a>=0) return (I(1)+I(e))*sq(I(2)-I(m)+I(y))/I(2)-low; return (I(1)+I(e))*sq(I(2)+I(y))/I(2)-low; }
static Dat step(Dat D,double n,bool any,double*gp=0,double*spl=0,double b=1){ I nu=any?I(2.5):I(2)+I(1)/I(n); I c1=I(1)-I(D.d); need(D.u<1&&D.d<1); I S1=(I(1)+I(D.e1))*sq(I(2)+I(D.u))/I(2),S2=(I(1)-I(D.v))*sq(I(1)+c1*c1)/I(2); double s,x0,x1;
  squeeze(S1,S2,width(D.e1,D.u,I(1)-I(D.v),D.d),s,x0,x1); I lo=any?I(2):nu; I sn=Pow(I(s),lo),un=Pow(I(D.u),lo),o=I(1)-Pow(c1,nu)+un,X0=Pow(I(x0),nu); need((X0+Pow(I(x1),nu)-sn-o*o).a>0);
  double x=(I(1)-(sn+o*o)/X0).a; need(x>0); double q=any?x:Pow(I(x),I(2)/nu).a; Dat N; N.d=P0(I(1)-I(q)); q=1-N.d; q=dn(q); N.u=sq(I(s)/I(x0)).b; double rq=Sqrt(I(q)).a,dl=(I(1)-I(rq)).b,y=(I(s)/I(x0)).b;
  double t1=((I(2)+sq(I(s)))/sq(I(1)+c1*c1)).b,t2=(I(1)-sq((I(1)+I(D.v))/(I(1)-I(D.v)))/I(2)).a,z=0,r=0,rp=0; need(t2>0);
  for(int i=0;i<4;i++){ I A=(I(1)+I(D.e2))*sq(I(2)+I(y))/I(2),B=I(t2)*sq(I(1)+I(q)); double a0,a1; squeeze(A,B,width(D.e2,y,I(2)*I(t2),dl),z,a0,a1); N.e1=P0(I(2)*(I(2)+sq(I(z)))/sq(I(1)+I(q))-I(1)); r=outside(D.v,N.e1,t1); rp=(I(2)*sq(I(r))/(I(1)-I(D.v))).b; need(rp<.3); t2=max(t2,(sq(I(1)-I(rp))/I(2)).a); }
  I f=I(1)-I(rp),DD=I(N.e1)+I(1)-f*f; N.e2=P0(I(4)*DD/(f*f)+I(8)*sq(sq(I(rp)))/sq(f*f));
  I h=S2-sq(I(s)); double v4=(I(1)-h*h/sq(I(2)+sq(sq(I(D.u))))).b,t4=((I(2)+sq(sq(I(s))))/sq(I(1)+sq(c1*c1))).b,e4=P0(I(2)*(I(2)+sq(sq(I(z))))/sq(I(1)+sq(I(q)))-I(1)); double r4=outside(v4,e4,t4),p4=(I(2)*sq(I(r4))/(I(1)-I(v4))).b; need(p4<.3); N.v=P0(I(1)-sq(I(1)-I(p4)));
  if(gp){ *gp=-1; try{ double v5=(I(1)-sq(sq(h/I(2)))/sq(I(1)+sq(I(D.u))/I(2))).b,t5=((I(2)+sq(I(s)))/sq(I(1)+sq(sq(c1*c1)))).b,e5=P0(I(2)*(I(2)+sq(I(z)))/sq(I(1)+sq(sq(I(q))))-I(1)); double r5=max(outside(v5,e5,t5),1e-300); I w0=(I(1)-I(v5))/I(2); need(r5<w0.a);
      double g=(Log(I(w0.a)/I(r5))/I(b)).a; double p5=(I(2)*sq(I(r5))/(I(1)-I(v5))).b; I m=I(1)-I(p5); double k=(Sqrt(I(P0(I(e5)+I(1)-m*m)))/m).b; need(k<.5); *spl=(Log((I(1)+I(k))/(I(1)-I(k)))/(I(2)*I(b))).b; *gp=g; }catch(No){} }
  return N; }
static Out twoLevel(Dat D,double n,double b,bool any=false){ Out R; R.gap=-1; R.J=0; R.split=R.C=0; double g=INFINITY;
  for(int j=0;j<40;j++){ double m=max(max(max(D.u,D.d),max(D.e1,D.e2)),max(D.v,1e-60));             // closing lemma at level j: all further levels have at least this gap
    if(m<=1e-4&&j>R.J) R.gap=max(R.gap,min(g,(Log(I(1)/(I(2400)*I(m)))/I(b)).a)); if(m<1e-11){ need(4*n/1000<(Log(I(1)/(I(2400)*I(m)))).a); R.C=max(R.C,(I(47)/(I(2400)*I(b))).b); break; }
    double a,s; Dat N=step(D,n,any,&a,&s,b); if(a<0){R.J=j+1;g=INFINITY;R.gap=-1;R.C=0;} else { need(s<a); g=min(g,a); if(j==R.J)R.split=s; R.C=max(R.C,(I(s)*Exp(I(4*n)/I(1000))).b);} D=N; n*=2; b*=2; }      // s < a: E_1 is simple
  need(R.gap>0); return R; }
/* ------------------------------------------------ cells */
typedef map<pair<int,int>,Val> Tab;                                           // (ring, k): inverse temperature b/2, b, 2b for k = 0, 1, 2
struct Cell{ int n; double a,c; const Tab*A,*C; I h; double s[3]; bool kn[3][4]; double t[3][4][3]; I co[3][4][6]; double y0[3];
  Cell(int n,double a,double c,const Tab&A,const Tab&C):n(n),a(a),c(c),A(&A),C(&C),h(I(c)-I(a)){ for(int k=0;k<3;k++){ s[k]=0; y0[k]=0; if(A.count({n,k})) s[k]=(C.at({n,k}).L.a-A.at({n,k}).L.a)/((c-a)*n); for(int r=0;r<4;r++){kn[k][r]=false; if(r>=2&&k>=1&&A.count({n-4*r+2,k})) nodes(k,r);} } }
  double U(int N,int k,I x)const{ I p=A->at({N,k}).L,q=C->at({N,k}).L; return (p+x*((q-p)/h-I(N)*I(s[k]))).b; }
  double Lw(int N,int k,I x)const{ Val p=A->at({N,k}),q=C->at({N,k}); I g=I(N)*I(s[k]); return max((p.L+x*(p.G-g)).a,(q.L-q.G*(h-x)-g*x).a); }
  void nodes(int k,int r){ int N0=n-4*r+2; double l[6],m[6]; for(int i=0;i<2*r;i++) l[i]=A->at({N0+2*i,k}).L.a; double Y=exp(l[2*r-1]-l[2*r-2]); y0[k]=Y; for(int i=0;i<2*r;i++) m[i]=exp(l[i]-l[2*r-1]+(2*r-1-i)*log(Y));
    double M[3][4]; for(int i=0;i<r;i++){for(int j=0;j<r;j++)M[i][j]=m[i+j]; M[i][r]=-m[i+r];} for(int i=0;i<r;i++){int q=i; for(int j=i;j<r;j++) if(fabs(M[j][i])>fabs(M[q][i]))q=j; swap(M[i],M[q]); if(M[i][i]==0)return; for(int j=0;j<r;j++) if(j!=i){double f=M[j][i]/M[i][i]; for(int z=i;z<=r;z++)M[j][z]-=f*M[i][z];}}
    double c[4]; for(int i=0;i<r;i++)c[i]=M[i][r]/M[i][i]; c[r]=1; auto P=[&](double y){double v=0; for(int i=r;i>=0;i--)v=v*y+c[i]; return v;}; double z[3]; int f=0; const int G=20000; for(int i=0;i<G&&f<r;i++){double p=1.2*i/G,q=1.2*(i+1)/G; if((P(p)<0)!=(P(q)<0)){for(int it=0;it<60;it++){double o=(p+q)/2; if((P(p)<0)!=(P(o)<0))q=o; else p=o;} z[f++]=p;}}
    if(f<r||z[0]<1e-5) return; int md=n/2+2*r-1; auto pw=[&](double x,int e){I v(1); for(int i=0;i<e;i++)v=v*I(x); return v;}; int q2=2*r; double zz[6]; for(int i=0;i<q2;i++)zz[i]=z[i/2]; vector<vector<I>> T(q2); for(int i=0;i<q2;i++)T[0].push_back(pw(zz[i],md));
    for(int e=1;e<q2;e++) for(int j=0;j+e<q2;j++) T[e].push_back(e==1&&j%2==0?I(md)*pw(zz[j],md-1):(T[e-1][j+1]-T[e-1][j])/(I(zz[j+e])-I(zz[j]))); vector<I> Po(q2,I(0)),Q(1,I(1));
    for(int e=0;e<q2;e++){ for(size_t i=0;i<Q.size();i++)Po[i]=Po[i]+T[e][0]*Q[i]; vector<I> Z(Q.size()+1,I(0)); for(size_t i=0;i<Q.size();i++){Z[i+1]=Z[i+1]+Q[i]; Z[i]=Z[i]-I(zz[e])*Q[i];} Q=Z; }
    for(int i=0;i<q2;i++){ if(Po[i].a<=0&&Po[i].b>=0) return; co[k][r][i]=Po[i]; } kn[k][r]=true; }
  double two(int k,I x)const{ double best=((I(1)+I(n)/I(2))*I(Lw(n,k,x))-I(n)/I(2)*I(U(n-2,k,x))).a; I lY=Log(I(y0[k]>0?y0[k]:1)); double ref=A->at({n,k}).L.a;
    for(int r=2;r<4;r++) if(kn[k][r]){ I v(0); for(int i=0;i<2*r;i++){int N=n-4*r+2+2*i; I z=co[k][r][i]; v=v+z*Exp(I(z.a>0?Lw(N,k,x):U(N,k,x))+I(2*r-1-i)*lY-I(ref));} if(v.a>0) best=max(best,(I(n/2)*lY+I(ref)+Log(I(v.a))).a); } return best; }
  void eta(I x,double&V,double&e)const{ e=Exp(I(U(n+1,1,x))-I(1.5)*I(Lw(n,1,x))+I(U(n-2,1,x))/I(2)).b; V=((I(1)+I(e))/I(2)).b; }
  vector<double> data(char mode)const{ vector<double> m(mode=='D'?2:5,0.); const int np=12; for(int j=0;j<np;j++){ I x=h*I(j,j+1)/I(np); double V,e; eta(x,V,e); double u0=U(n,1,x),w0=Lw(n,1,x); I g=(I(s[2])-I(2)*I(s[1]))*x*I(n); vector<double> z;
      double l1=two(1,x),l2=two(2,x); if(mode=='D'){ double w=min(V,1.); I k=sq(I(w))+sq(I(1)-I(w)); z={P0(I(1)-Exp(I(l1)-I(2)*I(u0))),P0(I(1)-Exp(I(l2)+I(2)*g-I(4)*I(u0))/sq(k))}; }
      else{ double P=Exp(I(l1)-I(2)*I(u0)).a; need(P>.25&&P<V&&V<1); auto H=[&](double y){I t=I(1)-I(y); return ((I(1)-I(P)-I(2)*I(y)*t)/t).b;}; double rS=max(H(P),H(V)),u=(I(max(rS,0.))/I(P)).b; need((I(1)-I(u)-I(V)).a>0); double v1=((I(P)-sq(I(V)))/(I(1)-I(V))).a; need(v1>0); double d=P0(I(1)-I(v1)/I(V));
        double e1=P0(I(2)*Exp(I(U(n,2,x))+g-I(2)*I(w0))-I(1)); I g2=(I(s[1])-I(2)*I(s[0]))*x*I(n); double vh=P0(I(1)-I(2)*Exp(I(w0)+g2-I(2)*I(U(n,0,x)))),th=Exp(I(u0)+g2-I(2)*I(Lw(n,0,x))).b; double rh=outside(vh,e1,th),rp=(I(2)*sq(I(rh))/(I(1)-I(vh))).b; need(rp<.3); I f=I(1)-I(rp);
        double e2=P0(I(4)*(I(e1)+I(1)-f*f)/(f*f)+I(8)*sq(sq(I(rp)))/sq(f*f)); double v=P0(I(1)-I(8)*Exp(I(l2)+I(2)*g-I(4)*I(u0))/sq(I(1)+sq(I(e)))); z={u,d,e1,e2,v}; }
      for(size_t i=0;i<z.size();i++) m[i]=max(m[i],z[i]); } return m; } };
static double r3(double x,bool upw){ if(x<=0) return upw?1e-12:0; double k=pow(10,floor(log10(x))-2); double y=(upw?ceil(x/k*(1+1e-9)):floor(x/k*(1-1e-9)))*k; char s[40]; snprintf(s,40,"%.3g",y); return atof(s); }
struct Line{char m;int n;double b;long A,C;vector<double> z;double gap;};
static map<int,Ring> rings; static const Ring&ring(int n,bool blk=true){int k=blk?n:-n; if(!rings.count(k)) rings[k]=make(n,blk); return rings[k];}
static vector<Tab> table(char mode,int n,double b,const vector<double>&g,bool blk=true){ vector<Tab> T(g.size()); for(int N:{n+1,n,n-2,n-4,n-6,n-8,n-10}) if(N>=2){ vector<int> ks; if(N==n+1) ks={1}; else if(N==n&&mode=='O') ks={0,1,2}; else ks={1,2}; vector<double> be; for(int k:ks) be.push_back(b*ldexp(1.,k-1));
    for(size_t i=0;i<g.size();i+=W){ double De[W]; for(int l=0;l<W;l++) De[l]=g[min(i+l,g.size()-1)]; vector<Val> o[W]; heat(ring(N,blk),De,be,o); for(int l=0;l<W&&i+l<g.size();l++) for(size_t k=0;k<ks.size();k++) T[i+l][{N,ks[k]}]=o[l][k]; } } return T; }
static Out last; static double chain(char m,int n,double b,const vector<double>&z){ if(m=='D') return oneLevel(z[0],z[1],b); last=twoLevel({z[0],z[1],z[2],z[3],z[4]},n,b); need(last.J==0); return last.gap; }
static int single(char mode,int n,double b,double a,double c,bool blk,double damage,const char*name){ vector<Tab> T=table(mode,n,b,{a,c},blk); if(damage!=0) for(auto&t:T) for(int k=1;k<3;k++){t[{n-2,k}].L=t[{n-2,k}].L+I(damage);} try{ Cell Z(n,a,c,T[0],T[1]); auto z=Z.data(mode); double g=chain(mode,n,b,z); printf("%-58s mode %c: passes, gap >= %.5f\n",name,mode,g); return 1; }catch(No){ printf("%-58s mode %c: refused\n",name,mode); return 0; } }
int main(int ac,char**av){ string md=ac>1?av[1]:""; setvbuf(stdout,0,_IOLBF,0);
  if(md=="make"||md=="cells"){ FILE*f=fopen(av[2],"r"); char s[400]; vector<Line> L;
    while(fgets(s,400,f)){ if(s[0]=='#')continue; Line l; if(md=="make"){ double lo,hi; int nc,geo; if(sscanf(s," %c %d %lf %lf %lf %d %d",&l.m,&l.n,&l.b,&lo,&hi,&nc,&geo)!=7)continue; vector<long> g; for(int i=0;i<=nc;i++) g.push_back(lround((geo?lo*pow(hi/lo,(double)i/nc):lo+(hi-lo)*i/nc)*16384)); for(int i=0;i<nc;i++) if(g[i+1]>g[i]){l.A=g[i];l.C=g[i+1];L.push_back(l);} }
      else{ double z[5]; int k=0,p=0; if(sscanf(s," %c %d %lf %ld %ld%n",&l.m,&l.n,&l.b,&l.A,&l.C,&p)!=5){printf("FAIL line %s",s);return 1;} char*q=s+p; k=l.m=='D'?2:5; for(int i=0;i<k;i++) z[i]=strtod(q,&q); l.gap=strtod(q,&q); l.z.assign(z,z+k); L.push_back(l);} }
    fclose(f); long bad=0; struct Gr{char m;int n;double b;long A,C;double gap;int k;double sp,ex;}; vector<Gr> gr; double cov[2][2]; int have[2]={0,0}; long prev[2]={0,0};
    for(size_t i=0;i<L.size();){ size_t j=i; while(j<L.size()&&j-i<(size_t)(W-1)&&L[j].m==L[i].m&&L[j].n==L[i].n&&L[j].b==L[i].b&&(j==i||L[j].A==L[j-1].C)) j++; vector<double> g; g.push_back(L[i].A/16384.); for(size_t k=i;k<j;k++) g.push_back(L[k].C/16384.); auto T=table(L[i].m,L[i].n,L[i].b,g);
      for(size_t k=i;k<j;k++){ Line&l=L[k]; int o=l.m=='O'; if(have[o]&&prev[o]!=l.A){printf("FAIL hole at %ld\n",l.A);bad++;} if(!have[o])cov[o][0]=l.A/16384.; have[o]=1; prev[o]=l.C; cov[o][1]=l.C/16384.;
        try{ Cell Z(l.n,g[k-i],g[k-i+1],T[k-i],T[k-i+1]); auto z=Z.data(l.m); if(md=="make"){ printf("%c %d %.17g %ld %ld",l.m,l.n,l.b,l.A,l.C); vector<double> w; for(double x:z){w.push_back(r3(x,true)); printf(" %.3g",w.back());} double G=chain(l.m,l.n,l.b,w); printf(" %.3g\n",r3(G,false)); }
          else{ for(size_t q=0;q<z.size();q++) need(z[q]<=l.z[q]); double G=chain(l.m,l.n,l.b,l.z); need(G>=l.gap); if(!gr.size()||gr.back().m!=l.m||gr.back().n!=l.n||gr.back().b!=l.b) gr.push_back({l.m,l.n,l.b,l.A,l.C,l.gap,0,0,0}); Gr&e=gr.back(); e.C=l.C; e.gap=min(e.gap,l.gap); e.k++; if(o){e.sp=max(e.sp,last.split); e.ex=max(e.ex,last.C/max(1.,l.A/16384.));} } }
        catch(No){ bad++; if(bad<9) printf("# NOT closed %c %d %g %ld %ld\n",l.m,l.n,l.b,l.A,l.C); } }
      i=j; }
    struct rusage ru; getrusage(RUSAGE_SELF,&ru);
    if(md=="cells"){ double w[2][2]={{1e9,1e9},{1e9,1e9}}; for(auto&l:L){int o=l.m=='O'; w[o][0]=min(w[o][0],l.gap); w[o][1]=min(w[o][1],2.*l.n);} int mx=0; for(auto&l:L) mx=max(mx,2*l.n);
      double X=0; for(auto&e:gr){ X=max(X,e.ex); printf("%s  De %9.4f to %9.4f  n %2d  b %8.5f  cells %3d  gap >= %-7.4g for N >= %d",e.m=='D'?"one":"two",e.A/16384.,e.C/16384.,e.n,e.b,e.k,e.gap,2*e.n); if(e.m=='O') printf("  E1-E0 <= %.1e for %d <= N <= %d",e.sp,2*e.n,8*e.n); puts(""); } if(have[1]) { bool g=X<1/400.; bad+=!g; printf("E1-E0 <= %.5f max(1,De) exp(-N/1000) for every even N >= %d, below 1/400: %s\n",X*1.0001+1e-5,mx,g?"yes":"FAIL"); }
      for(int o=0;o<2;o++) if(have[o]) printf("RESULT %s: De from %.5f to %.5f without hole, smallest gap bound %.4f, N >= %d\n",o?"two levels (E_2 - E_0)":"one level (E_1 - E_0)",cov[o][0],cov[o][1],w[o][0],mx); }
    fprintf(md=="make"?stderr:stdout,"RESULT %s: %zu cells, not closed %ld, peak memory %ld MB %s\n",md.c_str(),L.size(),bad,ru.ru_maxrss/1048576,bad?"FAIL":"OK"); return bad!=0; }
  if(md=="box"){ FILE*f=fopen(av[2],"r"); char s[400]; char pn=0; Dat p{}; int rows=0,bad=0,ends=0; while(fgets(s,400,f)){ if(s[0]=='#')continue; char c; int k; Dat d; if(sscanf(s," %c %d %lf %lf %lf %lf %lf",&c,&k,&d.u,&d.d,&d.e1,&d.e2,&d.v)!=7) continue; if(c==pn){ try{ Dat q=step(p,2,true); rows++; if(!(q.u<=d.u&&q.d<=d.d&&q.e1<=d.e1&&q.e2<=d.e2&&q.v<=d.v)){bad++; printf("row %c %d too small: %.4g %.4g %.4g %.4g %.4g\n",c,k,q.u,q.d,q.e1,q.e2,q.v);} }catch(No){bad++;printf("row %c %d refused\n",c,k);} } else if(pn&&max(max(max(p.u,p.d),max(p.e1,p.e2)),p.v)>1e-4) bad++; else ends++; pn=c; p=d; }
    fclose(f); if(max(max(max(p.u,p.d),max(p.e1,p.e2)),p.v)>1e-4) bad++; double lo=0,hi=.02; for(int i=0;i<30;i++){ double m=(lo+hi)/2; try{ Dat d{m,m,m,m,m}; int k=0; while(max(max(max(d.u,d.d),max(d.e1,d.e2)),d.v)>1e-4){d=step(d,2,true); need(++k<40);} lo=m; }catch(No){hi=m;} }
    printf("largest box with five equal sides: %.3e\nRESULT box: %d rows, %d chains, wrong %d %s\n",lo,rows,ends,bad,bad?"FAIL":"OK"); return bad!=0; }
  if(md=="ends"){ int ok=0; for(double D:{8.,9.,10.}){ double c=6; try{ I e=Exp(-I(c)),l=Exp(-I(c)/sq(I(D))),k=sq(sq(I(1)+e)); double p=P0(I(1)-l/k),q=P0(I(1)-l*l/(k*k)); double g=oneLevel(p,q,c); printf("De <= -%g: p %.4f q %.4f gap >= %.4f |De| for every N >= 4, even or odd\n",D,p,q,g); ok+=D==10&&g>=.103; }catch(No){printf("De <= -%g: refused\n",D); ok-=D==10;} }
    for(double D:{160.,250.,300.,400.}) for(double c:{20.,24.}){ auto U=[&](int N,int k){ auto x=[&](double M){return Exp(I(-.75)*I(c)*I(k)*I(M));}; I s=N==2?I(2)+x(1):N==3?I(3)*x(.5)+x(1.5):I(2)+I(4)*x(1)+x(2); return (Exp(I(c*k*N)/sq(I(D)))*s).b; };
      try{ double e=(I(U(3,1))/Exp(I(.75)*Log(I(2)))).b,V=((I(1)+I(e))/I(2)).b,P=(I(2)/sq(I(U(2,1)))).a; need(P<V&&P>.25&&V<1); auto H=[&](double y){I t=I(1)-I(y); return ((I(1)-I(P)-I(2)*I(y)*t)/t).b;}; double u=(I(max(H(P),H(V)))/I(P)).b; need(V+u<1); double d=(I(1)-(I(P)-sq(I(V)))/(I(1)-I(V))/I(V)).b; Dat q{u,d,P0(I(U(2,2))/I(2)-I(1)),P0(I(U(2,4))/I(2)-I(1)),P0(I(1)-I(4)/sq(I(U(4,1))))};
        Out o=twoLevel(q,2,c); printf("De >= %g c %g: %.1e %.1e %.1e %.1e %.1e gap >= %.4f De, N >= %d, E1-E0 <= %.1e De, <= %.5f De exp(-N/1000)\n",D,c,q.u,q.d,q.e1,q.e2,q.v,o.gap,4<<o.J,o.split,o.C*1.0001+1e-5); ok+=(D==400&&c==20&&o.J==0&&o.gap>=.065&&o.C<1/400.); }catch(No){printf("De >= %g c %g: refused\n",D,c);} }
    printf("RESULT ends %s\n",ok==2?"OK":"FAIL"); return ok!=2; }
  if(md=="controls"){ int good=0,bad=0; double t=655./1000; t=floor(t*16384)/16384; double w=1/16384.;
    good+=single('D',10,7,-1.03125,-1.015625,true,0,"right phase De -1.03"); good+=single('O',10,10,2,2.00390625,true,0,"right phase De 2.00"); good+=single('D',8,7,-.5,-.49,false,0,"ring without blockade (free atoms: one level is true)");
    bad+=single('D',12,12,t,t+w,true,0,"transition, n 12"); bad+=single('O',12,14,t,t+w,true,0,"transition, n 12"); bad+=single('D',16,24,t,t+w,true,0,"transition, n 16"); bad+=single('O',16,24,t,t+w,true,0,"transition, n 16");
    bad+=single('D',10,10,2,2.00390625,true,0,"wrong phase De 2"); bad+=single('O',10,7,-1.03125,-1.015625,true,0,"wrong phase De -1.03"); bad+=single('O',14,14,.25,.2509765625,true,0,"wrong phase De .25"); bad+=single('D',14,14,1.5,1.5009765625,true,0,"wrong phase De 1.5");
    bad+=single('O',8,7,2,2.0078125,false,0,"ring without blockade"); bad+=single('O',8,7,1.2,1.2078125,false,0,"ring without blockade"); bad+=single('O',10,10,2,2.00390625,true,.01,"Z of n-2 atoms damaged by 1 per cent"); bad+=single('D',10,7,-1.03125,-1.015625,true,.05,"Z of n-2 atoms damaged by 5 per cent");
    printf("RESULT controls: %d of 3 right cases pass, %d of 12 wrong cases pass %s\n",good,bad,good==3&&bad==0?"OK":"FAIL"); return !(good==3&&bad==0); }
  puts("usage: see the first lines"); return 2; }
