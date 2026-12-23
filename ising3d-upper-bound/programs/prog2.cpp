// Program 2: second check of the certificate. It shares no code with program 1.
// Integers of 64 bits for T, floating sums with an error bound for the averages, own interval arithmetic for the
// integrals J(x) (Lemma 5.1 of the paper) and for f > 0. Standard library functions used: sqrt, nextafter, ldexp, floor, ceil (exact by IEEE 754).
// build: c++ -O2 -std=c++17 -ffp-contract=off prog2.cpp -o prog2 ; usage: prog2 cert.txt P/Q ; exit code 0 and VERIFIED only if all conditions hold
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <cstdint>
#include <vector>
#include <array>
#include <map>
#include <set>
#include <string>
#include <algorithm>
using namespace std;typedef array<int,3> P3;typedef long long ll;
static const char*ask="?";static void refuse(const char*w){printf("RESULT program2 %s : REFUSED (%s)\n",ask,w);exit(1);}
// ---------------- intervals: every operation is rounded outwards by one unit in the last place
struct I{double lo,hi;};static double up(double x){return nextafter(x,INFINITY);}static double dn(double x){return nextafter(x,-INFINITY);}
static I operator+(I a,I b){return{dn(a.lo+b.lo),up(a.hi+b.hi)};}static I operator-(I a,I b){return{dn(a.lo-b.hi),up(a.hi-b.lo)};}
static I operator*(I a,I b){double p=a.lo*b.lo,q=a.lo*b.hi,r=a.hi*b.lo,s=a.hi*b.hi;return{dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s)))};}
static I pt(double x){return{x,x};}static I quo(double a,double b){double q=a/b;return{dn(q),up(q)};} // b>0
static I inv(I a){return{dn(1/a.hi),up(1/a.lo)};}static I root(I a){return{dn(sqrt(a.lo)),up(sqrt(a.hi))};}static double mag(I a){return max(fabs(a.lo),fabs(a.hi));}
static const I PI={0x1.921fb54442d18p+1,0x1.921fb54442d19p+1},LN2={0x1.62e42fefa39efp-1,0x1.62e42fefa39f0p-1};
static I isin(I x){I y=x*x,p=pt(1);for(int j=15;j>0;j--)p=pt(1)-y*p*quo(1,2.*j*(2*j+1));return x*p+I{-1e-18,1e-18};}   // 0<=x<=3.3, rest of the series below 3.3^33/33!
static I icos(I x){I y=x*x,p=pt(1);for(int j=15;j>0;j--)p=pt(1)-y*p*quo(1,2.*j*(2*j-1));return p+I{-1e-18,1e-18};}     // the same, 3.3^32/32!
static I expm(double y){ // e^{-y}, y>=0
  if(y>700)return{0,1e-300};double k=floor(y/0.6931471805599453+.5);I r=pt(k)*LN2-pt(y),p=pt(1);for(int j=18;j>0;j--)p=pt(1)+r*p*quo(1,j); // |r|<0.35, rest below 1e-24
  p=p+I{-1e-22,1e-22};return{ldexp(p.lo,-(int)k),ldexp(p.hi,-(int)k)};}
// ---------------- J(x) = int_0^oo p_{x1} p_{x2} p_{x3} ds, p_n(s) = e^{-2s} I_n(2s)
static const int M=2048;static const double S0=4096;static vector<I> q4,cs; // q4[m] = 4 sin^2(pi m/M), cs[m] = cos(2 pi m/M)
static void ptab(I s,I*p){for(int n=0;n<5;n++)p[n]=pt(0);for(int m=0;m<=M/2;m++){I y=s*q4[m],e={expm(max(0.,y.hi)).lo,expm(max(0.,y.lo)).hi};if(e.hi<1e-60){for(int n=0;n<5;n++)p[n]=p[n]+I{-1e-59,1e-59};break;}
    double w=(m==0||m==M/2?1.:2.)/M;for(int n=0;n<5;n++)p[n]=p[n]+pt(w)*e*cs[(long)n*m%M];}
  for(int n=0;n<5;n++)p[n].lo-=1e-60,p[n].lo=dn(p[n].lo);} // the M-point sum is p_n plus the terms p_{n+kM}, k != 0, together below 1e-100
static const double gx[8]={.0950125098376374401853193,.2816035507792589132304605,.4580167776572273863424194,.6178762444026437484466718,.7554044083550030338951012,.8656312023878317438804679,.9445750230732325760779884,.9894009349916499325961542},
 gw[8]={.1894506104550684962853967,.1826034150449235888667637,.1691565193950025381893121,.1495959888165767320815017,.1246289712555338720524763,.0951585116824927848099251,.0622535239386478928628438,.0271524594117540948517806};
static vector<I> Jall(const vector<P3>&X){
  for(int m=0;m<M;m++){int a=min(m,M-m);I s=isin(PI*pt((double)a/M));I t=s*s;q4.push_back(pt(4)*t);cs.push_back(pt(1)-pt(2)*t);}
  // defect of the 16-point rule on the Chebyshev polynomials T_0..T_31 (no other property of the nodes and weights is used)
  double sw=0;vector<double> def(32);vector<vector<I>> T(16,vector<I>(33));for(int i=0;i<16;i++){I x=pt(i<8?gx[i]:-gx[i-8]);T[i][0]=pt(1);T[i][1]=x;for(int k=2;k<33;k++)T[i][k]=k%2?pt(2)*T[i][k/2]*T[i][k/2+1]-x:pt(2)*T[i][k/2]*T[i][k/2]-pt(1);sw+=gw[i%8];}
  for(int k=0;k<32;k++){I s=pt(0);for(int i=0;i<16;i++)s=s+pt(gw[i%8])*T[i][k];if(k%2==0)s=s+quo(2,(double)k*k-1<0?1:(double)k*k-1)*pt(k?1:-1);def[k]=mag(s);}
  const double rho=5;double dsum=0,rk=1;for(int k=0;k<32;k++){dsum+=def[k]*rk;rk/=rho;}dsum+=(2+sw)*rk/(1-1/rho);dsum*=1+1e-10;
  vector<I> r(X.size(),pt(0));for(double a=0,b=1;b<=S0;a=b,b*=2){double c=(a+b)/2,h=(b-a)/2,bd=a==0?14800:1;vector<I> s(X.size(),pt(0)); // bd >= |integrand| on the ellipse; e^{9.6} < 14800
    for(int i=0;i<16;i++){I p[5];ptab(pt(c)+pt(h)*pt(i<8?gx[i]:-gx[i-8]),p);for(size_t j=0;j<X.size();j++)s[j]=s[j]+pt(gw[i%8])*p[X[j][0]]*p[X[j][1]]*p[X[j][2]];}
    double er=2*bd*h*dsum*(1+1e-10);for(size_t j=0;j<X.size();j++)r[j]=r[j]+pt(h)*s[j]+I{-er,er};}
  // tail from S0: p_n(s) = (4 pi s)^{-1/2} (1 - (4n^2-1)/(16 s) + e/s^2), |e| <= (sqrt 3/2) T_n(3/2) + 1e-9
  static const double T32[5]={1,1.5,3.5,9,23.5};I f=pt(4)*PI,A=inv(f*root(f)),rs=pt(1/64.);
  for(size_t j=0;j<X.size();j++){double B=0,q[7]={1,0,0,0,0,0,0};for(int i=0;i<3;i++){int n=X[j][i];double b=(4.*n*n-1)/16,E=.8660254037844388*T32[n]+1e-8;B+=b;for(int m=6;m>=0;m--)q[m]=q[m]+(m>0?q[m-1]*fabs(b):0)+(m>1?q[m-2]*E:0);}
    double Q=0;for(int m=6;m>1;m--)Q=Q/S0+q[m];Q*=1+1e-10;I e=quo(2*Q,5*S0*S0)*I{-1,1};r[j]=r[j]+A*rs*(pt(2)-quo(2*B,3*S0)+e);}
  return r;}
// ---------------- f > 0
struct Tm{I a;P3 n;};static vector<Tm> tm_;static double L2=0;static ll nbox=0;
static bool pos(double x,double y,double z,double h,int d){nbox++;double k[3]={x,y,z};I C[3][5],D[3][5];for(int j=0;j<3;j++){I c=icos(pt(k[j])),s=isin(pt(k[j]));C[j][0]=pt(1);D[j][0]=pt(0);C[j][1]=c;D[j][1]=pt(-1)*s;I u0=pt(0),u1=pt(1); // D = -n sin(nk) = -n sin k U_{n-1}(cos k)
    for(int n=2;n<5;n++){C[j][n]=pt(2)*c*C[j][n-1]-C[j][n-2];I u=pt(2)*c*u1-u0;u0=u1;u1=u;D[j][n]=pt(-n)*s*u;}}
  I v=pt(0),g[3]={v,v,v};for(auto&t:tm_){I a=C[0][t.n[0]],b=C[1][t.n[1]],c=C[2][t.n[2]];v=v+t.a*a*b*c;g[0]=g[0]+t.a*D[0][t.n[0]]*b*c;g[1]=g[1]+t.a*a*D[1][t.n[1]]*c;g[2]=g[2]+t.a*a*b*D[2][t.n[2]];}
  if(v.lo<=0||d>12)return false;if(v.lo-((mag(g[0])+mag(g[1])+mag(g[2]))*h+L2*h*h)*(1+1e-9)>1e-12)return true;
  double q=h/2;for(int i=0;i<8;i++)if(!pos(x+(i&1?q:-q),y+(i&2?q:-q),z+(i&4?q:-q),q*(1+1e-9),d+1))return false;return true;} // boxes overlap a little, so rounded centres do no harm
int main(int ac,char**av){
  if(ac<3)return 2;ask=av[2];FILE*f=fopen(av[1],"r");if(!f)refuse("no file");char w1[64],w2[64];auto in=[&]()->ll{ll x;if(fscanf(f,"%lld",&x)!=1)refuse("format");return x;};auto rd=[&](){P3 v;for(int&a:v)a=(int)in();return v;};
  if(fscanf(f,"%63s %63s",w1,w2)!=2||strcmp(w1,"ISING3D-UPPER-CERTIFICATE")||strcmp(w2,"1"))refuse("header");ll P=in(),Q=in(),sc=in();int ns=(int)in(),nb=(int)in();if(sc!=34||Q<=0||P<=Q||P>60000000)refuse("header");
  if(to_string(P)+"/"+to_string(Q)!=ask)refuse("r differs from the value asked for");const double SC=ldexp(1.,34);
  vector<P3> site;for(int n=0;n<=2;n++)for(int x=-2;x<=2;x++)for(int y=-2;y<=2;y++)for(int z=-2;z<=2;z++)if(abs(x)+abs(y)+abs(z)==n)site.push_back({x,y,z}); // bits: 0 origin; 1..6; 7..24 shell
  auto id=[&](P3 v){for(int i=0;i<25;i++)if(site[i]==v)return i;refuse("site outside the ball");return 0;};auto dist=[&](P3 a,P3 b){array<int,3> w;for(int j=0;j<3;j++)w[j]=abs(a[j]-b[j]);sort(w.rbegin(),w.rend());return w;};auto n1=[](P3 a){return a[0]+a[1]+a[2];};
  // infrared part
  const vector<P3> X={{0,0,0},{1,0,0},{1,1,0},{2,0,0},{1,1,1},{2,1,0},{3,0,0},{2,1,1},{2,2,0},{3,1,0},{4,0,0}};vector<ll> c;vector<pair<P3,P3>> pr;for(auto&x:X){if(rd()!=x)refuse("class list");c.push_back(in());P3 a=rd(),b=rd();id(a);id(b);if(dist(a,b)!=x)refuse("pair");if(llabs(c.back())>1LL<<45)refuse("numbers too large");pr.push_back({a,b});}
  // sets: class sums must be 0
  vector<pair<uint32_t,ll>> cs_;map<vector<P3>,ll> cl;double big=fabs((double)c[0]);
  auto canon=[&](const vector<P3>&S){vector<P3> best;int p[3]={0,1,2};do{for(int e=0;e<8;e++){vector<P3> T;for(auto&v:S)T.push_back({(e&1?-1:1)*v[p[0]],(e&2?-1:1)*v[p[1]],(e&4?-1:1)*v[p[2]]});sort(T.begin(),T.end());P3 o=T[0];for(auto&v:T)for(int j=0;j<3;j++)v[j]-=o[j];if(best.empty()||T<best)best=T;}}while(next_permutation(p,p+3));return best;};
  for(int i=0;i<ns;i++){int k=(int)in();ll a=in();if(k<2||k>24||k%2||llabs(a)>1LL<<45)refuse("set");vector<P3> S;uint32_t m=0;for(int j=0;j<k;j++){S.push_back(rd());m|=1u<<id(S.back());}if(__builtin_popcount(m)!=k)refuse("set");cl[canon(S)]+=a;cs_.push_back({m,a});big+=fabs((double)a);}
  for(auto&z:cl)if(z.second)refuse("a class of congruent sets has nonzero sum");
  // reflection blocks
  struct Bl{int kind,s;vector<int> F,R,L;vector<ll> G;};vector<Bl> B(nb);vector<vector<Bl*>> at(4);Bl*first[4]={0,0,0,0};
  auto refl=[](int k,P3 v)->P3{if(k==0)return{-v[0],v[1],v[2]};if(k==1)return{v[1],v[0],v[2]};if(k==2)return{1-v[0],v[1],v[2]};return{v[1]+1,v[0]-1,v[2]};};double gm[4]={0,0,0,0};ll nvec=0;
  for(auto&b:B){b.kind=(int)in();int nf=(int)in(),nr=(int)in();ll s=in();int nv=(int)in();if(b.kind<0||b.kind>3||nf<0||nf>13||nr<1||nr>9||s<0||s>=1<<nf||nv<1||nv>4096)refuse("block head");b.s=(int)s;nvec+=nv;int sgn=0;uint32_t used=0;
    for(int i=0;i<nf;i++){P3 v=rd();if(refl(b.kind,v)!=v)refuse("block sites");b.F.push_back(id(v));used|=1u<<id(v);}
    for(int i=0;i<nr;i++){P3 v=rd(),w=refl(b.kind,v);int d=b.kind==0?v[0]:b.kind==1?v[0]-v[1]:b.kind==2?2*v[0]-1:v[0]-v[1]-1;d=d>0?1:d<0?-1:0;if(!d||(sgn&&d!=sgn))refuse("block sites");sgn=d;b.R.push_back(id(v));b.L.push_back(id(w));used|=1u<<id(v)|1u<<id(w);}
    if(__builtin_popcount(used)!=nf+2*nr)refuse("block sites");size_t D=1u<<nr;vector<ll> V(nv*D);for(auto&x:V){x=in();if(llabs(x)>1LL<<31)refuse("block entries too large");}
    b.G.assign(D*D,0);for(size_t i=0;i<D;i++)for(size_t j=0;j<D;j++){double h=0;ll g=0;for(int k=0;k<nv;k++){h+=fabs((double)V[k*D+i]*(double)V[k*D+j]);if(h>4e18)refuse("block entries too large");g+=V[k*D+i]*V[k*D+j];}b.G[i*D+j]=g;gm[b.kind]=max(gm[b.kind],fabs((double)g));}
    if(!first[b.kind]){first[b.kind]=&b;at[b.kind].assign(1<<nf,nullptr);}if(b.F!=first[b.kind]->F||b.R!=first[b.kind]->R||at[b.kind][b.s])refuse("block head");at[b.kind][b.s]=&b;}
  if(fscanf(f,"%63s",w1)!=1||strcmp(w1,"END")||fscanf(f,"%63s",w1)==1)refuse("end mark");
  // Green integrals and f
  vector<I> J=Jall(X);I cj=pt(0),d6=pt(6)*(J[0]-J[1]);for(int i=0;i<11;i++)cj=cj+pt((double)c[i])*J[i];ll U=(ll)ceil(cj.hi)+1;double f0=0;for(ll a:c)f0+=(double)a;
  printf("J(0) in [%.12f, %.12f], 6(J(0)-J(e1)) in 1 + [%.1e, %.1e], U %.12f\n",J[0].lo,J[0].hi,d6.lo-1,d6.hi-1,U/SC);if(d6.lo>1||d6.hi<1)refuse("Green integrals");
  for(int i=0;i<11;i++){int p[3]={0,1,2};do{I a=quo((double)c[i],6);tm_.push_back({{a.lo/SC,a.hi/SC},{X[i][p[0]],X[i][p[1]],X[i][p[2]]}});}while(next_permutation(p,p+3));double s=n1(X[i]);L2+=.5*fabs((double)c[i])/SC*s*s;}
  L2*=1+1e-12;bool ok=true;double h0=0x1.921fb54442d18p+1/24;for(int a=0;a<12&&ok;a++)for(int b=0;b<=a&&ok;b++)for(int d=0;d<=b&&ok;d++)ok=pos((2*a+1)*h0,(2*b+1)*h0,(2*d+1)*h0,h0*(1+1e-7),0);
  if(!ok)refuse("f is not shown to be nonnegative");printf("f > 0: boxes %lld, f(0) %.6f\n",nbox,f0/SC);
  // T on all 2^25 patterns, average over the 7 inner spins with weight r^(H/2)
  for(int i=1;i<11;i++){ll v=-c[i]-(i==1?2*U:0);cs_.push_back({(1u<<id(pr[i].first))|(1u<<id(pr[i].second)),v});big+=fabs((double)v);}for(int k:{0,1,3})big+=gm[k];if(big>4e18)refuse("numbers too large");
  vector<pair<int,int>> bd;for(int a=0;a<7;a++)for(int b=a+1;b<25;b++)if(n1(dist(site[a],site[b]))==1)bd.push_back({a,b});printf("sets %d in %zu classes, blocks %d, vectors %lld, bonds %zu\n",ns,cl.size(),nb,nvec,bd.size());if(bd.size()!=36)return 3;
  double rh[161],q=sqrt((double)P/(double)Q);rh[80]=1;for(int i=1;i<=80;i++){rh[80+i]=rh[79+i]*q;rh[80-i]=1/rh[80+i];} // r^(E/2), only |E| <= 42 occurs; relative error below 110 * 1.2e-16
  auto ext=[](uint32_t s,const vector<int>&w){int x=0;for(size_t i=0;i<w.size();i++)x|=((s>>w[i])&1)<<i;return x;};vector<pair<int,int>> cr;Bl*bond=first[2];if(bond)for(size_t i=0;i<bond->R.size();i++)if(n1(dist(site[bond->R[i]],site[bond->L[i]]))==1)cr.push_back({bond->R[i],bond->L[i]});
  const int NS=1<<18;vector<double> val(NS),err(NS);
  for(int b=0;b<NS;b++){double Z=0,W=0,A=0;for(int t=0;t<128;t++){uint32_t s=(uint32_t)t|((uint32_t)b<<7);int H=0;for(auto&e:bd)H+=((s>>e.first)^(s>>e.second))&1?-1:1;
      ll T=-c[0];for(auto&z:cs_)T+=__builtin_parity(~s&z.first)?-z.second:z.second;
      for(int k:{0,1,3})if(first[k]){Bl*w=at[k][ext(s,first[k]->F)];if(w)T+=w->G[((size_t)ext(s,w->R)<<w->R.size())|ext(s,w->L)];}
      double e=rh[H+80];Z+=e;W+=e*(double)T;A+=e*fabs((double)T);
      if(bond){int x=0;for(auto&z:cr)x+=((s>>z.first)^(s>>z.second))&1?-1:1;double g=(double)bond->G[((size_t)ext(s,bond->R)<<bond->R.size())|ext(s,bond->L)]*rh[H-x+1+80];W+=g;A+=fabs(g);}}
    val[b]=W/Z;err[b]=A/Z*ldexp(1.,-42);} // 2^-42 = 2047 units of rounding; fewer than 700 are needed
  vector<array<int,18>> pm;int p[3]={0,1,2};do{for(int e=0;e<8;e++){array<int,18> z;for(int i=0;i<18;i++){P3 v=site[7+i];z[i]=id({(e&1?-1:1)*v[p[0]],(e&2?-1:1)*v[p[1]],(e&4?-1:1)*v[p[2]]})-7;}pm.push_back(z);}}while(next_permutation(p,p+3));
  vector<char> seen(NS,0);double mx=-1e300;int norb=0;for(int b=0;b<NS;b++)if(!seen[b]){double s=0,e=0;for(auto&z:pm){int im=0;for(int i=0;i<18;i++)im|=((b>>i)&1)<<z[i];for(int y:{im,NS-1-im}){s+=val[y];e+=err[y]+fabs(val[y])*1e-13;seen[y]=1;}}norb++;mx=max(mx,(s+e)/96*(1+(s+e>0?1e-14:-1e-14)));}
  I R=(pt(mx)+quo(2.*(double)(P*P+Q*Q),(double)(P*P-Q*Q))*pt((double)U))*pt(1/SC);
  printf("RESULT program2 r=%lld/%lld K=%.10f orbits %d max R %.9f : %s\n",P,Q,.5*log((double)P/Q),norb,R.hi,R.hi<0?"VERIFIED":"REFUSED (max R is not negative)");return R.hi<0?0:1;}
