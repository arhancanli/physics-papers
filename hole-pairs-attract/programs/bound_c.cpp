// PROGRAM C: lower bound for two holes of the t-J_z model, t=1, all spin states, even L>=64 (Section 3 of the paper). Written without the code of A and B.
// phi: table on T; outside T a function G(b). Outside the block S phi is the least solution of the row system (Howard steps for G); all rows are tested again
// in double precision with a slack of 1e-7. Near sets are unions of connected components, for all q in the half plane; D is the difference of two values of b.
// Block: complex Cholesky at the corners of an m-gon, minus 1e-6. Then the rows are tested with ordinary spins on the torus of side 64.
// usage: bound_c nS nS2 nT Q B h m seed  J:g:eta ...      needs LAPACK: macOS -framework Accelerate, elsewhere -llapack
#ifdef __APPLE__
#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>
typedef __LAPACK_int lint;
#else
typedef int lint;
extern "C" void zpotrf_(const char*,const int*,double*,const int*,int*);
#endif
#include <sys/resource.h>
#include <array>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <map>
#include <random>
#include <set>
#include <unordered_map>
#include <vector>
#include <algorithm>
using namespace std;
typedef complex<double> cd;
static double mem(){rusage r;getrusage(RUSAGE_SELF,&r);double m=r.ru_maxrss/
#ifdef __APPLE__
 1e6;
#else
 1e3;
#endif
 if(m>800){puts("STOP memory");exit(3);}return m;}
const int GW=121,OX=60;                 // plane window
static inline int S_(int x,int y){return (x+OX)*GW+(y+OX);}
static inline int sx(int s){return s/GW-OX;} static inline int sy(int s){return s%GW-OX;}
static const int NBR[4]={GW,1,-GW,-1};
const int O0=OX*GW+OX;
const int MX=26;
typedef array<int16_t,MX> Cfg;          // [0]=second hole (site code, hole 0 at O0), [1]=number of flipped sites, then sorted sites
struct Hs{size_t operator()(const Cfg&c)const{uint64_t h=1469598103934665603ULL;for(int i=0;i<2+c[1];i++){h^=(uint16_t)c[i];h*=0x9E3779B97F4A7C15ULL;h^=h>>31;}return h;}};
struct Map{vector<uint32_t> t;size_t mask=0;vector<Cfg> v;void init(size_t n){size_t s=1024;while(s<2*n)s*=2;t.assign(s,~0u);mask=s-1;for(size_t i=0;i<v.size();i++)t[slot(v[i])]=i;}
  size_t slot(const Cfg&c)const{size_t i=Hs()(c)&mask;while(t[i]!=~0u&&!(v[t[i]]==c))i=(i+1)&mask;return i;}
  int find(const Cfg&c)const{size_t i=slot(c);return t[i]==~0u?-1:(int)t[i];}
  int add(const Cfg&c,bool&nw){if(2*(v.size()+1)>t.size())init(2*v.size()+1024);size_t i=slot(c);nw=t[i]==~0u;if(nw){t[i]=v.size();v.push_back(c);}return t[i];}};
// put (h0,h1;F) into normal form: the other hole minus the hole at the origin has y>0 or (y=0,x>0). returns the exchange sign
static int nf(int h0,int h1,const int*F,int n,Cfg&c){int dx=sx(h1)-sx(h0),dy=sy(h1)-sy(h0),sg=1;if(dy<0||(dy==0&&dx<0)){swap(h0,h1);sg=-1;}int sh=O0-h0;c.fill(0);c[0]=h1+sh;if(n>MX-2){puts("too many flips");exit(2);}c[1]=n;for(int i=0;i<n;i++)c[2+i]=F[i]+sh;sort(c.begin()+2,c.begin()+2+n);return sg;}
static int brokenF(const int*H,int nh,const int*F,int n){int b=0;for(int i=0;i<n;i++)for(int d=0;d<4;d++){int z=F[i]+NBR[d];bool sk=false;for(int k=0;k<nh;k++)sk|=z==H[k];for(int k=0;k<n&&!sk;k++)sk|=z==F[k];b+=!sk;}return b;}
static int brok(const Cfg&c){int H[2]={O0,c[0]},F[MX];for(int i=0;i<c[1];i++)F[i]=c[2+i];return brokenF(H,2,F,c[1]);}
static int nadj(const Cfg&c){int d=c[0]-O0;return d==1||d==-1||d==GW||d==-GW;}
// the hop of hole H[i] to H[i]+NBR[d]; the electron keeps its spin, so the value relative to the Neel pattern changes
static bool hopF(const int*H,int nh,const int*F,int n,int i,int d,int*H2,int*F2,int&n2){int x=H[i],y=x+NBR[d];for(int k=0;k<nh;k++)if(H[k]==y)return false;for(int k=0;k<nh;k++)H2[k]=H[k];H2[i]=y;n2=0;bool on=false;for(int k=0;k<n;k++)if(F[k]==y)on=true;else F2[n2++]=F[k];if(!on)F2[n2++]=x;return true;}
template<class Fn> static void hops(const Cfg&c,Fn f){int H[2]={O0,c[0]},F[MX],H2[2],F2[MX+2],n2;for(int i=0;i<c[1];i++)F[i]=c[2+i];for(int i=0;i<2;i++)for(int d=0;d<4;d++)if(hopF(H,2,F,c[1],i,d,H2,F2,n2)){Cfg e;int s=nf(H2[0],H2[1],F2,n2,e);f(e,s,d);}}
// ---------------- near sets by components
struct Near{vector<int> H;int BE;vector<int> Z;vector<vector<int>> C;vector<int> cb;vector<int8_t> val,hin;vector<int> q;int rc[GW],cc[GW],nr=0,nc=0,tleft=0,bd=0;vector<int> blk;
  Near(vector<int> h,int be):H(h),BE(be),val(GW*GW,0),hin(GW*GW,0),blk(GW*GW,0){memset(rc,0,sizeof rc);memset(cc,0,sizeof cc);for(int a:H)val[a]=3;for(int a:H)for(int d=0;d<4;d++){int y=a+NBR[d];if(val[y]!=3){hin[y]++;tleft++;}}
    for(int a:H)for(int i=-2;i<=2;i++)for(int j=-2;j<=2;j++){int m=abs(i)+abs(j);if(m<1||m>2)continue;int s=a+i*GW+j;if(val[s]!=3&&find(Z.begin(),Z.end(),s)==Z.end())Z.push_back(s);}
    for(size_t i=0;i<Z.size();i++){q.assign(1,Z[i]);put(Z[i],0);val[Z[i]]=2;tleft-=hin[Z[i]];}
    vector<int> o(C.size());for(size_t i=0;i<o.size();i++)o[i]=i;stable_sort(o.begin(),o.end(),[&](int a,int b){return cb[a]<cb[b];});vector<vector<int>> C2;vector<int> c2;for(int i:o){C2.push_back(C[i]);c2.push_back(cb[i]);}C=C2;cb=c2;}
  vector<int> in;
  void put(int s,size_t k){int e=0;for(int d=0;d<4;d++)e+=val[s+NBR[d]]==2;bd+=e;val[s]=1;in.push_back(s);if(!rc[s/GW]++)nr++;if(!cc[s%GW]++)nc++;size_t m=q.size();
    if(bd<=BE&&2*(nr+nc)-tleft<=BE){for(int d=0;d<4;d++){int z=s+NBR[d];if(val[z]==0&&find(q.begin(),q.end(),z)==q.end())q.push_back(z);}rec(k+1);q.resize(m);}
    if(!--rc[s/GW])nr--;if(!--cc[s%GW])nc--;in.pop_back();val[s]=0;bd-=e;}
  void rec(size_t k){if(k==q.size()){C.push_back(in);cb.push_back(bd);return;}int s=q[k];
    {int e=0;for(int d=0;d<4;d++)e+=val[s+NBR[d]]==1;if(bd+e<=BE&&2*(nr+nc)-(tleft-hin[s])<=BE){bd+=e;val[s]=2;tleft-=hin[s];rec(k+1);tleft+=hin[s];val[s]=0;bd-=e;}}
    put(s,k);}
  vector<int> F;template<class Fn> void unions(size_t st,int b,Fn&f){f(F,b);for(size_t j=st;j<C.size();j++){if(b+cb[j]>BE)break;bool bad=false;for(int s:C[j])if(blk[s]){bad=true;break;}if(bad)continue;
      for(int s:C[j]){blk[s]++;for(int d=0;d<4;d++)blk[s+NBR[d]]++;F.push_back(s);}unions(j+1,b+cb[j],f);for(int s:C[j]){blk[s]--;for(int d=0;d<4;d++)blk[s+NBR[d]]--;F.pop_back();}}}
};
// multiset of D as counts: digit D+3 (0..6), 4 bits each
static uint32_t dkey(const vector<int>&H,const vector<int>&F,int b){uint32_t k=0;int H2[2],F2[64],n2;for(size_t i=0;i<H.size();i++)for(int d=0;d<4;d++)if(hopF(H.data(),H.size(),F.data(),F.size(),i,d,H2,F2,n2)){int D=brokenF(H2,H.size(),F2,n2)-b;if(D<-3||D>3){puts("D range");exit(2);}k+=1u<<(4*(D+3));}return k;}
struct Row{int a,b;uint32_t k;bool operator<(const Row&o)const{return a!=o.a?a<o.a:b!=o.b?b<o.b:k<o.k;}};
// all 0/1 patterns on the sites at distance 1,2: smallest number of broken bonds next to a hole for every D
static map<uint32_t,int> patterns(const vector<int>&H){vector<int> Z,A;auto hole=[&](int s){return find(H.begin(),H.end(),s)!=H.end();};for(int a:H)for(int d=0;d<4;d++){int y=a+NBR[d];if(!hole(y)&&find(A.begin(),A.end(),y)==A.end())A.push_back(y);}Z=A;for(int y:A)for(int d=0;d<4;d++){int z=y+NBR[d];if(!hole(z)&&find(Z.begin(),Z.end(),z)==Z.end())Z.push_back(z);}
  int n=Z.size();auto bit=[&](int s){return (int)(find(Z.begin(),Z.end(),s)-Z.begin());};vector<pair<int,int>> bo;for(int i=0;i<(int)A.size();i++)for(int d=0;d<4;d++){int z=A[i]+NBR[d];if(hole(z))continue;int j=bit(z);if(j<(int)A.size()&&j<i)continue;bo.push_back({i,j});}
  struct Hop{int y;uint32_t mx,my;};vector<Hop> hp;for(int x:H)for(int d=0;d<4;d++){int y=x+NBR[d];if(hole(y))continue;Hop h{bit(y),0,0};for(int e=0;e<4;e++){int z=x+NBR[e];if(z!=y&&!hole(z))h.mx|=1u<<bit(z);int w=y+NBR[e];if(w!=x&&!hole(w))h.my|=1u<<bit(w);}hp.push_back(h);}
  unordered_map<uint32_t,int> M;for(uint32_t p=0;p<(1u<<n);p++){int b=0;for(auto&e:bo)b+=((p>>e.first)^(p>>e.second))&1;uint32_t k=0;for(auto&h:hp){uint32_t v=((p>>h.y)&1)?p:~p;int D=__builtin_popcount(v&h.mx)-__builtin_popcount(~v&h.my);k+=1u<<(4*(D+3));}auto it=M.find(k);if(it==M.end())M[k]=b;else if(b<it->second)it->second=b;}
  return map<uint32_t,int>(M.begin(),M.end());}
const int BM=60;
int main(int ac,char**av){setvbuf(stdout,0,_IOLBF,0);if(ac<10)return 1;int nS=atoi(av[1]),nS2=atoi(av[2]),nT=atoi(av[3]),Qr=atoi(av[4]),Br=atoi(av[5]),hr=atoi(av[6]),m=atoi(av[7]);unsigned seed=atoi(av[8]);
  Map T;T.init(1<<19);auto seedc=[&](int x,int y){Cfg c;nf(O0,O0+x*GW+y,0,0,c);return c;};
  auto ball=[&](vector<int> fr,int n){for(int l=0;l<n;l++){vector<int> nw;for(int i:fr){Cfg c=T.v[i];hops(c,[&](const Cfg&e,int,int){bool w;int j=T.add(e,w);if(w)nw.push_back(j);});}fr=nw;}return fr;};
  vector<int> f1,f2;{bool w;for(auto p:{array<int,2>{1,0},{0,1}})f1.push_back(T.add(seedc(p[0],p[1]),w));f1=ball(f1,nS);for(auto p:{array<int,2>{1,1},{1,-1},{2,0},{0,2}})f2.push_back(T.add(seedc(p[0],p[1]),w));f2=ball(f2,nS2);}
  int NS=T.v.size();f1.insert(f1.end(),f2.begin(),f2.end());ball(f1,nT);size_t n0=T.v.size();
  auto half=[&](int R){vector<array<int,2>> q;for(int x=-R;x<=R;x++)for(int y=0;y<=R;y++)if(abs(x)+y<=R&&(y>0||x>0))q.push_back({x,y});return q;};
  {vector<int> fr;for(auto&q:half(Qr)){int h=O0+q[0]*GW+q[1];Near N({O0,h},Br);auto f=[&](const vector<int>&F,int){Cfg c;nf(O0,h,F.data(),F.size(),c);bool w;int j=T.add(c,w);if(w)fr.push_back(j);};N.unions(0,0,f);}ball(fr,hr);}
  int N=T.v.size();vector<int> bi(N),ai(N);int ext=0;for(int i=0;i<N;i++){bi[i]=brok(T.v[i]);ai[i]=nadj(T.v[i]);auto u=[&](int s){ext=max(ext,max(abs(sx(s)),abs(sy(s))));};u(T.v[i][0]);for(int k=0;k<T.v[i][1];k++)u(T.v[i][2+k]);}
  // symmetry of T is not used, but it is tested: number of members whose rotated copy is missing
  {long miss=0;for(int i=0;i<N;i++){int F[MX];auto r=[&](int s){return S_(-sy(s),sx(s));};for(int k=0;k<T.v[i][1];k++)F[k]=r(T.v[i][2+k]);Cfg c;nf(O0,r(T.v[i][0]),F,T.v[i][1],c);miss+=T.find(c)<0;}printf("S %d  T %d (ball %zu) extent %d  rotated copies missing %ld  %.0f MB\n",NS,N,n0,ext,miss,mem());}
  const int NOH=INT32_MIN;struct A8{int v[8];};vector<A8> nb(N),on;vector<int8_t> ob,oa;struct Sh{int i,j,s,d;};vector<Sh> sb;Map O;O.init(1<<20);
  for(int i=0;i<N;i++){int k=0;for(int&z:nb[i].v)z=NOH;Cfg c=T.v[i];hops(c,[&](const Cfg&e,int s,int d){int j=T.find(e);if(j<0){if(i<NS){puts("S touches outside of T");exit(2);}bool w;O.add(e,w);nb[i].v[k++]=-1-brok(e);}else{nb[i].v[k++]=j;if(i<NS&&j<NS)sb.push_back({i,j,s,d});}});}
  int NO=O.v.size();on.resize(NO);ob.resize(NO);oa.resize(NO);for(int o=0;o<NO;o++){int k=0;for(int&z:on[o].v)z=NOH;ob[o]=brok(O.v[o]);oa[o]=nadj(O.v[o]);hops(O.v[o],[&](const Cfg&e,int,int){int j=T.find(e);on[o].v[k++]=j<0?-1-brok(e):j;});}
  printf("next to T: %d  %.0f MB\n",NO,mem());{Map z;swap(O,z);}
  // ---------- rows for c outside T without neighbour in T
  set<Row> R;{Near N1({O0},10);set<pair<int,uint32_t>> one;long c1=0;auto f=[&](const vector<int>&F,int b){c1++;int H[1]={O0};if(brokenF(H,1,F.data(),F.size())!=b){puts("b differs");exit(2);}one.insert({b,dkey({O0},F,b)});};N1.unions(0,0,f);auto p1=patterns({O0});
    for(auto&r:one)for(auto&s:one)for(int e=0;e<=10;e+=(e?2:4))if(r.first+s.first+e<=10)R.insert({0,r.first+s.first+e,r.second+s.second});
    for(auto&r:p1)for(auto&s:p1)for(int b=max(11,r.second+s.second);b<=BM+3;b++)R.insert({0,b,r.first+s.first});
    long tot=0,oct=0,inT=0;for(auto&q:half(7)){int h=O0+q[0]*GW+q[1];int a=abs(q[0])+q[1]==1;Near N2({O0,h},10);long k=0;auto g=[&](const vector<int>&F,int b){k++;vector<int> H={O0,h};uint32_t key=dkey(H,F,b);Cfg c;nf(O0,h,F.data(),F.size(),c);if(T.find(c)<0)R.insert({a,b,key});else inT++;for(int e=4;b+e<=10;e+=2)R.insert({a,b+e,key});};N2.unions(0,0,g);tot+=k;if(q[0]>=q[1]&&q[1]>=0)oct+=k;}
    for(auto&q:half(4))if(q[0]>=q[1]){int a=q[0]+q[1]==1;auto p=patterns({O0,O0+q[0]*GW+q[1]});for(auto&r:p)for(int b=max(11,r.second);b<=BM+3;b++)R.insert({a,b,r.first});}
    printf("near sets: one hole %ld (patterns %zu), two holes |q|<=7: %ld in the half plane, %ld in the octant, %ld in T; rows %zu  %.0f MB\n",c1,p1.size(),tot,oct,inT,R.size(),mem());}
  vector<Row> rows(R.begin(),R.end());R.clear();
  vector<int> uf(N);for(int i=0;i<N;i++)uf[i]=i;function<int(int)> fd=[&](int i){while(uf[i]!=i)i=uf[i]=uf[uf[i]];return i;};for(int i=0;i<N;i++)for(int z:nb[i].v)if(z>=0)uf[fd(i)]=fd(z);for(int i=0;i<N;i++)uf[i]=fd(i);
  bool all=true;
  for(int q=9;q<ac;q++){double J,g,eta;if(sscanf(av[q],"%lf:%lf:%lf",&J,&g,&eta)!=3)return 1;const double dl=1e-5;auto w=[&](int b,int a){return J*b/2-a*J*(1+g)/4-eta;};
    // phi on S: Perron vector of T without signs, every component scaled to maximum 1
    vector<double> u(N,0.),y(N);{for(int i=0;i<N;i++)u[i]=exp(-.5*bi[i]);double st=.07;for(int it=0;it<400;it++){for(int i=0;i<N;i++){double s=0;for(int z:nb[i].v)if(z>=0)s+=u[z];double v=J*bi[i]/2-ai[i]*J*(1+g)/4;y[i]=st*v<.8?u[i]*(1-st*v)+st*s:s/(v+5);}vector<double> mx(N,0.);for(int i=0;i<N;i++)mx[uf[i]]=max(mx[uf[i]],y[i]);for(int i=0;i<N;i++)u[i]=max(y[i]/mx[uf[i]],1e-200);}}
    for(int i=NS;i<N;i++)u[i]=0;vector<double> G(BM+1,0.);auto GV=[&](const vector<double>&g_,int b){return g_[min(b,BM)];};
    auto val=[&](const A8&a,const vector<double>&gg){double s=0;for(int z:a.v)if(z>=0)s+=u[z];else if(z!=NOH)s+=gg[min(-1-z,BM)];return s;};
    auto rv=[&](const Row&r,const vector<double>&gg){double s=0;for(int d=0;d<7;d++){int c=(r.k>>(4*d))&15;if(c)s+=c*gg[min(max(r.b+d-3,0),BM)];}return s;};
    bool ok=true;for(auto&r:rows)if(w(r.b,r.a)<=2*dl)ok=false;double ch=1;int outer=0;
    for(;outer<1500&&ok&&ch>1e-11;outer++){ch=0;for(int i=N-1;i>=NS;i--){double wi=w(bi[i],ai[i])-dl;if(wi<=0){ok=false;break;}double n=val(nb[i],G)/wi;ch=max(ch,fabs(n-u[i])/(n+1e-300));u[i]=n;}if(!ok)break;
      for(int h=0;h<30;h++){vector<double> X(BM+1,0.);vector<int> arg(BM+1,-1);auto G0=G;for(size_t i=0;i<rows.size();i++){auto&r=rows[i];double v=rv(r,G0)/(w(r.b,r.a)-dl);int b=min(r.b,BM);if(v>X[b]){X[b]=v;arg[b]=i;}}
        for(int o=0;o<NO;o++){double v=val(on[o],G0)/(w(ob[o],oa[o])-dl);int b=min<int>(ob[o],BM);if(v>X[b]){X[b]=v;arg[b]=-2-o;}}
        double c2=0;for(int b=0;b<=BM;b++)c2=max(c2,(X[b]-G0[b])/(X[b]+1e-300));if(c2<1e-13)break;
        // policy evaluation: solve G = P G + s for the chosen rows
        const int n=BM+1;vector<double> M(n*(n+1),0.);auto at=[&](int r,int c)->double&{return M[r*(n+1)+c];};for(int b=0;b<n;b++){at(b,b)=1;if(arg[b]==-1){at(b,n)=X[b];continue;}if(arg[b]>=0){auto&r=rows[arg[b]];double wi=w(r.b,r.a)-dl;for(int d=0;d<7;d++){int c=(r.k>>(4*d))&15;if(c)at(b,min(max(r.b+d-3,0),BM))-=c/wi;}}else{int o=-2-arg[b];double wi=w(ob[o],oa[o])-dl;for(int z:on[o].v)if(z>=0)at(b,n)+=u[z]/wi;else if(z!=NOH)at(b,min(-1-z,BM))-=1/wi;}}
        for(int c=0;c<n;c++){int p=c;for(int r=c;r<n;r++)if(fabs(at(r,c))>fabs(at(p,c)))p=r;for(int k=0;k<=n;k++)swap(at(p,k),at(c,k));for(int r=0;r<n;r++)if(r!=c){double f=at(r,c)/at(c,c);if(f!=0)for(int k=c;k<=n;k++)at(r,k)-=f*at(c,k);}}
        for(int b=0;b<n;b++){double v=at(b,n)/at(b,b);if(!(v>=0)||v>1e6)ok=false;G[b]=max(v,X[b]);}if(!ok)break;ch=max(ch,c2);}
    }
    if(!ok||outer>=1500){printf("J %g g %g eta %g: no positive function outside (outer %d change %.1e)\n",J,g,eta,outer,ch);all=false;continue;}
    // final tests of all rows as they stand
    for(double&z:G)z*=1+1e-9;for(int i=NS;i<N;i++)u[i]*=1+1e-9;double mn[4]={9,9,9,9};for(int i=NS;i<N;i++)mn[0]=min(mn[0],w(bi[i],ai[i])-val(nb[i],G)/u[i]);for(int o=0;o<NO;o++)mn[1]=min(mn[1],w(ob[o],oa[o])-val(on[o],G)/G[min<int>(ob[o],BM)]);for(auto&r:rows)mn[2]=min(mn[2],w(r.b,r.a)-rv(r,G)/G[min(r.b,BM)]);mn[3]=w(BM+4,1)-8;bool rok=mn[0]>1e-7&&mn[1]>1e-7&&mn[2]>1e-7&&mn[3]>0;
    vector<double> dg(NS);for(int i=0;i<NS;i++){dg[i]=w(bi[i],ai[i]);for(int z:nb[i].v)if(z>=NS)dg[i]-=u[z]/u[i];}
    auto chol=[&](cd z1,cd z2,double shift){vector<cd> A((size_t)NS*NS,0.);cd z[4]={z1,z2,conj(z1),conj(z2)};for(auto&h:sb)A[h.i+(size_t)NS*h.j]-=double(h.s)*z[h.d];double tr=0;for(int i=0;i<NS;i++){A[i+(size_t)NS*i]+=dg[i]-shift;tr+=fabs(A[i+(size_t)NS*i].real());}lint n=NS,info;
#ifdef __APPLE__
      zpotrf_("U",&n,(__LAPACK_double_complex*)A.data(),&n,&info);
#else
      zpotrf_("U",&n,(double*)A.data(),&n,&info);
#endif
      return make_pair((int)info,tr);};
    int nc=0,bad=0;double tr=0,rho=1/cos(M_PI/m)*(1+1e-13);for(int x=0;x<m/2;x++)for(int y=0;y<m/2;y++){if(make_pair(m/2-1-x,m/2-1-y)<make_pair(x,y))continue;auto r=chol(polar(rho,(2*x+1)*M_PI/m),polar(rho,(2*y+1)*M_PI/m),1e-6);nc++;bad+=r.first!=0;tr=max(tr,r.second);}
    double low=0;{double l=-1,h=3;for(int t=0;t<16;t++){double e=(l+h)/2;bool good=true;for(auto p:{pair<cd,cd>{1.,1.},{cd(0,1),cd(0,1)},{1.,cd(0,1)}})if(chol(p.first,p.second,e).first){good=false;break;}if(good)l=e;else h=e;}low=l;}
    bool good=rok&&!bad&&tr*4*(NS+2)*2.3e-16<5e-7;all&=good;
    printf("J %g g %g eta %g: E2-E0 >= %.5f  outer %d  smallest slack: table %.1e next %.1e rest %.1e high %.1f  corners %d failed %d; block minimum at three momenta %.4f  %s\n",J,g,eta,eta+2*J*(1+g),outer,mn[0],mn[1],mn[2],mn[3],nc,bad,low,good?"PROVED":"NOT PROVED");
    // raw spins on the 64-torus: rows of phi, broken bonds = parallel neighbours, hops move real spins
    if(rok){const int L=64;mt19937 rg(seed);vector<int8_t> s(L*L);auto id=[&](int x,int y){return ((x%L+L)%L)*L+((y%L+L)%L);};int h[2];auto par=[&](){long b=0;for(int x=0;x<L;x++)for(int y=0;y<L;y++){int a=s[id(x,y)];b+=a*s[id(x+1,y)]==1;b+=a*s[id(x,y+1)]==1;}return (int)b;};auto dif=[&](int a){return ((a+32)%64+64)%64-32;};
      auto look=[&](int&cl)->double{int x0=h[0]/L,y0=h[0]%L;int dx=dif(h[1]/L-x0),dy=dif(h[1]%L-y0);for(int pat=0;pat<2;pat++){int F[MX],n=0;bool ov=abs(dx)>20||abs(dy)>20;for(int a=0;a<L*L&&!ov;a++)if(s[a]){int nee=((a/L+a%L)&1)?-1:1;if(pat)nee=-nee;if(s[a]!=nee){if(n>=MX-4){ov=true;break;}int fx=dif(a/L-x0),fy=dif(a%L-y0);if(abs(fx)>25||abs(fy)>25)ov=true;F[n++]=S_(fx,fy);}}if(ov)continue;Cfg c;nf(O0,S_(dx,dy),F,n,c);int j=T.find(c);if(j>=0){cl=j<NS?0:1;return u[j];}}cl=2;return G[min(par(),BM)];};
      long cnt[4]={0,0,0,0},viol=0;double ms=1e9;for(int it=0;it<6000;it++){int pt=rg()&1;for(int a=0;a<L*L;a++)s[a]=(((a/L+a%L)&1)^pt)?-1:1;int ty=rg()%8;int cx=rg()%L,cy=rg()%L;
        if(ty==5){int r=1+rg()%5;for(int i=-r;i<=r;i++)for(int j=-r;j<=r;j++)if(i*i+j*j<=r*r)s[id(cx+i,cy+j)]=1;}if(ty==6){int wd=1+rg()%3;for(int i=0;i<wd;i++)for(int j=0;j<L;j++)s[id(cx+i,j)]*=-1;}if(ty==7&&rg()%4==0)for(auto&z:s)z=(rg()&1)?1:-1;
        int R0=ty==4?31:1+rg()%8;int ex,ey;do{ex=(int)(rg()%(2*R0+1))-R0;ey=(int)(rg()%(2*R0+1))-R0;}while(!ex&&!ey);h[0]=id(cx,cy);h[1]=id(cx+ex,cy+ey);if(ty==2||ty==3||ty==4){int k=rg()%4;for(int i=0;i<k;i++){int hh=h[rg()&1];int a=id(hh/L+(int)(rg()%5)-2,hh%L+(int)(rg()%5)-2);s[a]*=-1;}}s[h[0]]=s[h[1]]=0;
        int steps=rg()%14;for(int k=0;k<=steps;k++){const int dX[4]={1,0,-1,0},dY[4]={0,1,0,-1};if(k==steps||k%4==3){int c0;double p0=look(c0);if(c0==0)cnt[0]++;else{int b=par();int a=0;for(int d=0;d<4;d++)a|=id(h[0]/L+dX[d],h[0]%L+dY[d])==h[1];double sum=0;bool nT_=false;for(int i=0;i<2;i++)for(int d=0;d<4;d++){int x=h[i],y=id(x/L+dX[d],x%L+dY[d]);if(y==h[1-i])continue;swap(s[x],s[y]);h[i]=y;int c1;sum+=look(c1);nT_|=c1<2;h[i]=x;swap(s[x],s[y]);}double sl=w(b,a)-sum/p0;if(sl<0)viol++;if(sl<ms)ms=sl;cnt[c0==1?1:nT_?2:3]++;}}
          if(k==steps)break;int i=rg()&1,d=rg()&3;int x=h[i],y=id(x/L+dX[d],x%L+dY[d]);if(y==h[1-i])continue;swap(s[x],s[y]);h[i]=y;}}
      printf("   raw spins on the 64-torus: in S %ld, in T %ld, next to T %ld, elsewhere %ld; violated rows %ld, smallest slack %.2e  %.0f MB\n",cnt[0],cnt[1],cnt[2],cnt[3],viol,ms,mem());if(viol)all=false;}
    // variational energy of the signed matrix on T at three momenta (upper bound), complex Lanczos
    for(auto p:{pair<cd,cd>{1.,1.},{cd(0,1),cd(0,1)}}){cd z[4]={p.first,p.second,conj(p.first),conj(p.second)};static vector<A8> dir;static vector<int8_t> sg;if(dir.empty()){dir.resize(N);sg.resize(8*(size_t)N);for(int i=0;i<N;i++){int k=0;for(int&t:dir[i].v)t=0;hops(T.v[i],[&](const Cfg&,int s,int d){dir[i].v[k]=d;sg[8*(size_t)i+k]=s;k++;});}}
      vector<cd> a(N),b(N),c(N);mt19937 r(7);double nn=0;for(int i=0;i<N;i++){a[i]=exp(-double(bi[i]))*cd((int)(r()%2000)-1000,(int)(r()%2000)-1000);nn+=norm(a[i]);}for(auto&t:a)t/=sqrt(nn);vector<double> al,be;for(int it=0;it<70;it++){double A=0;for(int i=0;i<N;i++){cd s=(J*(1+g)/4*(8-ai[i])+J*bi[i]/2)*a[i];for(int k=0;k<8;k++){int t=nb[i].v[k];if(t>=0)s-=double(sg[8*(size_t)i+k])*z[dir[i].v[k]]*a[t];}c[i]=s;A+=(conj(a[i])*s).real();}al.push_back(A);double B=0;for(int i=0;i<N;i++){c[i]-=A*a[i]+(it?be.back():0.)*b[i];B+=norm(c[i]);}B=sqrt(B);be.push_back(B);for(int i=0;i<N;i++){b[i]=a[i];a[i]=c[i]/B;}}
      double l=-60,h=60;for(int t=0;t<60;t++){double e=(l+h)/2,pv=1;int neg=0;for(size_t i=0;i<al.size();i++){pv=al[i]-e-(i?be[i-1]*be[i-1]/pv:0);neg+=pv<0;}if(neg)h=e;else l=e;}printf("   lowest energy on T at z=(%g%+gi)^2 (floating point, upper bound of E2-E0): %.5f\n",p.first.real(),p.first.imag(),h);}
  }
  printf("RESULT %s\n",all?"True":"False");return all?0:2;}
