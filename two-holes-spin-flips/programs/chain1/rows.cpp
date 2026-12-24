// Chain 1, lower bound for one hole (Section 5): reads a certificate (u on a list, G(b), epsilon-J) and checks the inequality (4.5)
// for every configuration. Every left side is a finite sum of positive terms, computed with rounding mode UPWARD; exp and powers by own upward series
// and products. No eigenvalue is computed. Compile: c++ -O2 -std=c++17 -frounding-math -ffp-contract=off
// usage: rows CERTIFICATE patterns.bin [de]    (de: control, the claimed value is raised by de)
// In this program e = epsilon - J (density term left out); the last line gives both.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cfenv>
#include <cstdint>
#include <cstring>
#include <vector>
#include <map>
#include <set>
#include <array>
#include <algorithm>
#include <unordered_map>
#include <unordered_set>
#include <random>
#include <string>
#pragma STDC FENV_ACCESS ON
using namespace std;
typedef pair<int,int> P;
const int M=48,Z=24; // grid of 48 rows, columns 0..47 in a 64-bit word, origin at (24,24)
struct S{ uint64_t r[M]; S(){memset(r,0,sizeof r);} bool operator==(const S&o)const{return !memcmp(r,o.r,sizeof r);} };
struct Hs{size_t operator()(const S&s)const{uint64_t h=0x9e3779b97f4a7c15ull;for(int i=0;i<M;i++){h=(h^s.r[i])*0xbf58476d1ce4e5b9ull;h^=h>>31;}return h;}};
static void chk(int x,int y){if(abs(x)>Z-3||abs(y)>Z-3){puts("GRID TOO SMALL");exit(1);}}
static inline bool g_(const S&s,int x,int y){return s.r[y+Z]>>(x+Z)&1;}
static inline void t_(S&s,int x,int y){chk(x,y);s.r[y+Z]^=1ull<<(x+Z);}
const int D4[4][2]={{1,0},{0,1},{-1,0},{0,-1}};
// number of broken bonds, by words; bonds at the hole (0,0) are not counted if hole
static int bq(const S&s,bool hole){int b=0;for(int i=0;i<M;i++){b+=__builtin_popcountll(s.r[i]^(s.r[i]<<1));if(i)b+=__builtin_popcountll(s.r[i]^s.r[i-1]);}if(hole)for(auto&d:D4)b-=g_(s,d[0],d[1]);return b;}
static S mv(const S&s,int dx,int dy){S o;for(int i=0;i<M;i++){int k=i+dy;if(!s.r[i])continue;if(k<2||k>=M-2){puts("GRID SHIFT");exit(1);}uint64_t w=dx>=0?s.r[i]<<dx:s.r[i]>>-dx;if(__builtin_popcountll(w)!=__builtin_popcountll(s.r[i])||(w&~((1ull<<(M-2))-4))){puts("GRID SHIFT X");exit(1);}o.r[k]=w;}return o;}
static S hop(const S&s,int d){int x=D4[d][0],y=D4[d][1];S o=s;bool a=g_(s,x,y);if(a)t_(o,x,y);else t_(o,0,0);return mv(o,-x,-y);} // relative spin a -> 1-a at the old hole site
static bool nonconst(const S&s,int x,int y,int v){// v<0: no hole
 auto f=[&](int a,int b)->int{return(v>=0&&!a&&!b)?v:g_(s,a,b);};int c=f(x,y);for(int i=-1;i<=1;i++)for(int j=-1;j<=1;j++)if(f(x+i,y+j)!=c)return true;return false;}
struct Fl{int x1,y1,x2,y2;bool sp;};
static void bbox(const S&s,int&x0,int&x1,int&y0,int&y1){x0=x1=y0=y1=0;for(int i=0;i<M;i++)if(s.r[i]){y0=min(y0,i-Z);y1=max(y1,i-Z);x0=min(x0,__builtin_ctzll(s.r[i])-Z);x1=max(x1,63-__builtin_clzll(s.r[i])-Z);}}
static void flips(const S&s,bool hole,vector<Fl>&out){out.clear();int x0,x1,y0,y1;bbox(s,x0,x1,y0,y1);int k=0;if(hole)for(auto&d:D4)k+=g_(s,d[0],d[1]);
 for(int x=x0-3;x<=x1+3;x++)for(int y=y0-3;y<=y1+3;y++)for(int d=0;d<2;d++){int a=x+D4[d][0],b=y+D4[d][1];if(hole&&((!x&&!y)||(!a&&!b)))continue;if(g_(s,x,y)!=g_(s,a,b))continue;bool near=hole&&(abs(x)+abs(y)==1||abs(a)+abs(b)==1),use=near;
  if(!use){if(!hole)use=nonconst(s,x,y,-1)||nonconst(s,a,b,-1);else for(int v=0;v<2;v++)if((v==0&&k<=2)||(v==1&&k>=2))use=use||nonconst(s,x,y,v)||nonconst(s,a,b,v);}
  if(!use)continue;bool sp=false;if(near){int k2=k;if(abs(x)+abs(y)==1)k2+=g_(s,x,y)?-1:1;if(abs(a)+abs(b)==1)k2+=g_(s,a,b)?-1:1;sp=k==2||k2==2;}out.push_back({x,y,a,b,sp});}}
double J,lam,ka,e,rt;int BM=80;const int TOP=400;vector<double> g(TOP+1),gh(TOP+1),RH(TOP+1),MF(TOP+1),MH(TOP+1),V0(TOP+1),V(TOP+1);unordered_map<S,double,Hs> U;
double kp[TOP+60],kn[TOP+60],g1,l2;
static double up_exp(double x){double s=1,t=1;for(int i=1;i<60;i++){t=t*x/i;s+=t;}return s+1e-18;}
static double expm1x(double x){double s=0,t=x;for(int i=2;i<60;i++){t=t*x/i;s+=t;}return s+1e-19;} // e^x-1-x
static double phi(const S&s,int b){auto it=U.find(s);return it!=U.end()?it->second:g[b];}
static double at(const vector<double>&a,int b){return b<=TOP?a[b]:a[TOP];}
// left side of (*) for a configuration, every event one by one; far: a domino far away is present as well (values g(b+6), no list)
static double lhs(const S&s,bool far){static vector<Fl> F;double t=0;int k=0;for(auto&d:D4)k+=g_(s,d[0],d[1]);int ad=far?6:0;auto val=[&](const S&c,int b){return far?g[b+6]:phi(c,b);};
 for(int d=0;d<4;d++){S o=hop(s,d);int b=bq(o,true);t+=val(o,b)+RH[b+ad];int hx=D4[d][0],hy=D4[d][1];
  for(int x=-3;x<=3;x++)for(int y=-3;y<=3;y++)for(int q=0;q<2;q++){int a=x+D4[q][0],c=y+D4[q][1];auto in=[&](int X,int Y){return max(abs(X),abs(Y))<=1||max(abs(X-hx),abs(Y-hy))<=1;};if(!in(x,y)&&!in(a,c))continue;if(abs(x)+abs(y)<=1||abs(a)+abs(c)<=1)continue;if(g_(s,x,y)!=g_(s,a,c))continue;
   bool ok=false;for(int v=0;v<2;v++)if((v==0&&k<=2)||(v==1&&k>=2))if(!nonconst(s,x,y,v)&&!nonconst(s,a,c,v))ok=true;if(!ok)continue;S w=s;t_(w,x,y);t_(w,a,c);w=hop(w,d);t+=g1*val(w,bq(w,true));}}
 flips(s,true,F);for(auto&f:F){S o=s;t_(o,f.x1,f.y1);t_(o,f.x2,f.y2);int b=bq(o,true);t+=l2*(val(o,b)+(f.sp?MH:MF)[b+ad]);}return t;}
static double elow(double t,double ph,int b){double q=t/ph;double h=(-J/2)*b;double d=h-J;return -(q+d);} // d >= -(J+J b/2), so the value returned is a lower bound
typedef vector<P> Q;
static Q nrm(const Q&q){int a=99,b=99;for(auto&p:q){a=min(a,p.first);b=min(b,p.second);}Q o;for(auto&p:q)o.push_back({p.first-a,p.second-b});sort(o.begin(),o.end());return o;}
static S toS(const Q&q){S s;for(auto&p:q)t_(s,p.first,p.second);return s;}
static int dist(const Q&a,const Q&b){int m=99;for(auto&p:a)for(auto&q:b)m=min(m,abs(p.first-q.first)+abs(p.second-q.second));return m;}
typedef map<pair<int,bool>,int> Hi;
static Hi hist(const S&s,bool hole){vector<Fl> F;flips(s,hole,F);Hi h;int b=bq(s,hole);for(auto&f:F){S o=s;t_(o,f.x1,f.y1);t_(o,f.x2,f.y2);h[{bq(o,hole)-b,f.sp}]++;}return h;}
int main(int ac,char**av){
 {volatile double one=1,three=3;fesetround(FE_UPWARD);volatile double a=one/three;fesetround(FE_DOWNWARD);volatile double b=one/three;fesetround(FE_TONEAREST);if(!(a>b)){puts("rounding modes do not work");return 1;}}
 FILE*f=fopen(av[1],"r");if(!f)return 1;double n_,wf;if(fscanf(f,"%lf %lf %lf %lf %lf %lf %lf",&n_,&wf,&J,&lam,&ka,&e,&rt)!=7)return 1;if(ac>3)e+=atof(av[3]);
 vector<double> G(BM+1);for(auto&x:G)if(fscanf(f,"%lf",&x)!=1)return 1;{char line[4096];if(!fgets(line,4096,f))return 1;while(fgets(line,4096,f)){char*p=line;double u=strtod(p,&p);S s;while(*p&&*p!='\n'){while(*p==' ')p++;if(*p=='\n'||!*p)break;int x=strtol(p,&p,10);p++;int y=strtol(p,&p,10);t_(s,x,y);}U[s]=u;}}fclose(f);
 fesetround(FE_UPWARD);l2=lam*J/2;kp[0]=kn[0]=1;for(int i=1;i<TOP+60;i++){kp[i]=kp[i-1]*ka;kn[i]=kn[i-1]*(1/ka);}
 // vacuum constants: smallest solution from below, then a verified point just above it
 double cor[5]={0,0,1,2,4},C=0;for(int q=1;q<=4;q++){double a=6-4*q>=0?kp[6-4*q]:kn[4*q-6];C=max(C,2./q*((4-q)/2.*(a+kp[6])+2*cor[q]*kp[6]));}double Cd=(2*kp[2]+14*kp[4]+8*kp[6])/6,eta=0,rho=0;
 auto F1=[&](double et,double r,double&e2,double&r2){double x=.87*lam*r;e2=lam*(Cd*(1+x)+C*r);r2=lam*up_exp(et)*(Cd*(1+x)+C*r);};for(int i=0;i<20000;i++){double a,b;F1(eta,rho,a,b);eta=a;rho=b;if(eta>5){puts("no fixed point");return 1;}}
 eta*=1+1e-9;rho*=1+1e-9;{double a,b;F1(eta,rho,a,b);if(!(a<=eta&&b<=rho)){puts("fixed point not verified");return 1;}}
 g1=lam/6*(1+.87*lam*rho);double Mr=2*lam*kp[6]*rho,er=lam*C*rho;
 for(int b=0;b<=TOP;b++)g[b]=b<=BM?G[b]:g[b-1]*rt;gh=g;
 for(auto&kv:U){const S&s=kv.first;Q q;for(int y=-Z+1;y<Z;y++)for(int x=-Z+1;x<Z;x++)if(g_(s,x,y))q.push_back({x,y});if(q.empty())continue;bool use=q.size()>=4;if(!use){/* connected? */vector<int> c(q.size(),0);c[0]=1;for(size_t r=0;r<q.size();r++)for(size_t i=0;i<q.size();i++)for(size_t j=0;j<q.size();j++)if(c[i]&&abs(q[i].first-q[j].first)+abs(q[i].second-q[j].second)==1)c[j]=1;for(int x:c)if(!x)use=true;bool nh=false;for(auto&p:q)if(abs(p.first)+abs(p.second)==1)nh=true;if(q.size()==2&&!nh)use=true;}if(use){int b=bq(s,true);gh[b]=max(gh[b],kv.second);}}
 for(int b=TOP-1;b>=0;b--)gh[b]=max(gh[b],gh[b+1]);
 // sup over ALL j>=j0 of gh(b+j) kappa^-j; beyond index TOP the ratio rt/kappa<1 makes the terms decrease
 if(!(rt<ka))return 1;auto sup=[&](int b,int j0){double m=0;for(int j=j0;b+j<=TOP;j++)m=max(m,gh[b+j]*kn[j]);if(b+j0>TOP)m=gh[TOP]*kn[j0];return m;};
 // dominoes X that touch a bond / a hop
 int nd[3]={0},n5=0,n6=0;for(int x=-4;x<=5;x++)for(int y=-4;y<=4;y++)for(int q=0;q<2;q++){int a=x+D4[q][0],c=y+D4[q][1];auto on=[&](int X,int Y){return Y==0&&(X==0||X==1);};auto nr=[&](int X,int Y){return X>=-1&&X<=2&&abs(Y)<=1;};if(on(x,y)||on(a,c)||!(nr(x,y)||nr(a,c)))continue;int m=0;for(auto&p:{P(x,y),P(a,c)})for(int s=0;s<2;s++)m+=abs(p.first-s)+abs(p.second)==1;nd[m]++;
   if(abs(x)+abs(y)<=1||abs(a)+abs(c)<=1)continue;bool t1=abs(x-1)+abs(y)==1||abs(a-1)+abs(c)==1;(t1?n5:n6)++;}
 if(nd[0]!=8||nd[1]!=14||nd[2]!=2||n5!=7||n6!=8){printf("counts differ %d %d %d %d %d\n",nd[0],nd[1],nd[2],n5,n6);return 1;}
 double sf=g1*(8*kp[6]+14*kp[4]+2*kp[2])+er,sh=g1*(7*kp[5]+8*kp[6])+3*Mr*kn[3];
 for(int b=0;b<=TOP-45;b++){double fd=g1*(8*gh[b+6]+14*gh[b+4]+2*gh[b+2])+er*sup(b,2);RH[b]=3*Mr*kn[3]*sup(b,5)+sup(b,10)*expm1x(sh);MF[b]=fd+sup(b,4)*expm1x(sf);MH[b]=fd+8*g1*gh[b+6]+3*Mr*kn[3]*sup(b,5)+sup(b,4)*expm1x(sf+sh);}
 for(int b=0;b<=TOP-45;b++){V0[b]=g[b]+MF[b];}for(int b=TOP-45;b>=0;b--)V[b]=b>TOP-50?V0[b]:max(V0[b],2*V[b+2]-V[b+4]);
 // every list element together with the hole is connected by steps of length <= 3 (needed for the rows with a far domino)
 for(auto&kv:U){Q q(1,P(0,0));for(int y=-Z+1;y<Z;y++)for(int x=-Z+1;x<Z;x++)if(g_(kv.first,x,y))q.push_back({x,y});vector<char> c(q.size(),0);c[0]=1;for(size_t r=0;r<q.size();r++)for(size_t i=0;i<q.size();i++)if(c[i])for(size_t j=0;j<q.size();j++)if(abs(q[i].first-q[j].first)+abs(q[i].second-q[j].second)<=3)c[j]=1;for(char x:c)if(!x){puts("list element not linked");return 1;}}
 double w1=1e9,w2=1e9,w2f=1e9,w3=1e9,w3a=1e9;int b3=0,b3a=0;S em;bool pos=true;
 for(auto&kv:U){int b=bq(kv.first,true);pos=pos&&kv.second>0;w1=min(w1,elow(lhs(kv.first,false),kv.second,b));}
 unordered_set<string> seen;auto key=[](const S&s){string k;for(int i=0;i<M;i++)for(uint64_t w=s.r[i];w;w&=w-1){k.push_back((char)i);k.push_back((char)__builtin_ctzll(w));}return k;};long rows=0;auto row2=[&](const S&s){if(U.count(s)||!seen.insert(key(s)).second)return;rows++;int b=bq(s,true);w2=min(w2,elow(lhs(s,false),g[b],b));};
 Hi hd;{S d;t_(d,0,0);t_(d,1,0);hd=hist(d,false);}int nh=0;for(auto&p:hd)nh+=p.second;if(nh!=25||hd[{-6,false}]!=1){puts("domino flips");return 1;}
 for(auto&kv:U){const S&s=kv.first;for(int d=0;d<4;d++)row2(hop(s,d));int x0,x1,y0,y1;bbox(s,x0,x1,y0,y1);for(int x=x0-5;x<=x1+5;x++)for(int y=y0-5;y<=y1+5;y++){int dm=abs(x)+abs(y);for(int a=x-5;a<=x+5;a++)for(int c=y-5;c<=y+5;c++)if(abs(a)<Z-2&&abs(c)<Z-2&&g_(s,a,c))dm=min(dm,abs(a-x)+abs(c-y));if(dm>5)continue;for(auto&d:D4){int a=x+d[0],c=y+d[1];if((!x&&!y)||(!a&&!c)||g_(s,x,y)!=g_(s,a,c))continue;S o=s;t_(o,x,y);t_(o,a,c);row2(o);}}
  int b=bq(s,true);double t=lhs(s,true);for(auto&p:hd){int D=p.first.first;t+=l2*p.second*(D==-6?kv.second+MF[b]:g[b+6+D]+MF[b+6+D]);}w2f=min(w2f,elow(t,g[b+6],b+6));}
 printf("list %zu, T2 rows %ld; e from T1 %.7f, T2 %.7f, list + far domino %.7f; phi>0 %d\n",U.size(),rows,w1,w2,w2f,pos);fflush(stdout);
 // direct rows for random and hard configurations outside the list (kill test of T3)
 double wr=1e9;int br=0;long cr=0;{mt19937 R(5);for(int it=0;it<30000;it++){S s;int kind=R()%5;int m=2+R()%4;if(kind==0){int p=R()%100;for(int x=-m;x<=m;x++)for(int y=-m;y<=m;y++)if((x||y)&&(int)(R()%100)<p)t_(s,x,y);}
   else if(kind==1){int c=1+R()%25,x=(int)(R()%5)-2,y=(int)(R()%5)-2;for(int i=0;i<c;i++){if((x||y)&&!g_(s,x,y))t_(s,x,y);auto&d=D4[R()%4];if(abs(x+d[0])<9&&abs(y+d[1])<9){x+=d[0];y+=d[1];}}}
   else if(kind==2){int c=1+R()%6;for(int i=0;i<c;i++){int x=(int)(R()%11)-5,y=(int)(R()%11)-5;auto&d=D4[R()%4];if((x||y)&&(x+d[0]||y+d[1])&&!g_(s,x,y)&&!g_(s,x+d[0],y+d[1])){t_(s,x,y);t_(s,x+d[0],y+d[1]);}}}
   else if(kind==3){/* spikes: sites with three broken bonds next to the hole region */t_(s,1,0);t_(s,1,1);t_(s,1,-1);t_(s,-1,0);t_(s,-1,1);t_(s,-1,-1);if(R()%2)t_(s,2,0);if(R()%2)t_(s,-2,0);for(int i=0;i<(int)(R()%4);i++){int x=(int)(R()%9)-4,y=(int)(R()%9)-4;if(x||y)t_(s,x,y);}}
   else {int a=1+R()%3;for(int x=-6;x<=6;x++)for(int y=-6;y<=6;y++)if((x||y)&&((x+y*a)%3==0||R()%9==0))t_(s,x,y);}
   if(U.count(s))continue;int b=bq(s,true);if(b<3||b>100)continue;cr++;double x=elow(lhs(s,false),g[b],b);if(x<wr){wr=x;br=b;}}}
 printf("direct rows of %ld random/hard configurations: smallest %.7f (b=%d) %s\n",cr,wr,br,wr>=e-1e-7?"ok":"VIOLATION");
 // T3
 vector<set<Q>> pol(10);pol[1].insert({{0,0}});for(int k=2;k<=9;k++)for(auto&q:pol[k-1])for(auto&p:q)for(auto&d:D4){P z(p.first+d[0],p.second+d[1]);if(find(q.begin(),q.end(),z)!=q.end())continue;Q w=q;w.push_back(z);pol[k].insert(nrm(w));}
 vector<vector<Q>> cl(13);for(int k=1;k<=9;k++)for(auto&q:pol[k]){int p=bq(toS(q),false);if(p<=12)cl[p].push_back(q);}
 auto shf=[&](const Q&q,int x,int y){Q o=q;for(auto&p:o){p.first+=x;p.second+=y;}return o;};
 auto grow=[&](set<Q> lev,int cap,bool hole){set<Q> all=lev;while(!lev.empty()){set<Q> nw;for(auto&A:lev){int b=bq(toS(A),hole);Q B=A;if(hole)B.push_back({0,0});int x0=99,x1=-99,y0=99,y1=-99;for(auto&p:B){x0=min(x0,p.first);x1=max(x1,p.first);y0=min(y0,p.second);y1=max(y1,p.second);}for(int p=4;p+b<=cap;p+=2)for(auto&q:cl[p])for(int x=x0-10;x<=x1+4;x++)for(int y=y0-10;y<=y1+4;y++){Q w=shf(q,x,y);int d=dist(w,B);if(d<2||d>3)continue;Q c=A;c.insert(c.end(),w.begin(),w.end());if(hole)sort(c.begin(),c.end());else c=nrm(c);if(!all.count(c))nw.insert(c);}}all.insert(nw.begin(),nw.end());lev=nw;}return all;};
 set<Q> base;base.insert(Q());for(int k=2;k<=9;k++)for(auto&q:pol[k])for(auto&a:q){Q w;for(auto&p:q)if(p!=a)w.push_back({p.first-a.first,p.second-a.second});sort(w.begin(),w.end());if(bq(toS(w),true)<=10)base.insert(w);}
 set<Q> nearS=grow(base,10,true),farS;{set<Q> s0;for(int p=4;p<=12;p+=2)s0.insert(cl[p].begin(),cl[p].end());farS=grow(s0,12,false);}
 typedef pair<array<int,6>,Hi> TY;set<TY> nt;set<pair<int,Hi>> ft;for(auto&q:nearS){S s=toS(q);int b=bq(s,true);array<int,6> a;a[0]=b;a[1]=U.count(s);for(int d=0;d<4;d++)a[2+d]=bq(hop(s,d),true)-b;sort(a.begin()+2,a.end());nt.insert({a,hist(s,true)});}for(auto&q:farS){Q w=shf(q,-4,-4);S s=toS(w);ft.insert({bq(s,false),hist(s,false)});}
 // hop patterns on the 12 sites at distance 1, 2, with a max-flow bound in the ball of radius RB (environment, default 5; every radius is valid)
 set<array<int,5>> pat;{vector<P> b4,s12;map<P,int> ix;const int RB=getenv("RB")?atoi(getenv("RB")):5;for(int x=-RB;x<=RB;x++)for(int y=-RB;y<=RB;y++)if((x||y)&&abs(x)+abs(y)<=RB){ix[{x,y}]=b4.size();b4.push_back({x,y});if(abs(x)+abs(y)<=2)s12.push_back({x,y});}int n=b4.size();
  for(int m=0;m<4096;m++){S s;for(int i=0;i<12;i++)if(m>>i&1)t_(s,s12[i].first,s12[i].second);vector<vector<int>> cap(n,vector<int>(n,0));for(int i=0;i<n;i++)for(auto&d:D4){auto it=ix.find({b4[i].first+d[0],b4[i].second+d[1]});if(it!=ix.end())cap[i][it->second]=1;}
   int fl=0;while(true){vector<int> par(n,-2),q;for(int i=0;i<12;i++)if(m>>i&1){int k=ix[s12[i]];par[k]=-1;q.push_back(k);}int en=-1;for(size_t h=0;h<q.size()&&en<0;h++)for(int j=0;j<n;j++)if(cap[q[h]][j]>0&&par[j]==-2){par[j]=q[h];q.push_back(j);if(abs(b4[j].first)+abs(b4[j].second)<=2){en=j;break;}}if(en<0)break;fl++;while(par[en]>=0){cap[par[en]][en]--;cap[en][par[en]]++;en=par[en];}}
   int b=bq(s,true);array<int,5> a;a[0]=fl;for(int d=0;d<4;d++)a[1+d]=bq(hop(s,d),true)-b;sort(a.begin()+1,a.end());pat.insert(a);}}
 printf("near sets %zu types %zu, far sets %zu types %zu, hop patterns %zu\n",nearS.size(),nt.size(),farS.size(),ft.size(),pat.size());fflush(stdout);
 // profiles of the flips next to the hole (exhaustive over 2^24 patterns, file written by patterns)
 vector<array<uint8_t,12>> prof;{FILE*h=fopen(av[2],"rb");array<uint8_t,12> a;while(fread(a.data(),1,12,h)==12)prof.push_back(a);fclose(h);}if(prof.empty())return 1;
 auto vv=[&](int b)->double{if(b>=0)return V[b];int p=(-b)&1;return V[p]+(V[p]-V[p+2])*((p-b)/2);};auto v0=[&](int b){return b<0?0.:V0[b];};auto v3=[&](int b){return b<0?0.:g[b]+MH[b];};
 auto hp=[&](int b){b=max(b,0);return g[b]+g1*(7*gh[b+5]+8*gh[b+6])+RH[b];};
 double extmax=0,tail_sl=0,tail_c=0;int B_=110;string note;vector<double> R3(B_+1,0),R3a(B_+1,0);
 for(int b=3;b<=B_;b++){double c0=0;for(int q=1;q<=4;q++)c0=max(c0,2./q*((4-q)/2.*(vv(b+6-4*q)+vv(b+6))+2*cor[q]*vv(b+6)));
  vector<double> s(13,-1),B(b+1,-1);double smax=c0;for(auto&f:ft)if(f.first<=b){double t=0;for(auto&h:f.second)t+=h.second*v0(b+h.first.first);s[f.first]=max(s[f.first],t);smax=max(smax,t/f.first);}
  B[0]=0;for(int j=4;j<=b;j++){double m=j>12?c0*j:-1;for(int i=4;i<=j;i++){double v=i<=12?s[i]:c0*i;if(v>=0&&B[j-i]>=0)m=max(m,v+B[j-i]);}B[j]=m;}
  double w=0,hmax=0;for(auto&t:nt){int j=b-t.first[0];if(j<0||(j==0&&t.first[1])||(j>0&&j<4)||B[j]<0)continue;double x=0;for(int d=0;d<4;d++)x+=hp(b+t.first[2+d]);double h=0;for(auto&q:t.second)h+=q.second*(q.first.second?v3(b+q.first.first):v0(b+q.first.first));w=max(w,x+l2*(h+B[j]));hmax=max(hmax,x+l2*h);}
  double wa=w;if(b>10){double de[4];for(int q=0;q<4;q++)de[q]=max(0.,vv(b+5-4*q)-vv(b+6-4*q));double spc=12*max(0.,MH[b-5]-MF[b-5]+1e-15*MH[b-5]);
   double ea=4*max(1.5*de[0],max(de[1],.5*de[2]))+4*de[2]+2*de[3]+12*vv(b+5)+8*vv(b+6)+spc;
   // exact excess over the share already counted in c0*bn
   double ex=0;for(auto&a:prof){double u=0,l=0;for(int m=0;m<6;m++)u+=a[m]*vv(b+5-2*m);fesetround(FE_DOWNWARD);for(int q=1;q<=3;q++){double sh2=.5*(vv(b+6-4*q)+vv(b+6));l+=a[5+q]*(4-q)*sh2;l+=a[8+q]*sh2;}fesetround(FE_UPWARD);ex=max(ex,u-l);}
   double er_=ex+8*vv(b+6)+spc;extmax=max(extmax,er_/ea);
   double m1=0,m2=0;for(auto&p:pat){if(p[0]>b)continue;double m=-1;for(int bn=max(11,p[0]);bn<=b;bn++)if(B[b-bn]>=0)m=max(m,c0*bn+B[b-bn]);if(m<0)continue;double x=0;for(int d=0;d<4;d++)x+=hp(b+p[1+d]);m1=max(m1,x+l2*(m+er_));m2=max(m2,x+l2*(m+ea));hmax=max(hmax,x+l2*er_);}w=max(w,m1);wa=max(wa,m2);}
  if(w>0){double x=elow(w,g[b],b);if(x<w3){w3=x;b3=b;}double y=elow(wa,g[b],b);if(y<w3a){w3a=y;b3a=b;}}if(b==B_){tail_sl=l2*smax/g[b];tail_c=hmax/g[b];}}
 // b>110: all values are homogeneous (g ratio rt), so row sum/g <= tail_c + tail_sl b
 bool tail=tail_sl<J/2&&tail_c+tail_sl*B_<=J+J/2*B_-e;
 printf("T3 with (5.6): %.7f (b=%d); with the closed formula (5.7): %.7f (b=%d); largest ratio of the two extra terms %.4f; b>110: %.4f + %.4f b, J/2=%.4f %s\n",w3,b3,w3a,b3a,extmax,tail_c,tail_sl,J/2,tail?"ok":"FAILS");
 double low=min(min(w1,w2),min(w2f,w3));bool ok=low>=e-1e-6&&tail&&pos&&wr>=e-1e-6&&extmax<=1;fesetround(FE_DOWNWARD);
 printf("RESULT %s J %g lam0 %g checked: e >= %.7f, epsilon = e+J >= %.7f; claimed e %.7f %s\n",strrchr(av[1],'/')?strrchr(av[1],'/')+1:av[1],J,lam,low,low+J,e,ok?"OK":"FAIL");return ok?0:2;
}
