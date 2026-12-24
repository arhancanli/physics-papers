// Chain 2, upper bound for two holes (Section 6): own list, own trial states, exact 128-bit sums, final formula in double precision.
// The bound is evaluated at lam=0 and lam=lam0; by Lemma 15 its largest value over 0 <= lam <= lam0 is at one of the two ends.
// usage: pair n lam0 kappa kind(p|d) J1 J2     state optimised at J1, evaluated at J1 and J2
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <cstdint>
#include <cstring>
#include <algorithm>
#include <unordered_map>
#include <random>
#include <set>
#include <sys/resource.h>
using namespace std;const int W=29,H=14,NW=14;typedef __int128 LL;
struct C{uint64_t w[NW];int q;bool operator==(const C&o)const{return q==o.q&&!memcmp(w,o.w,sizeof w);}};
struct HH{size_t operator()(const C&c)const{uint64_t h=c.q*0x9E3779B97F4A7C15ull;for(int i=0;i<NW;i++){h^=c.w[i];h*=0xff51afd7ed558ccdull;h^=h>>32;}return h;}};
inline int id(int x,int y){return (y+H)*W+x+H;}inline int X_(int i){return i%W-H;}inline int Y_(int i){return i/W-H;}const int O=H*W+H;
inline bool get(const C&c,int i){return c.w[i>>6]>>(i&63)&1;}inline void tog(C&c,int i){c.w[i>>6]^=1ull<<(i&63);}
const int st[4]={1,W,-1,-W};void die(const char*s){puts(s);exit(1);}
vector<int> sites(const C&c){vector<int> r;for(int k=0;k<NW;k++){uint64_t m=c.w[k];while(m){int i=k*64+__builtin_ctzll(m);if(max(abs(X_(i)),abs(Y_(i)))>H-3)die("window");r.push_back(i);m&=m-1;}}return r;}
C norm_(const C&c,int a,int b,int&rx,int&ry,int&sg){// holes a,b
 int qx=X_(b)-X_(a),qy=Y_(b)-Y_(a);sg=1;if(qx<0||(qx==0&&qy<0)){swap(a,b);sg=-1;qx=-qx;qy=-qy;}C r;memset(&r,0,sizeof r);r.q=id(qx,qy);rx=X_(a);ry=Y_(a);for(int i:sites(c)){int x=X_(i)-rx,y=Y_(i)-ry;if(max(abs(x),abs(y))>H-3)die("window shift");tog(r,id(x,y));}return r;}
bool hop(const C&c,int k,int d,C&o,int&rx,int&ry,int&sg){int h=k?c.q:O,e=h+st[d];if(e==O||e==c.q)return false;C z=c;if(get(z,e))tog(z,e);else tog(z,h);o=k?norm_(z,O,e,rx,ry,sg):norm_(z,e,c.q,rx,ry,sg);return true;}
bool nn2(const C&c,int i){for(int d=0;d<4;d++)if(i+st[d]==O||i+st[d]==c.q)return true;return false;}
// split into the part attached to the holes and the rest
void split(const C&c,C&a,vector<int>&t){vector<int> s=sites(c),q;a=c;memset(a.w,0,sizeof a.w);for(int i:s)if(nn2(c,i)){tog(a,i);q.push_back(i);}while(!q.empty()){int i=q.back();q.pop_back();for(int d=0;d<4;d++){int j=i+st[d];if(j!=O&&j!=c.q&&get(c,j)&&!get(a,j)){tog(a,j);q.push_back(j);}}}t.clear();for(int i:s)if(!get(a,i))t.push_back(i);}
set<int> region(const C&c){set<int> R;auto ad=[&](int i){R.insert(i);for(int d=0;d<4;d++)R.insert(i+st[d]);};ad(O);ad(c.q);for(int i:sites(c))ad(i);return R;}
struct E{int j;int8_t t,s,rho2;int8_t nw;};// t 0 hop 1 flip; s sign; nw |R_j \ R_i|
int main(int ac,char**av){int n=atoi(av[1]);double lam=atof(av[2]),ka=atof(av[3]);char kind=av[4][0];double J1=atof(av[5]),J2=atof(av[6]);int ell=ac>7?atoi(av[7]):100;
 vector<vector<C>> lev(n+1);C z;memset(&z,0,sizeof z);z.q=id(1,0);lev[0].push_back(z);z.q=id(0,1);lev[0].push_back(z);unordered_map<C,int,HH> mp;vector<C> S;vector<int> cost;
 for(int l=0;l<=n;l++){for(size_t a=0;a<lev[l].size();a++){C c=lev[l][a];if(mp.count(c))continue;C at;vector<int> t;split(c,at,t);if(!t.empty()){continue;}mp[c]=S.size();S.push_back(c);cost.push_back(l);if(l<n)for(int k=0;k<2;k++)for(int d=0;d<4;d++){C o;int rx,ry,sg;if(hop(c,k,d,o,rx,ry,sg)&&!mp.count(o))lev[l+1].push_back(o);}}lev[l].clear();lev[l].shrink_to_fit();}
 int N=S.size();vector<uint32_t> ptr(1,0);vector<E> ed;vector<int16_t> b(N),a2(N),nt(N),nR(N);struct T3{int i,j;int8_t t;bool dom;};vector<T3> det;
 for(int i=0;i<N;i++){C c=S[i];vector<int> s=sites(c);set<int> R=region(c);nR[i]=R.size();int in=0;for(int x:R)for(int d=0;d<2;d++)if(R.count(x+st[d]))in++;nt[i]=4*R.size()-in;int bb=0;for(int x:s)for(int d=0;d<4;d++){int y=x+st[d];if(y!=O&&y!=c.q&&!get(c,y))bb++;}b[i]=bb;a2[i]=(abs(X_(c.q))+abs(Y_(c.q))==1);
  auto handle=[&](const C&o,int t,int sg,int rx,int ry){C at;vector<int> r;split(o,at,r);auto it=mp.find(at);if(it==mp.end())return;if(!r.empty()){int p=0;for(int x:r)p+=((X_(x)+Y_(x))&1)?1:-1;if(p)return;bool dom=r.size()==2&&(r[1]-r[0]==1||r[1]-r[0]==W);det.push_back({i,it->second,(int8_t)t,dom});return;}
    set<int> Rj=region(at);int nw=0;for(int x:Rj)if(!R.count(id(X_(x)+rx,Y_(x)+ry)))nw++;int chi=kind=='d'&&((rx+ry)&1)?-1:1;ed.push_back({it->second,(int8_t)t,(int8_t)(sg*chi),(int8_t)((abs(rx)+abs(ry))*(abs(rx)+abs(ry))),(int8_t)nw});};
  for(int k=0;k<2;k++)for(int d=0;d<4;d++){C o;int rx,ry,sg;if(hop(c,k,d,o,rx,ry,sg))handle(o,0,sg,rx,ry);}
  if(lam>0)for(int y:R)for(int d=0;d<4;d++){int w=y+st[d];if(y==O||y==c.q||w==O||w==c.q||get(c,y)!=get(c,w)||(R.count(w)&&w<y))continue;C o=c;tog(o,y);tog(o,w);handle(o,1,1,0,0);}
  ptr.push_back(ed.size());}
 rusage ru;getrusage(RUSAGE_SELF,&ru);printf("two n=%d kind %c S %d edges %zu detached %zu rss %.0f MB\n",n,kind,N,ed.size(),det.size(),ru.ru_maxrss/1e6);
 // vacuum constants
 auto con=[&](double k,double&Ck,double&eta,double&rr){double k6=pow(k,6),cor[5]={0,0,1,2,4};Ck=0;for(int q=1;q<=4;q++)Ck=max(Ck,2./q*((4-q)/2.*(pow(k,6-4*q)+k6)+2*cor[q]*k6));double Cd=(2*k*k+14*pow(k,4)+8*k6)/6;eta=rr=0;for(int i=0;i<5000;i++){double x=.87*lam*rr,den=1-lam*Ck*exp(eta);if(den<=0)die("no vacuum expansion");rr=lam*exp(eta)*Cd*(1+x)/den;eta=lam*(Cd*(1+x)+Ck*rr);}};
 double Ck,eta,rr,Ck2,eta2,rr2;con(ka,Ck,eta,rr);con(.78,Ck2,eta2,rr2);double gd=lam/6*(1+.87*lam*rr),etar=lam*Ck*rr,Ud=gd,A=0;
 for(int it=0;it<100;it++){A=0;double g=1-lam*Ck*exp(eta);// n(->domino) <= 4 (b=8), 3 (b=10), 2 (b=12, two dominoes)
  A=max({lam*4*Ud*exp(eta)/(8*pow(ka,8)*g),lam*3*Ud*exp(eta)/(10*pow(ka,10)*g),lam*2*Ud*exp(eta)/(12*pow(ka,12)*g)});Ud=lam/6*(1+A*exp(eta)*(2*pow(ka,8)+14*pow(ka,10)+8*pow(ka,12)));}
 double qh=gd+exp(eta)*etar*(Ud+A*pow(ka,6)),ph=4*gd*Ud+.89*A*2*lam*pow(.78,6)*rr2;printf("q %.5f p %.6f A %.4f U_d %.5f\n",qh,ph,A,Ud);
 auto diag=[&](int i,double J){return J/2*(8-a2[i])+J/2*b[i];};// g=1
 vector<double> x(N);{vector<double> v(N),w(N),p(N,0),D(N);for(int i=0;i<N;i++)D[i]=diag(i,J1)+nt[i]*lam*J1/2*qh;mt19937_64 g(7);normal_distribution<double> nd;auto lz=[&](int steps,vector<double>*ev,vector<double>*out)->double{fill(p.begin(),p.end(),0);g.seed(7);double nn=0;for(int i=0;i<N;i++){v[i]=exp(-.8*cost[i])*(1+.3*nd(g));}
   nn=0;for(double y:v)nn+=y*y;nn=sqrt(nn);for(auto&y:v)y/=nn;vector<double> al,be;double bb=0;if(out)out->assign(N,0);for(int it=0;it<steps;it++){if(out)for(int i=0;i<N;i++)(*out)[i]+=(*ev)[it]*v[i];double a=0;for(int i=0;i<N;i++){double s=D[i]*v[i];for(uint32_t e=ptr[i];e<ptr[i+1];e++)s+=(ed[e].t?lam*J1/2:-1.)*ed[e].s*v[ed[e].j];w[i]=s;a+=s*v[i];}al.push_back(a);double r=0;for(int i=0;i<N;i++){w[i]-=a*v[i]+bb*p[i];r+=w[i]*w[i];}r=sqrt(r);be.push_back(r);bb=r;for(int i=0;i<N;i++){p[i]=v[i];v[i]=w[i]/r;}}
   if(out)return 0;double lo=-100,hi=al[0];for(int q=0;q<200;q++){double m=(lo+hi)/2;int c=0;double d=1;for(size_t i=0;i<al.size();i++){d=al[i]-m-(i?be[i-1]*be[i-1]/d:0);if(d==0)d=1e-300;if(d<0)c++;}if(c)hi=m;else lo=m;}
   // eigenvector of the tridiagonal matrix by inverse iteration, shift just below the eigenvalue
   int m=al.size();ev->assign(m,1.);double sh=lo-1e-9;for(int rep=0;rep<4;rep++){vector<double> d(m),y=*ev;d[0]=al[0]-sh;for(int i=1;i<m;i++){double f=be[i-1]/d[i-1];d[i]=al[i]-sh-f*be[i-1];y[i]-=f*y[i-1];}y[m-1]/=d[m-1];for(int i=m-2;i>=0;i--)y[i]=(y[i]-be[i]*y[i+1])/d[i];double q=0;for(double t:y)q+=t*t;q=sqrt(q);for(auto&t:y)t/=q;*ev=y;}return hi;};
  vector<double> ev;double e=lz(90,&ev,0);lz(90,&ev,&x);printf("optimised value %.6f\n",e);}
 double mx=0;for(double y:x)mx=max(mx,fabs(y));vector<int64_t> Z(N);for(int i=0;i<N;i++)Z[i]=llround(x[i]/mx*1073741824.);
 LL sN=0,sA=0,sB=0,sT=0,sV=0,sNT=0,sR=0,P1=0,P2=0,K=0,d1=0,o1=0,d2=0,o2=0;auto ab=[](LL v){return v<0?-v:v;};
 for(int i=0;i<N;i++){LL q=(LL)Z[i]*Z[i];sN+=q;sA+=q*a2[i];sB+=q*b[i];sNT+=q*nt[i];sR=max(sR,(LL)nR[i]);for(uint32_t e=ptr[i];e<ptr[i+1];e++){LL y=(LL)Z[i]*Z[ed[e].j];(ed[e].t?sV:sT)+=y*ed[e].s;(ed[e].t?P2:P1)+=ab(y)*ed[e].nw;K+=ab(y)*ed[e].rho2;}}
 for(auto&t:det){LL y=ab((LL)Z[t.i]*Z[t.j]);(t.t?(t.dom?d2:o2):(t.dom?d1:o1))+=y;}
 double nn=(double)sN;auto fr=[&](LL v){return (double)v/nn;};printf("sums/N: A %.6f B %.6f T %.6f V %.6f ntouch %.4f maxR %d P1 %.4f P2 %.4f K %.4f det %.2e %.2e %.2e %.2e\n",fr(sA),fr(sB),fr(sT),fr(sV),fr(sNT),(int)sR,fr(P1),fr(P2),fr(K),fr(d1),fr(o1),fr(d2),fr(o2)*sqrt(ph));
 double env=pow(M_PI/(ell+1),2);
 double ub[2];int ju=0;for(double J:{J1,J2}){double res[2],val[2];for(int l=0;l<2;l++){double la=l?lam:0;double ES=-fr(sT)+J/2*(8-fr(sA))+J/2*fr(sB)+la*J/2*fr(sV);double r=0;for(int i=0;i<N;i++){double s=(diag(i,J)-ES)*Z[i];for(uint32_t e=ptr[i];e<ptr[i+1];e++)s+=(ed[e].t?la*J/2:-1.)*ed[e].s*Z[ed[e].j];r+=nR[i]*fabs(s*Z[i]);}res[l]=r/nn;val[l]=ES;}
  double err=fr(sNT)*lam*J/2*qh+ph*(res[0]+res[1])+ph*(fr(P1)+lam*J/2*fr(P2))+2*(fr(d1)*qh+fr(o1)*sqrt(ph))+lam*J*(fr(d2)*qh+fr(o2)*sqrt(ph))+.5*env*fr(K);double th=(double)sR*ph;double De=err/(1-th);ub[ju++]=max(val[0]+.5*env*fr(K),val[1]+De)+1e-6;
  printf("RESULT kind %c n %d J %g lam0 %g: lam=0 %.6f lam=lam0 %.6f = %.6f + %.6f (missing flips %.4f, residual %.4f, regions %.4f, detached %.5f, box %.5f)\n",kind,n,J,lam,val[0]+.5*env*fr(K),val[1]+De,val[1],De,fr(sNT)*lam*J/2*qh,ph*(res[0]+res[1]),ph*(fr(P1)+lam*J/2*fr(P2)),2*(fr(d1)*qh+fr(o1)*sqrt(ph))+lam*J*(fr(d2)*qh+fr(o2)*sqrt(ph)),.5*env*fr(K));}
 printf("PAIR lam0 %g J %g %g kind %c upper %.7f %.7f\n",lam,J1,J2,kind,ub[0],ub[1]);printf("REST lam0 %g two holes at rest, upper/J %.7f\n",lam,3.5+23*lam/2*qh/(1-8*ph)+1e-6);}
