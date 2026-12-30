// Program B for the band and the second level (written separately: own label minima by exact elimination, monotone iteration instead of linear programs).
// usage: band_b DIR corner c1 c2 ...   E2(K0+k) >= e(c) for all k with |cos(kx/2)cos(ky/2)| <= c
// (1) T(X) = exact minimum over ALL labels near a cluster X (joined at l1 distance <= 3) of J/2(4n-a+b) - cost of the hops of length one: elimination of the outer sites, no cut-off.
// (2) feas(): smallest positive solution of the inequalities for phi(r) by a monotone iteration.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
#include <sys/resource.h>
using namespace std; typedef pair<int,int> P; typedef vector<P> VP;
static double J,V,t,tp,ut,us,es; static int8_t g[64][64]; static inline int8_t& G(P p){return g[p.first+32][p.second+32];}
static const P E[4]={{1,0},{0,1},{-1,0},{0,-1}}; static inline P op(P a,P b){return P(a.first+b.first,a.second+b.second);}
static double d2(P a,P b){double x=a.first-b.first,y=a.second-b.second;return x*x+y*y;} static int l1(P a,P b){return abs(a.first-b.first)+abs(a.second-b.second);}
static double sr(double r2){double v=1/sqrt(r2)-1/sqrt(5.);return v>1e-12?v:0;}
static int nh(P s){int m=0;for(P e:E)m+=G(op(s,e))==2;return m;}
static int star(P s){int l=G(s);P h[4];int m=0;for(P e:E){P q=op(s,e);if(G(q)==2)h[m++]=q;else if(G(q)==l)return 0;} // 1 straight, 2 turn
  if(m!=2)return 0;for(int k=0;k<2;k++)for(P e:E){P q=op(h[k],e);if(q==s)continue;if(G(q)==2||G(q)==l)return 0;}
  if(d2(h[0],h[1])>3.9)return 1;P w(h[0].first+h[1].first-s.first,h[0].second+h[1].second-s.second);return G(w)==2?0:2;}
static double Mval(P s){int l=G(s),m=nh(s);if(m==1)return 1.03;if(m!=2)return m;bool both=true,same=false;for(P e:E){P q=op(s,e);if(G(q)==2){for(P f:E){P z=op(q,f);if(z!=s&&G(z)==l)same=true;}}else if(G(q)==l)both=false;}return both&&same?2.5:2;}
static double hopcost(P y,P x,const VP&X){int l=G(y);int by=0,bx=0;for(P e:E){P q=op(y,e);if(G(q)!=2&&G(q)!=l)by++;q=op(x,e);if(q!=y&&G(q)!=2&&G(q)==l)bx++;}
  int my=nh(y),mx=nh(x);int q=bx-by-(my-1)+mx;double dv=0;for(P h:X)if(h!=x)dv+=sr(d2(h,y))-sr(d2(h,x));if(fabs(dv)<1e-12)dv=0;
  int s0=star(y);double M0=Mval(y);G(x)=1-l;G(y)=2;int s1=star(x);double M1=Mval(x);G(x)=2;G(y)=l;
  if(s0&&s1){puts("STAR CONFLICT");exit(1);} if(s0)return (s0==1?us:ut)/2; if(s1==1)return 0; if(s1==2)return 2*t*t/ut;
  int up=q?(q>0?1:-1):(dv>0?1:dv<0?-1:0);double De=J/2*q+V*dv,M=up>0?M1:M0,s=up?De/(2*M):0;return sqrt(t*t+s*s)-s;}
static VP canon(const VP&h){VP b;for(int s=0;s<8;s++){VP q;for(P p:h){int x=p.first,y=p.second;for(int r=0;r<(s&3);r++){int z=x;x=-y;y=z;}if(s&4)x=-x;q.push_back({x,y});}sort(q.begin(),q.end());P o=q[0];for(P&p:q)p=P(p.first-o.first,p.second-o.second);if(b.empty()||q<b)b=q;}return b;}
static set<VP> shapes(int n,int r){set<VP> S={{{0,0}}};for(int k=1;k<n;k++){set<VP> T;for(auto&h:S)for(P p:h)for(int x=-r;x<=r;x++)for(int y=-r+abs(x);y<=r-abs(x);y++){P q(p.first+x,p.second+y);if(count(h.begin(),h.end(),q))continue;auto c=h;c.push_back(q);T.insert(canon(c));}S.swap(T);}return S;}
static int lab=0; // 1: labels near X that are not all equal; 2: all equal
static double Tmin(const VP&X){int n=X.size();for(auto&r:g)for(auto&v:r)v=0;for(P h:X)G(h)=2;map<P,int> ix;VP Y,Z;
  for(P h:X)for(P e:E){P y=op(h,e);if(G(y)!=2&&!ix.count(y)){ix[y]=Y.size();Y.push_back(y);}}int ny=Y.size();
  for(int i=0;i<ny;i++)for(P e:E){P z=op(Y[i],e);if(G(z)!=2&&!ix.count(z)){ix[z]=ny+Z.size();Z.push_back(z);}}int nz=Z.size();auto site=[&](int j){return j<ny?Y[j]:Z[j-ny];};
  vector<P> yy;set<P> zz;for(int i=0;i<ny;i++)for(int e=0;e<2;e++){P q=op(Y[i],E[e]);if(G(q)==2||!ix.count(q)||ix[q]>=ny)continue;yy.push_back({i,ix[q]});for(int s=-1;s<=1;s+=2){P o=e==0?P(0,s):P(s,0);P u=op(Y[i],o),v=op(q,o);if(ix.count(u)&&ix.count(v)&&ix[u]>=ny&&ix[v]>=ny)zz.insert({min(ix[u],ix[v])-ny,max(ix[u],ix[v])-ny});}}
  struct El{vector<int> R,zs;int nyb;vector<double> c;};vector<El> L(ny);
  for(int i=0;i<ny;i++){El&q=L[i];set<int> r;vector<int> z,hx;auto ad=[&](P s){for(P e:E){P w=op(s,e);if(G(w)!=2&&ix[w]!=i){if(ix[w]>=ny){if(!count(z.begin(),z.end(),ix[w]))z.push_back(ix[w]);}else r.insert(ix[w]);}}};
   ad(Y[i]);size_t nz0=z.size();for(P e:E){P x=op(Y[i],e);if(G(x)!=2)continue;ad(x);for(int h=0;h<n;h++)if(X[h]==x)hx.push_back(h);for(P f:E){P h=op(x,f);if(G(h)==2)ad(h);}}if(z.size()!=nz0){puts("Z DEPENDENCE");exit(1);}
   q.R.push_back(i);for(int j:r)q.R.push_back(j);q.nyb=q.R.size();for(int j:z){q.R.push_back(j);q.zs.push_back(j-ny);}int m=q.R.size();q.c.assign((size_t)1<<m,0);
   for(int b=0;b<1<<m;b++){for(int j=0;j<m;j++)G(site(q.R[j]))=b>>j&1;for(int h:hx)q.c[b]+=hopcost(Y[i],X[h],X);}}
  vector<vector<int>> sc;for(auto&q:L)sc.push_back(q.zs);vector<P> zl(zz.begin(),zz.end());for(P q:zl)sc.push_back({q.first,q.second});
  struct St{int out,k;vector<int> in;vector<vector<int>> idx;};vector<St> plan;vector<bool> used(sc.size(),false);set<int> left;for(int j=0;j<nz;j++)left.insert(j);
  while(!left.empty()){int bv=-1;set<int> bs;for(int v:left){set<int> u;for(size_t f=0;f<sc.size();f++)if(!used[f]&&count(sc[f].begin(),sc[f].end(),v))u.insert(sc[f].begin(),sc[f].end());u.erase(v);if(bv<0||u.size()<bs.size()){bv=v;bs=u;}}
   St s;vector<int> o(bs.begin(),bs.end());s.k=o.size();for(size_t f=0;f<sc.size();f++)if(!used[f]&&count(sc[f].begin(),sc[f].end(),bv)){used[f]=true;s.in.push_back(f);vector<int> id(2<<s.k);for(int b=0;b<2<<s.k;b++){int r=0;for(size_t j=0;j<sc[f].size();j++){int w=sc[f][j];int bit=w==bv?b>>s.k&1:b>>(find(o.begin(),o.end(),w)-o.begin())&1;r|=bit<<j;}id[b]=r;}s.idx.push_back(id);}
   s.out=sc.size();sc.push_back(o);used.push_back(false);plan.push_back(s);left.erase(bv);}
  vector<vector<double>> F(sc.size());for(size_t f=0;f<sc.size();f++)F[f].assign((size_t)1<<sc[f].size(),0);for(size_t e=0;e<zl.size();e++)for(int b=0;b<4;b++)F[ny+e][b]=(b==1||b==2)?J/4:0;
  int adj=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)adj+=d2(X[i],X[j])<1.5;double best=1e18;
  for(long d=0;d<1L<<(ny-1);d++){int b0=0;for(P q:yy)b0+=(d>>q.first^d>>q.second)&1;
   for(int i=0;i<ny;i++){El&q=L[i];int b=0;for(int j=0;j<q.nyb;j++)b|=(int)(d>>q.R[j]&1)<<j;int l=d>>i&1;for(int z=0;z<1<<q.zs.size();z++){int br=0;for(size_t j=0;j<q.zs.size();j++)br+=(z>>j&1)!=l;F[i][z]=J/2*br-q.c[(size_t)(b|z<<q.nyb)];}}
   if(lab==2){double v=J/2*(4*n-adj);for(int i=0;i<ny;i++)v+=F[i][0];return v;}
   for(int fz=(lab==1&&d==0)?0:-1;fz<((lab==1&&d==0)?nz:0);fz++){vector<double> keep;int fi=-1;if(fz>=0)for(int i=0;i<ny&&fi<0;i++)for(size_t j=0;j<L[i].zs.size();j++)if(L[i].zs[j]==fz&&fi<0){fi=i;keep=F[i];for(int z=0;z<1<<L[i].zs.size();z++)if(!(z>>j&1))F[i][z]+=1e9;}
   for(auto&s:plan)for(int o=0;o<1<<s.k;o++){double v[2]={0,0};for(int c=0;c<2;c++)for(size_t f=0;f<s.in.size();f++)v[c]+=F[s.in[f]][s.idx[f][o|c<<s.k]];F[s.out][o]=min(v[0],v[1]);}
   double v=J/2*(4*n-adj+b0);for(size_t f=0;f<sc.size();f++)if(sc[f].empty())v+=F[f][0];best=min(best,v);if(fi>=0)F[fi]=keep;}}
  return best;}
static map<VP,double> T[5],F[5];static double f2[12][12];
static vector<VP> comps(const VP&c,int r){int n=c.size();vector<int> id(n);for(int i=0;i<n;i++)id[i]=i;for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(l1(c[i],c[j])<=r){int m=min(id[i],id[j]);id[i]=id[j]=m;}map<int,VP> q;for(int i=0;i<n;i++)q[id[i]].push_back(c[i]);vector<VP> o;for(auto&x:q)o.push_back(x.second);return o;}
static double Phi(const VP&c){double s=1;for(auto&q:comps(c,7)){if(q.size()==1)continue;if(q.size()==2){int x=abs(q[0].first-q[1].first),y=abs(q[0].second-q[1].second);if(x+y<=5)s*=f2[x][y];continue;}auto it=F[q.size()].find(canon(q));if(it==F[q.size()].end()){puts("NO PHI");exit(1);}s*=it->second;}return s;}
static long alt=0; static double Bval(const VP&c){int n=c.size();double s=-n*es/2;for(auto&q:comps(c,3))s+=T[q.size()].at(canon(q));for(int i=0;i<n;i++)for(int j=0;j<i;j++)s+=V/sqrt(d2(c[i],c[j]));double p0=Phi(c),k=0;
  for(int i=0;i<n;i++)for(int a=-1;a<2;a+=2)for(int b=-1;b<2;b+=2){VP d=c;d[i]=op(c[i],P(a,b));if(count(c.begin(),c.end(),d[i]))continue;k+=Phi(d);}s-=tp*k/p0;
  // straight stars (centre c[i], partner w, opposite end o) whose four states do not have equal Phi for sure: pay 2t^2/us here (T does not contain it)
  for(int i=0;i<n;i++)for(int w=0;w<n;w++)if(w!=i&&l1(c[i],c[w])==1){P o(2*c[i].first-c[w].first,2*c[i].second-c[w].second);bool st=true,far=true;if(count(c.begin(),c.end(),o))st=false;for(int j=0;j<n;j++)if(j!=i&&j!=w){if(l1(c[j],c[i])==1||l1(c[j],c[w])==1||l1(c[j],o)==1)st=false;if(l1(c[j],c[i])<=8)far=false;}if(st&&!far){s-=2*t*t/us;alt++;}}
  return s;}
typedef map<P,double> MP;static P cls(P c){int x=abs(c.first),y=abs(c.second);return P(max(x,y),min(x,y));}
struct Tab{double T1,L1;MP R,L;};
static double CC=0;static Tab tab(){Tab q;VP o={{0,0}};lab=0;q.T1=Tmin(o);lab=1;q.L1=Tmin(o);for(int x=0;x<=9;x++)for(int y=0;y<=x;y++)if(x+y>0&&x+y<=9){P c(x,y);double v=V/hypot(x,y);if(x+y<=3){VP X={{0,0},c};lab=2;double r=Tmin(X);lab=1;double l=Tmin(X);q.R[c]=r+v;q.L[c]=min(l,r+2*J)+v;}else{q.R[c]=2*q.T1+v;q.L[c]=min(q.T1+q.L1,2*q.T1+2*J)+v;}}lab=0;return q;}
static bool feas(const Tab&q,double e,double sig,double se,bool cut,MP&phi){phi.clear();for(auto&z:q.R)phi[z.first]=z.first.first+z.first.second>5?1:1e-9;
  auto need=[&](P c){double m=0;for(int right=0;right<2;right++){double d=(right?q.R.at(c)-e-((c.first+c.second)%2==0?se:0)-(cut&&c==P(1,0)?4*t*t/us+4*(tp-t*t/us)*CC:0):q.L.at(c)-e-sig),s=0;if(d<=0)return 1e30;for(int a=-1;a<2;a+=2)for(int b=-1;b<2;b+=2){P z(c.first+a,c.second+b);if(z==P(0,0))continue;if(cut&&right&&c==P(1,0)&&abs(z.first)+abs(z.second)==1)continue;auto it=phi.find(cls(z));s+=it==phi.end()?1:it->second;}m=max(m,2*tp*s/d);}return m;};
  for(int it=0;it<20000;it++){double ch=0;for(auto&z:phi)if(z.first.first+z.first.second<=5){double v=need(z.first);if(v>1e6)return false;ch=max(ch,fabs(v-z.second)/v);z.second=v;}if(ch<1e-13)break;}
  for(auto&z:phi)if(z.first.first+z.first.second>5&&z.first.first+z.first.second<=7&&need(z.first)>1)return false;return true;}
int main(int ac,char**av){string s=string(av[1])+"/"+av[2];FILE*f=fopen((s+".par").c_str(),"r");double ut0;if(!f||fscanf(f,"%lf%lf%lf%lf%lf%lf%lf",&J,&V,&t,&tp,&ut0,&us,&es)!=7)return 1;fclose(f);double u=J/9;vector<double> C,best;for(int i=3;i<ac;i++)C.push_back(atof(av[i])),best.push_back(-1e9);
 for(double r=1.;r<1.56;r+=.05){ut=r*J;Tab q=tab();for(size_t i=0;i<C.size();i++){CC=C[i];double lo=2*J,hi=4*J+V;MP phi;if(!feas(q,lo,0,0,true,phi))continue;for(int k=0;k<45;k++){double m=(lo+hi)/2;(feas(q,m,0,0,true,phi)?lo:hi)=m;}
   double e=min(lo,2*q.T1-8*tp)-1e-4*u;if(feas(q,e,0,0,true,phi))best[i]=max(best[i],e);}}
 printf("%s (units J/9) e(c)-e*:",av[2]);for(size_t i=0;i<C.size();i++)printf(" c=%.2f %.4f",C[i],(best[i]-es)/u);printf("\n");}
