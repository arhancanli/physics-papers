// Program C: exact minimum of B_cl over ALL labels of the Y and Z sites, by variable elimination over the Z labels
// (no hull, no cut-off, no branch and bound). Written from the text of Section 3 of the paper, without the other two programs. usage: minima_c n part parts < points
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <vector>
#include <string>
#include <sys/resource.h>
using namespace std; typedef pair<int,int> P;
struct Pt{double J,V,lam,us,ut;bool slope;}; static vector<Pt> pt; static int np;
static int8_t g[48][48]; static inline int8_t& G(P p){return g[p.first+24][p.second+24];}
static const P E[4]={{1,0},{0,1},{-1,0},{0,-1}}; static inline P op(P a,P b){return P(a.first+b.first,a.second+b.second);}
static double d2(P a,P b){double x=a.first-b.first,y=a.second-b.second;return x*x+y*y;}
static double sr(double r2){double v=1/sqrt(r2)-1/sqrt(5.);return v>1e-12?v:0;}
static int nh(P s){int m=0;for(P e:E)m+=G(op(s,e))==2;return m;}
// electron at s with label l in the present grid: is it the middle of a star? 0,1 (opposite),2 (perpendicular)
static int star(P s){int l=G(s);P h[4];int m=0;for(P e:E){P q=op(s,e);if(G(q)==2)h[m++]=q;else if(G(q)==l)return 0;}
  if(m!=2)return 0;for(int k=0;k<2;k++)for(P e:E){P q=op(h[k],e);if(q==s)continue;if(G(q)==2||G(q)==l)return 0;}
  if(d2(h[0],h[1])>3.9)return 1;P w(h[0].first+h[1].first-s.first,h[0].second+h[1].second-s.second);return G(w)==2?0:2;}
static double Mval(P s){int l=G(s),m=nh(s);if(m==1)return 1.03;if(m!=2)return m;bool both=true,same=false;for(P e:E){P q=op(s,e);if(G(q)==2){for(P f:E){P z=op(q,f);if(z!=s&&G(z)==l)same=true;}}else if(G(q)==l)both=false;}return both&&same?2.5:2;}
// cost at the present state c of the hop y -> x. returns flag 1 if it is a star hop with c as lower state
static bool hopcost(P y,P x,const vector<P>&X,double*out){int l=G(y);int by=0,bx=0;for(P e:E){P q=op(y,e);if(G(q)!=2&&G(q)!=l)by++;q=op(x,e);if(q!=y&&G(q)!=2&&G(q)==l)bx++;}
  int my=nh(y),mx=nh(x);int q=bx-by-(my-1)+mx;double dv=0;for(P h:X)if(h!=x)dv+=sr(d2(h,y))-sr(d2(h,x));if(fabs(dv)<1e-12)dv=0;
  int s0=star(y);double M0=Mval(y);G(x)=1-l;G(y)=2;int s1=star(x);double M1=Mval(x);G(x)=2;G(y)=l;
  if(s0&&s1){puts("STAR CONFLICT");exit(1);}
  if(s0){for(int k=0;k<np;k++)out[k]+=(s0==1?pt[k].us:pt[k].ut)/2;return false;} if(s1)return true;
  int up=q?(q>0?1:-1):(dv>0?1:dv<0?-1:0);double M=up>0?M1:M0;
  for(int k=0;k<np;k++){double De=pt[k].J/2*q+pt[k].V*dv;if(up==0){out[k]+=pt[k].slope?0:1;continue;}
    if(pt[k].slope)out[k]+=De<0?-De/M:0;else{double s=De/(2*M);out[k]+=sqrt(1+s*s)-s;}}return false;}
int main(int c,char**a){int n=atoi(a[1]),part=atoi(a[2]),parts=atoi(a[3]);{double p[5];while(scanf("%lf%lf%lf%lf%lf",p,p+1,p+2,p+3,p+4)==5)pt.push_back({p[0]<0?1.:p[0],p[1],p[2],p[3],p[4],p[0]<0});}np=pt.size();
 auto canon=[](vector<P> h){vector<P> b;for(int s=0;s<8;s++){vector<P> t;for(P p:h){int x=p.first,y=p.second;for(int r=0;r<(s&3);r++){int z=x;x=-y;y=z;}if(s&4)x=-x;t.push_back({x,y});}sort(t.begin(),t.end());P o=t[0];for(P&p:t)p=P(p.first-o.first,p.second-o.second);if(b.empty()||t<b)b=t;}return b;};
 set<vector<P>> S={{{0,0}}};for(int k=1;k<n;k++){set<vector<P>> T;for(auto&h:S)for(P p:h)for(int x=-3;x<=3;x++)for(int y=-3;y<=3;y++)if(abs(x)+abs(y)<=3){P q(p.first+x,p.second+y);if(count(h.begin(),h.end(),q))continue;auto t=h;t.push_back(q);T.insert(canon(t));}S=T;}
 vector<double> best(np,1e9);vector<string> arg(np);long pats=0,runs=0;int id=0,mw=0;
 for(auto&X:S){if(id++%parts!=part)continue;for(auto&r:g)for(auto&v:r)v=0;for(P h:X)G(h)=2;map<P,int> ix;vector<P> Y,Z;
  for(P h:X)for(P e:E){P y=op(h,e);if(G(y)!=2&&!ix.count(y)){ix[y]=Y.size();Y.push_back(y);}}int ny=Y.size();
  for(int i=0;i<ny;i++)for(P e:E){P z=op(Y[i],e);if(G(z)!=2&&!ix.count(z)){ix[z]=ny+Z.size();Z.push_back(z);}}int nz=Z.size();
  auto site=[&](int j){return j<ny?Y[j]:Z[j-ny];};
  vector<P> yy;set<P> zz;for(int i=0;i<ny;i++)for(int e=0;e<2;e++){P q=op(Y[i],E[e]);if(G(q)==2)continue;int j=ix.count(q)?ix[q]:-1;if(j<0||j>=ny)continue;yy.push_back({i,j});for(int s=-1;s<=1;s+=2){P o=e==0?P(0,s):P(s,0);P u=op(Y[i],o),v=op(q,o);if(ix.count(u)&&ix.count(v)&&ix[u]>=ny&&ix[v]>=ny)zz.insert({min(ix[u],ix[v])-ny,max(ix[u],ix[v])-ny});}}
  // tables per electron
  struct El{vector<int> R,zs;int nyb;vector<double> t;vector<uint8_t> f;vector<int> hx;};vector<El> L(ny);
  for(int i=0;i<ny;i++){El&q=L[i];set<int> r;vector<int> z;auto ad=[&](P s){for(P e:E){P w=op(s,e);if(G(w)!=2&&ix[w]!=i){if(ix[w]>=ny){if(!count(z.begin(),z.end(),ix[w]))z.push_back(ix[w]);}else r.insert(ix[w]);}}};
   ad(Y[i]);size_t nz0=z.size();for(P e:E){P x=op(Y[i],e);if(G(x)!=2)continue;ad(x);for(int h=0;h<n;h++)if(X[h]==x)q.hx.push_back(h);for(P f:E){P h=op(x,f);if(G(h)==2)ad(h);}}
   if(z.size()!=nz0){puts("Z DEPENDENCE");return 1;}q.R.push_back(i);for(int j:r)q.R.push_back(j);q.nyb=q.R.size();for(int j:z){q.R.push_back(j);q.zs.push_back(j-ny);}
   int m=q.R.size();q.t.assign((size_t)np<<m,0);q.f.assign((size_t)1<<m,0);
   for(int b=0;b<1<<m;b++){for(int j=0;j<m;j++)G(site(q.R[j]))=b>>j&1;for(int h:q.hx)if(hopcost(Y[i],X[h],X,&q.t[(size_t)b*np]))q.f[b]|=1<<h;}}
  // elimination plan
  vector<vector<int>> sc;for(auto&q:L)sc.push_back(q.zs);vector<P> zl(zz.begin(),zz.end());for(P q:zl)sc.push_back({q.first,q.second});
  struct St{int out,k;vector<int> in;vector<vector<int>> idx;};vector<St> plan;vector<bool> used(sc.size(),false);set<int> left;for(int j=0;j<nz;j++)left.insert(j);
  while(!left.empty()){int bv=-1;set<int> bs;for(int v:left){set<int> u;for(size_t f=0;f<sc.size();f++)if(!used[f]&&count(sc[f].begin(),sc[f].end(),v))u.insert(sc[f].begin(),sc[f].end());u.erase(v);if(bv<0||u.size()<bs.size()){bv=v;bs=u;}}
   St s;vector<int> o(bs.begin(),bs.end());s.k=o.size();mw=max(mw,s.k);for(size_t f=0;f<sc.size();f++)if(!used[f]&&count(sc[f].begin(),sc[f].end(),bv)){used[f]=true;s.in.push_back(f);vector<int> id2(2<<s.k);for(int b=0;b<2<<s.k;b++){int r=0;for(size_t j=0;j<sc[f].size();j++){int w=sc[f][j];int bit=w==bv?b>>s.k&1:b>>(find(o.begin(),o.end(),w)-o.begin())&1;r|=bit<<j;}id2[b]=r;}s.idx.push_back(id2);}
   s.out=sc.size();sc.push_back(o);used.push_back(false);plan.push_back(s);left.erase(bv);}
  vector<vector<double>> F(sc.size());for(size_t f=0;f<sc.size();f++)F[f].assign((size_t)np<<sc[f].size(),0);
  for(size_t e=0;e<zl.size();e++)for(int b=0;b<4;b++)for(int k=0;k<np;k++)F[ny+e][b*np+k]=(b==1||b==2)?pt[k].J/4:0;
  int adj=0;double co=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++){double r=d2(X[i],X[j]);adj+=r<1.5;co+=1/sqrt(r);}
  for(long d=0;d<1L<<(ny-1);d++){pats++;int b0=0;for(P q:yy)b0+=(d>>q.first^d>>q.second)&1;vector<int> hb[4];vector<int> yb(ny);
   for(int i=0;i<ny;i++){El&q=L[i];int b=0;for(int j=0;j<q.nyb;j++)b|=(int)(d>>q.R[j]&1)<<j;yb[i]=b;int l=d>>i&1;unsigned fl=0;for(int z=0;z<1<<q.zs.size();z++){int w=b|z<<q.nyb;fl|=q.f[w];int br=0;for(size_t j=0;j<q.zs.size();j++)br+=(z>>j&1)!=l;for(int k=0;k<np;k++)F[i][z*np+k]=pt[k].J/2*br-q.t[(size_t)w*np+k];}for(int h=0;h<n;h++)if(fl>>h&1)hb[h].push_back(i);}
   int tot=1;for(int h=0;h<n;h++)if(hb[h].size())tot*=hb[h].size();
   for(int ch=0;ch<tot;ch++){runs++;int r=ch;vector<pair<int,int>> mod;for(int h=0;h<n;h++)if(hb[h].size()){mod.push_back({hb[h][r%hb[h].size()],h});r/=hb[h].size();}
    for(int sg=0;sg<2;sg++){ if(sg==1)break; for(auto&m:mod){El&q=L[m.first];for(int z=0;z<1<<q.zs.size();z++)if(q.f[yb[m.first]|z<<q.nyb]>>m.second&1)for(int k=0;k<np;k++)F[m.first][z*np+k]-=pt[k].lam;}}
    for(auto&s:plan){vector<double>&O=F[s.out];double t[2][32];for(int o=0;o<1<<s.k;o++){for(int v=0;v<2;v++){for(int k=0;k<np;k++)t[v][k]=0;for(size_t f=0;f<s.in.size();f++){const double*x=&F[s.in[f]][(size_t)s.idx[f][o|v<<s.k]*np];for(int k=0;k<np;k++)t[v][k]+=x[k];}}for(int k=0;k<np;k++)O[(size_t)o*np+k]=min(t[0][k],t[1][k]);}}
    for(int k=0;k<np;k++){double v=pt[k].J/2*(4*n-adj+b0)+pt[k].V*co-n*(1.75*pt[k].J+pt[k].V/2-pt[k].lam);for(size_t f=0;f<sc.size();f++)if(sc[f].empty())v+=F[f][k];if(v<best[k]-1e-11){best[k]=v;arg[k]="";for(P p:X)arg[k]+="("+to_string(p.first)+","+to_string(p.second)+")";arg[k]+=" |";for(int i=0;i<ny;i++)if(d>>i&1)arg[k]+="("+to_string(Y[i].first)+","+to_string(Y[i].second)+")";}}
    for(auto&m:mod){El&q=L[m.first];for(int z=0;z<1<<q.zs.size();z++)if(q.f[yb[m.first]|z<<q.nyb]>>m.second&1)for(int k=0;k<np;k++)F[m.first][z*np+k]+=pt[k].lam;}
   }}
  for(P y:Y)G(y)=0;
 }
 rusage u;getrusage(RUSAGE_SELF,&u);printf("RESULT n=%d classes=%zu part %d/%d Y patterns=%ld eliminations=%ld width=%d rss=%ldMB\n",n,S.size(),part,parts,pats,runs,mw,u.ru_maxrss>>20);
 for(int k=0;k<np;k++)printf("%s J=%g V=%g min B = %.6f  at %s\n",pt[k].slope?"SLOPE":"",pt[k].J,pt[k].V,best[k],arg[k].c_str());}
