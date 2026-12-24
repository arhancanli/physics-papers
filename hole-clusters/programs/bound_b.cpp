// PROGRAM B: E_L(3) - E_L(0) >= eta in the t-J_z model, t = 1, every even L >= 64, all spin states. No code in common with program A.
// phi = u on a finite table T (up to translations and the 8 symmetries), g[a][min(b,60)] outside. Needed: sum over hops phi(c') <= w phi(c), w = J b/2 + K(12-a)/4 - eta.
// Differences to program A: joint patterns for ALL 32 linked shapes (sites seen by two holes are fixed before, then the private sites of each hole are free);
// near sets = unions of connected clusters that touch the holes; the changes of b are found by counting bonds before and after the hop.
// usage: bound_b B mix  J*1000:g:eta*10000 ...      exit status 0: all proved, 2: not all.   Memory below 100 MB.
// With OUTDIR set, every proved function is written to OUTDIR/phi_J_g.txt (integers) for program C.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <array>
#include <map>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <string>
#include <algorithm>
#include <functional>
#include <bitset>
#include <cstring>
#include <sys/resource.h>
using namespace std;
typedef pair<int,int> P; typedef __int128 LL; typedef vector<P> VP; const int BM=60;
static P operator+(P a,P b){return P(a.first+b.first,a.second+b.second);} static int l1(P a,P b){return abs(a.first-b.first)+abs(a.second-b.second);}
static const P ST[4]={P(1,0),P(0,1),P(-1,0),P(0,-1)};
static double MB(){rusage r;getrusage(RUSAGE_SELF,&r);double m=r.ru_maxrss/
#ifdef __APPLE__
1048576.0
#else
1024.0
#endif
;if(m>98){printf("memory limit\n");exit(3);}return m;}
static P sym(int s,P p){int x=p.first,y=p.second;if(s&1)x=-x;if(s&2)y=-y;if(s&4)swap(x,y);return P(x,y);}
static int adjPairs(const VP&h){int a=0;for(size_t i=0;i<h.size();i++)for(size_t j=0;j<i;j++)a+=l1(h[i],h[j])==1;return a;}
// ---------- patterns
struct Sig{unsigned char v[16];bool operator==(const Sig&o)const{return !memcmp(v,o.v,16);}bool operator<(const Sig&o)const{return memcmp(v,o.v,16)<0;}}; // v[k]=D_k+4 (sorted inside equal da), v[15]=number of broken bonds next to the holes
struct HS{size_t operator()(const Sig&s)const{unsigned long long a,b;memcpy(&a,s.v,8);memcpy(&b,s.v+8,8);a^=b*0x9E3779B97F4A7C15ULL;a^=a>>29;a*=0xBF58476D1CE4E5B9ULL;return a^(a>>32);}};
static bool leq(const Sig&a,const Sig&b){unsigned char x=0;for(int i=0;i<16;i++)x|=(unsigned char)(a.v[i]>b.v[i]);return !x;}
static vector<Sig> prune(vector<Sig> v){auto key=[](const Sig&s){int t=0;for(int i=0;i<16;i++)t+=s.v[i];return t;};sort(v.begin(),v.end(),[&](const Sig&a,const Sig&b){return key(a)<key(b);});vector<Sig> o;for(auto&s:v){bool d=false;for(auto&r:o)if(leq(r,s)){d=true;break;}if(!d)o.push_back(s);}return o;}
struct Group{vector<int> da;vector<Sig> s;}; // da[k] = change of a in hop k (nondecreasing)
static bool isin(const VP&h,P p){return find(h.begin(),h.end(),p)!=h.end();}
static Group patternsOf(const VP&hs,double*full=0){int m=hs.size();vector<VP> ball(m);map<P,int> mult;for(int i=0;i<m;i++)for(int x=-2;x<=2;x++)for(int y=-2;y<=2;y++)if(abs(x)+abs(y)<=2){P p=hs[i]+P(x,y);if(!isin(hs,p)){ball[i].push_back(p);mult[p]++;}}
  VP sh;for(auto&z:mult)if(z.second>1)sh.push_back(z.first);auto si=[&](P p){return (int)(lower_bound(sh.begin(),sh.end(),p)-sh.begin());};auto shared=[&](P p){return mult.at(p)>1;};auto near=[&](P p,int i){return l1(p,hs[i])==1;};
  vector<vector<vector<pair<int,array<int,8>>>>> tab(m);vector<vector<int>> cls(m);vector<vector<int>> dah(m);vector<vector<int>> shIdx(m);vector<map<vector<vector<int>>,int>> dum(m);
  struct H1{vector<vector<pair<int,vector<int>>>> lists;vector<int> id;};vector<H1> hh(m);
  for(int i=0;i<m;i++){VP S,Q;for(P p:ball[i])(shared(p)?S:Q).push_back(p);for(P p:S)shIdx[i].push_back(si(p));for(P d:ST){P y=hs[i]+d;if(isin(hs,y))continue;int da=0;for(int j=0;j<m;j++)if(j!=i)da+=(l1(y,hs[j])==1)-(l1(hs[i],hs[j])==1);dah[i].push_back(da);}
    map<vector<pair<int,vector<int>>>,int> intern;hh[i].id.resize(1<<S.size());map<P,int> v;
    vector<pair<P,P>> bo;for(P p:Q)for(P d:ST){P q=p+d;if(isin(hs,q)||!isin(ball[i],q))continue;if(!near(p,i)&&!near(q,i))continue;bool qp=!shared(q);if(qp&&q<p)continue;bo.push_back({p,q});}
    for(int s=0;s<(1<<S.size());s++){for(size_t k=0;k<S.size();k++)v[S[k]]=s>>k&1;set<pair<int,vector<int>>> out;for(int q=0;q<(1<<Q.size());q++){for(size_t k=0;k<Q.size();k++)v[Q[k]]=q>>k&1;int bl=0;for(auto&e:bo)bl+=v[e.first]!=v[e.second];vector<int> D;
        for(P d:ST){P x=hs[i],y=x+d;if(isin(hs,y))continue;int bef=0,aft=0,nd=1-v[y];for(P e:ST){P z=y+e;if(!isin(hs,z))bef+=v.at(z)!=v[y];z=x+e;if(z!=y&&!isin(hs,z))aft+=v.at(z)!=nd;}D.push_back(aft-bef);}out.insert({bl,D});}
      // remove dominated outcomes (hop by hop)
      vector<pair<int,vector<int>>> L(out.begin(),out.end()),K;for(size_t a=0;a<L.size();a++){bool dom=false;for(size_t b=0;b<L.size()&&!dom;b++)if(a!=b&&L[b].first<=L[a].first){bool ok=true;for(size_t k=0;k<L[a].second.size();k++)ok&=L[b].second[k]<=L[a].second[k];dom=ok;}if(!dom)K.push_back(L[a]);}
      auto it=intern.insert({K,(int)intern.size()});if(it.second)hh[i].lists.push_back(K);hh[i].id[s]=it.first->second;}}
  vector<pair<int,int>> sb;for(size_t a=0;a<sh.size();a++)for(P d:{P(1,0),P(0,1)}){P q=sh[a]+d;if(isin(hs,q)||!mult.count(q)||!shared(q))continue;bool n=false;for(int j=0;j<m;j++)n|=near(sh[a],j)||near(q,j);if(n)sb.push_back({(int)a,si(q)});}
  Group G;vector<pair<int,int>> ord;{int c=0;for(int i=0;i<m;i++)for(int da:dah[i])ord.push_back({da,c++});}sort(ord.begin(),ord.end());for(auto&o:ord)G.da.push_back(o.first);
  unordered_set<unsigned long long> tup;int ns=sh.size();if(m>1&&!ns){printf("no shared sites\n");exit(1);}for(unsigned q=0;q<(1u<<max(0,ns-1));q++){int bl=0;for(auto&e:sb)bl+=((q>>e.first)^(q>>e.second))&1;unsigned long long t=bl;for(int i=0;i<m;i++){int s=0;for(size_t k=0;k<shIdx[i].size();k++)s|=(q>>shIdx[i][k]&1)<<k;t=t<<14|hh[i].id[s];}tup.insert(t);}
  if(m==1){tup.clear();tup.insert(hh[0].id[0]);}
  unordered_set<Sig,HS> A;vector<Sig> acc;double cnt=0;auto flush=[&](){acc.insert(acc.end(),A.begin(),A.end());A.clear();acc=prune(acc);};
  for(unsigned long long t:tup){vector<const vector<pair<int,vector<int>>>*> l(m);unsigned long long z=t;for(int i=m-1;i>=0;i--){l[i]=&hh[i].lists[z&16383];z>>=14;}int bl=(int)z;
    vector<size_t> ix(m,0);for(;;){int b=bl;int all[12],n=0;for(int i=0;i<m;i++){auto&o=(*l[i])[ix[i]];b+=o.first;for(int D:o.second)all[n++]=D;}Sig s;memset(s.v,0,16);for(int k=0;k<n;k++)s.v[k]=all[ord[k].second]+4;for(int k=0;k<n;){int e=k;while(e<n&&G.da[e]==G.da[k])e++;sort(s.v+k,s.v+e);k=e;}s.v[15]=b;A.insert(s);cnt++;int i=0;while(i<m&&++ix[i]==l[i]->size())ix[i++]=0;if(i==m)break;}
    if(A.size()>150000)flush();}
  flush();if(full)*full=cnt;G.s=acc;return G;}
// ---------- near sets: clusters
const int W=32;typedef bitset<W*W> BS;static int cell(P p){return (p.first+16)*W+p.second+16;}
struct Clu{VP s;int b;BS in,halo;};
struct Near{VP F;int b;};
static vector<Near> nearSets(const VP&hs,int B,size_t*ncl){VP ball;for(auto&h:hs)for(int x=-2;x<=2;x++)for(int y=-2;y<=2;y++)if(abs(x)+abs(y)<=2){P p=h+P(x,y);if(!isin(hs,p)&&!isin(ball,p))ball.push_back(p);}sort(ball.begin(),ball.end());
  vector<Clu> cl;BS hole;for(P h:hs)hole[cell(h)]=1;VP hb;for(P h:hs)for(P d:ST)if(!isin(hs,h+d))hb.push_back(h+d); // one entry per bond hole-site
  for(size_t r=0;r<ball.size();r++){BS in,out;for(size_t k=0;k<r;k++)out[cell(ball[k])]=1;VP C;
    function<void(VP,int)> rec=[&](VP todo,int b){if(b>B)return;if(!C.empty()){set<int> X,Y;for(P p:C)X.insert(p.first),Y.insert(p.second);int c=0;for(P p:hb)c+=!out[cell(p)];if(2*(int)(X.size()+Y.size())-c>B)return;}
      if(todo.empty()){Clu k;k.s=C;sort(k.s.begin(),k.s.end());k.in=in;for(P p:C)for(P d:ST)k.halo[cell(p+d)]=1;int bb=0;for(P p:C)for(P d:ST)bb+=!in[cell(p+d)]&&!hole[cell(p+d)];if(bb!=b){printf("count bug %d %d\n",bb,b);exit(1);}k.b=b;cl.push_back(k);return;}
      P p=todo.back();todo.pop_back();int e0=0,e1=0;for(P d:ST){int c=cell(p+d);e0+=in[c];e1+=out[c];}
      if(!C.empty()||true){if(!(p==ball[r]&&C.empty())){out[cell(p)]=1;rec(todo,b+e0);out[cell(p)]=0;}}
      in[cell(p)]=1;C.push_back(p);VP t2=todo;for(P d:ST){P q=p+d;int c=cell(q);if(!in[c]&&!out[c]&&!hole[c]&&!isin(t2,q))t2.push_back(q);}rec(t2,b+e1);C.pop_back();in[cell(p)]=0;};
    rec(VP{ball[r]},0);}
  // the decided-out sites that were excluded as earlier roots are counted by e1 when a neighbour is added; checked by 'count bug'
  *ncl+=cl.size();vector<Near> res;VP F;BS occ,ha;function<void(size_t,int)> un=[&](size_t from,int b){Near n;n.F=F;sort(n.F.begin(),n.F.end());n.b=b;res.push_back(n);for(size_t k=from;k<cl.size();k++)if(b+cl[k].b<=B&&(cl[k].in&occ).none()&&(cl[k].in&ha).none()){size_t o=F.size();BS o1=occ,h1=ha;F.insert(F.end(),cl[k].s.begin(),cl[k].s.end());occ|=cl[k].in;ha|=cl[k].halo;un(k+1,b+cl[k].b);F.resize(o);occ=o1;ha=h1;}};un(0,0);return res;}
// ---------- finite configurations
struct Co{VP h,f;};static string canon(const Co&c){string best;for(int s=0;s<8;s++){VP h,f;for(P p:c.h)h.push_back(sym(s,p));sort(h.begin(),h.end());P o=h[0];string k;for(P p:h){k+=(char)(p.first-o.first+64);k+=(char)(p.second-o.second+64);}for(P p:c.f){P q=sym(s,p);f.push_back(P(q.first-o.first,q.second-o.second));}sort(f.begin(),f.end());for(P p:f){k+=(char)(p.first+64);k+=(char)(p.second+64);}if(!s||k<best)best=k;}return best;}
static Co parse(const string&k){Co c;for(size_t i=0;i<k.size();i+=2)(i<6?c.h:c.f).push_back(P(k[i]-64,k[i+1]-64));return c;}
static int broken(const Co&c){int b=0;for(P p:c.f)for(P d:ST)b+=!isin(c.h,p+d)&&!isin(c.f,p+d);return b;}
static vector<Co> hop(const Co&c){vector<Co> r;for(int i=0;i<3;i++)for(P d:ST){P x=c.h[i],y=x+d;if(isin(c.h,y))continue;Co e=c;e.h[i]=y;auto it=find(e.f.begin(),e.f.end(),y);if(it!=e.f.end())e.f.erase(it);else e.f.push_back(x);r.push_back(e);}return r;}
typedef array<array<double,BM+1>,3> GT;
struct Rows{map<pair<int,vector<int>>,vector<Sig>> link,pr;vector<Sig> one;map<array<int,2>,set<pair<vector<int>,Sig>>> far;};
int main(int ac,char**av){setvbuf(stdout,0,_IOLBF,0);int B=atoi(av[1]);double mix=atof(av[2]);Rows R;set<VP> shapes;for(int x=-3;x<=3;x++)for(int y=-3;y<=3;y++)for(int u=-3;u<=3;u++)for(int v=-3;v<=3;v++){P p(x,y),q(u,v),o(0,0);if(p==q||p==o||q==o||l1(p,o)>3||l1(q,o)>3)continue;VP best;for(int s=0;s<8;s++){VP h{sym(s,o),sym(s,p),sym(s,q)};sort(h.begin(),h.end());P z=h[0];for(P&a:h)a=P(a.first-z.first,a.second-z.second);if(!s||h<best)best=h;}shapes.insert(best);}
  double tot=0;for(auto&h:shapes){double c;Group G=patternsOf(h,&c);tot+=c;auto&L=R.link[{adjPairs(h),G.da}];L.insert(L.end(),G.s.begin(),G.s.end());}size_t nl=0;for(auto&z:R.link){z.second=prune(z.second);nl+=z.second.size();}
  size_t np=0;for(P q:{P(1,0),P(1,1),P(2,0),P(2,1),P(3,0)}){VP h{P(0,0),q};Group G=patternsOf(h);auto&L=R.pr[{adjPairs(h),G.da}];L.insert(L.end(),G.s.begin(),G.s.end());}for(auto&z:R.pr){z.second=prune(z.second);np+=z.second.size();}R.one=patternsOf(VP{P(0,0)}).s;
  printf("linked shapes %zu (all with joint patterns, %.3g combinations), signatures: linked %zu, pair %zu, single %zu   %.0f MB\n",shapes.size(),tot,nl,np,R.one.size(),MB());
  struct NR{VP h;VP F;};size_t ncl=0,nn=0;vector<pair<VP,vector<Near>>> NS;for(auto&h:shapes){NS.push_back({h,nearSets(h,B,&ncl)});nn+=NS.back().second.size();}printf("clusters %zu, near sets with b<=%d: %zu   %.0f MB\n",ncl,B,nn,MB());
  auto chg=[&](const VP&h,const VP&F,vector<P>&o){Co c{h,F};int a=adjPairs(h),b=broken(c);o.clear();for(auto&e:hop(c))o.push_back(P(adjPairs(e.h)-a,broken(e)-b));};
  // rows with a far closed line (e>=4) use g only
  {vector<P> o;for(auto&z:NS)for(auto&n:z.second)if(n.b+4<=B){chg(z.first,n.F,o);sort(o.begin(),o.end());vector<int> da;Sig s;memset(s.v,0,16);for(size_t k=0;k<o.size();k++){da.push_back(o[k].first);s.v[k]=o[k].second+4;}for(int e=4;n.b+e<=B;e++){R.far[{adjPairs(z.first),n.b+e}].insert({da,s});}}}
  auto rowmax=[&](auto get,auto zero,auto&X){typedef decltype(zero) V;for(int a=0;a<3;a++)for(int b=0;b<=BM;b++)X[a][b]=0;auto sum=[&](const vector<int>&da,const Sig&s,int a,int b){V t=0;for(size_t k=0;k<da.size();k++)t+=get(a+da[k],b+s.v[k]-4);return t;};
    for(auto&z:R.link)for(int b=B+1;b<=BM;b++){V m=0;int a=z.first.first;for(auto&s:z.second)if(s.v[15]<=b)m=max(m,sum(z.first.second,s,a,b));X[a][b]=max(X[a][b],m);}
    for(auto&z:R.far)for(auto&s:z.second){int a=z.first[0],b=z.first[1];X[a][b]=max(X[a][b],sum(s.first,s.second,a,b));}
    vector<int> d0(4,0);for(int b=0;b<=BM;b++)for(int a=0;a<2;a++){auto pre=[&](const vector<int>&da,const vector<Sig>&L){vector<V> m(b+1,(V)-1);for(auto&s:L)if(s.v[15]<=b)m[s.v[15]]=max(m[s.v[15]],sum(da,s,a,b));for(int i=1;i<=b;i++)m[i]=max(m[i],m[i-1]);return m;};auto o=pre(d0,R.one);if(!a)for(int i=0;i<=b;i++)for(int j=0;i+j<=b;j++)X[0][b]=max(X[0][b],o[i]+o[j]+o[b-i-j]);for(auto&z:R.pr)if(z.first.first==a){auto m=pre(z.first.second,z.second);for(int i=0;i<=b;i++)if(m[i]>=0)X[a][b]=max(X[a][b],m[i]+o[b-i]);}}};
  bool all=true;for(int q=3;q<ac;q++){long jj,gg,cl;if(sscanf(av[q],"%ld:%ld:%ld",&jj,&gg,&cl)!=3)return 1;double J=jj/1e3,K=J*(1+gg);auto W_=[&](int a,int b,double e){return J*b/2+K*(12-a)/4-e;};double eta=cl/1e4;
    // g: nonlinear power iteration at level e; success when row <= w g everywhere
    auto solve=[&](double e,GT&F,int it)->bool{for(int a=0;a<3;a++)for(int b=0;b<=BM;b++)F[a][b]=max(pow(0.7,b),1e-11);static double X[3][BM+1];for(int t=0;t<it;t++){rowmax([&](int a,int b){return F[a][min(b,BM)];},0.0,X);GT Y;double r=0,mx=0;for(int a=0;a<3;a++)for(int b=0;b<=BM;b++){double w=W_(a,b,e);if(w<=0)return false;Y[a][b]=X[a][b]/w;}for(int a=0;a<3;a++)for(int b=BM-1;b>=0;b--)Y[a][b]=max(Y[a][b],Y[a][b+1]);for(int a=0;a<3;a++)for(int b=0;b<=BM;b++)r=max(r,Y[a][b]/F[a][b]);if(r<=1)return true;for(int a=0;a<3;a++)for(int b=0;b<=BM;b++){F[a][b]=sqrt(F[a][b]*max(Y[a][b],1e-300));mx=max(mx,F[a][b]);}for(auto&z:F)for(double&x:z)x=max(x/mx,1e-11);}return false;};
    GT G;double lo=eta,hi=eta+6;if(!solve(eta,G,300)){printf("claim J %ld/1000 g %ld: %.4f NOT PROVED (no g)\n",jj,gg,eta);all=false;continue;}for(int t=0;t<9;t++){double e=(lo+hi)/2;GT F;if(solve(e,F,120)){lo=e;G=F;}else hi=e;}{GT F;if(solve(eta+mix*(lo-eta),F,400))G=F;}
    auto g=[&](int a,int b){return G[a][min(b,BM)];};unordered_map<string,int> id;vector<string> T;auto add=[&](const string&k){if(id.insert({k,(int)T.size()}).second){T.push_back(k);return true;}return false;};vector<P> o;
    for(auto&z:NS)for(auto&n:z.second){chg(z.first,n.F,o);int a=adjPairs(z.first);double s=0;for(P&c:o)s+=g(a+c.first,n.b+c.second);if(s>(W_(a,n.b,eta)-1e-3)*g(a,n.b))add(canon(Co{z.first,n.F}));}size_t T0=T.size();
    vector<double> u;bool ok=true;for(int round=0;round<40&&ok;round++){size_t n=T.size();vector<vector<int>> nb(n);vector<double> bg(n,0),w(n);for(size_t i=0;i<n;i++){Co c=parse(T[i]);w[i]=W_(adjPairs(c.h),broken(c),eta)-3e-5;for(auto&e:hop(c)){auto it=id.find(canon(e));if(it!=id.end())nb[i].push_back(it->second);else bg[i]+=g(adjPairs(e.h),broken(e));}}u.resize(n,0);
        int it=0;for(double ch=1;it<20000&&ch>1e-12;it++){ch=0;for(size_t i=0;i<n;i++){double s=bg[i];for(int j:nb[i])s+=u[j];s/=w[i];if(s>1e9){ok=false;break;}ch=max(ch,fabs(s-u[i])/s);u[i]=s;}if(!ok)break;}if(!ok||it>=20000){ok=false;printf("  table equation has no positive solution, T %zu\n",n);break;}
        size_t ad=0;set<string> out;for(size_t i=0;i<n;i++)for(auto&e:hop(parse(T[i]))){string k=canon(e);if(!id.count(k))out.insert(k);}for(auto&k:out){Co c=parse(k);double s=0;for(auto&e:hop(c)){auto it=id.find(canon(e));s+=it!=id.end()?u[it->second]:g(adjPairs(e.h),broken(e));}int a=adjPairs(c.h),b=broken(c);if(s>(W_(a,b,eta)-2e-5)*g(a,b)){add(k);ad++;}}if(!ad)break;}
    if(!ok){all=false;printf("claim J %ld/1000 g %ld: %.4f NOT PROVED\n",jj,gg,eta);continue;}
    // exact decision in integers: everything times 40000
    auto w=[&](long a,long b)->LL{return (LL)20*jj*b+(LL)10*jj*(1+gg)*(12-a)-4*cl;};const LL c0=40000;double um=1;for(double x:u)um=max(um,x);double sc=(double)(1LL<<55)/um;static long long gi[3][BM+1];vector<long long> ui;for(double x:u)ui.push_back(llround(x*sc));long f[7]={0};for(int a=0;a<3;a++)for(int b=0;b<=BM;b++){gi[a][b]=llround(G[a][b]*sc);f[0]+=gi[a][b]<=0||(b&&gi[a][b]>gi[a][b-1]);}for(auto x:ui)f[0]+=x<=0;
    auto gv=[&](int a,int b)->LL{if(a<0||a>2||b<0){f[0]++;return (LL)1<<100;}return gi[a][min(b,BM)];};auto ph=[&](const Co&c)->LL{auto it=id.find(canon(c));return it!=id.end()?(LL)ui[it->second]:gv(adjPairs(c.h),broken(c));};set<string> out;int fmax=0;
    for(size_t i=0;i<T.size();i++){Co c=parse(T[i]);fmax=max(fmax,(int)c.f.size());LL s=0;for(auto&e:hop(c)){s+=ph(e);string k=canon(e);if(!id.count(k))out.insert(k);}f[1]+=c0*s>w(adjPairs(c.h),broken(c))*ui[i];}
    for(auto&k:out){Co c=parse(k);LL s=0;for(auto&e:hop(c))s+=ph(e);int a=adjPairs(c.h),b=broken(c);f[2]+=c0*s>w(a,b)*gv(a,b);}
    long inT=0;for(auto&z:NS)for(auto&n:z.second){chg(z.first,n.F,o);int a=adjPairs(z.first);LL s=0;for(P&c:o)s+=gv(a+c.first,n.b+c.second);if(c0*s>w(a,n.b)*gv(a,n.b)){if(id.count(canon(Co{z.first,n.F})))inT++;else f[3]++;}}
    static LL X[3][BM+1];rowmax([&](int a,int b)->LL{return b<0?((LL)1<<100):(LL)gi[a][min(b,BM)];},(LL)0,X);for(int a=0;a<3;a++)for(int b=0;b<=BM;b++)f[4]+=c0*X[a][b]>w(a,b)*gi[a][b];for(int a=0;a<3;a++)for(int a1=0;a1<3;a1++)f[5]+=c0*12*gi[a1][BM-2]>w(a,BM+1)*gi[a][BM];
    bool good=true;for(long x:f)good&=!x;all&=good;printf("claim J %ld/1000 g %ld: E3-E0 >= %.4f  threshold outside %.4f  T %zu (first %zu, flipped <= %d), next to T %zu, near sets violating the g row and in T %ld; failed: form %ld table %ld next %ld near %ld patterns %ld high %ld  %s  %.0f MB\n",jj,gg,eta,lo,T.size(),T0,fmax,out.size(),inT,f[0],f[1],f[2],f[3],f[4],f[5],good?"PROVED":"NOT PROVED",MB());
    if(const char*od=getenv("OUTDIR"))if(good){char fn[500];snprintf(fn,sizeof fn,"%s/phi_%ld_%ld.txt",od,jj,gg);FILE*fo=fopen(fn,"w");if(!fo){printf("cannot write %s\n",fn);return 1;}fprintf(fo,"J1000 %ld g %ld claim10000 %ld Be %d\n",jj,gg,cl,B);for(int a=0;a<3;a++){fprintf(fo,"g %d",a);for(int b=0;b<=BM;b++)fprintf(fo," %lld",gi[a][b]);fprintf(fo,"\n");}
      for(size_t i=0;i<T.size();i++){Co c=parse(T[i]);fprintf(fo,"%lld",ui[i]);for(P p:c.h)fprintf(fo," %d,%d",p.first,p.second);fprintf(fo," ;");for(P p:c.f)fprintf(fo," %d,%d",p.first,p.second);fprintf(fo,"\n");}fclose(fo);}
  }
  printf("RESULT %s\n",all?"True":"False");return all?0:2;}
