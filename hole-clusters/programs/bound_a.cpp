// PROGRAM A: lower bound for THREE holes in the t-J_z model (t = 1), over all spin states, on every even torus with L >= 64.   E_L(3) - E_L(0) >= c
// It looks for a positive function phi, invariant under translations and the 8 symmetries: a table u on a finite set T, and g[a][min(b,60)] elsewhere
// (a = neighbouring pairs of holes, b = broken bonds), and then decides in integers, for every configuration,
//        sum over hops phi(c') <= w(c) phi(c),     w = J b/2 + K(12-a)/4 - c,   K = J(1+g).
// Rows: c in T; c next to T; all others, where only g enters. Linked holes (steps of L1 length <= 3) with b <= Be: all near sets are listed;
// b > Be: all 0/1 patterns near the holes (shapes with at most nmax sites near the holes jointly, otherwise one hole separately); holes that are not linked: patterns with a common budget b.
// usage: bound_a nmax Be mix maxT  J*1000:g:c*10000 ...          exit status 0: all proved, 2: not all
#include <vector>
#include <algorithm>
#include <set>
#include <unordered_set>
#include <map>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cmath>
using namespace std; typedef unsigned __int128 U128; typedef unsigned int u32;
typedef pair<int,int> P2; static const int dx4[4]={1,0,-1,0},dy4[4]={0,1,0,-1};
struct Rl{int bl;vector<P2> h;bool operator<(const Rl&o)const{return bl!=o.bl?bl<o.bl:h<o.h;}};
static int L1(P2 p,P2 q){return abs(p.first-q.first)+abs(p.second-q.second);}
static bool dom(const Rl&r,const Rl&s){for(size_t i=0;i<r.h.size();i++)if(r.h[i].second>s.h[i].second)return false;return r.bl<=s.bl;}
static vector<Rl> prune(vector<Rl> v){sort(v.begin(),v.end(),[](const Rl&a,const Rl&b){if(a.bl!=b.bl)return a.bl<b.bl;int s=0,t=0;for(auto&x:a.h)s+=x.second;for(auto&x:b.h)t+=x.second;return s!=t?s<t:a.h<b.h;});map<vector<int>,vector<Rl>> w;vector<Rl> o;for(auto&r:v){vector<int> k;for(auto&h:r.h)k.push_back(h.first);auto&z=w[k];bool d=false;for(auto&s:z)if(dom(s,r)){d=true;break;}if(!d){z.push_back(r);o.push_back(r);}}return o;}
struct Hs{size_t operator()(const U128&k)const{unsigned long long a=k,b=k>>64;a^=b*0x9E3779B97F4A7C15ULL;a^=a>>31;a*=0xBF58476D1CE4E5B9ULL;return a^(a>>29);}};
static int nsites(const vector<P2>&hs,int m){set<P2> s;for(int i=0;i<m;i++)for(int x=-2;x<=2;x++)for(int y=-2;y<=2;y++)if(abs(x)+abs(y)<=2){P2 p(hs[i].first+x,hs[i].second+y);if(find(hs.begin(),hs.end(),p)==hs.end())s.insert(p);}return s.size();}
// rules for the hops of the holes hs[0..m-1]; the other members of hs are holes too, but their hops are not counted
static vector<Rl> rules(const vector<P2>&hs,int m){vector<P2> si;auto ish=[&](P2 p){return find(hs.begin(),hs.end(),p)!=hs.end();};
  for(int i=0;i<m;i++)for(int x=-2;x<=2;x++)for(int y=-2;y<=2;y++)if(abs(x)+abs(y)<=2){P2 p(hs[i].first+x,hs[i].second+y);if(!ish(p)&&find(si.begin(),si.end(),p)==si.end())si.push_back(p);}
  auto ix=[&](P2 p){auto it=find(si.begin(),si.end(),p);if(it==si.end()){printf("bug\n");exit(1);}return (int)(it-si.begin());};int n=si.size();
  vector<P2> bd;for(int i=0;i<n;i++){bool a1=false;for(int k=0;k<m;k++)a1|=L1(si[i],hs[k])==1;if(!a1)continue;for(int d=0;d<4;d++){P2 q(si[i].first+dx4[d],si[i].second+dy4[d]);if(ish(q))continue;int j=ix(q);P2 e(min(i,j),max(i,j));if(find(bd.begin(),bd.end(),e)==bd.end())bd.push_back(e);}}
  struct Hop{int y,c,nn;u32 mx,my;};vector<Hop> hp;vector<int> das;for(int i=0;i<m;i++)for(int d=0;d<4;d++){P2 y(hs[i].first+dx4[d],hs[i].second+dy4[d]);if(ish(y))continue;Hop h;h.y=ix(y);int da=0;for(size_t j=0;j<hs.size();j++)if((int)j!=i)da+=(L1(y,hs[j])==1)-(L1(hs[i],hs[j])==1);h.mx=h.my=0;
    for(int e=0;e<4;e++){P2 z(hs[i].first+dx4[e],hs[i].second+dy4[e]);if(z!=y&&!ish(z))h.mx|=1u<<ix(z);P2 w(y.first+dx4[e],y.second+dy4[e]);if(w!=hs[i]&&!ish(w))h.my|=1u<<ix(w);}h.nn=__builtin_popcount(h.mx);auto it=find(das.begin(),das.end(),da);h.c=it-das.begin();if(it==das.end())das.push_back(da);hp.push_back(h);}
  if(das.size()>4){printf("bug classes\n");exit(1);}
  unordered_set<U128,Hs> A;A.reserve(1<<16);for(u32 q=0;q<(1u<<(n-1));q++){int bl=0;for(auto&e:bd)bl+=((q>>e.first)^(q>>e.second))&1;U128 k=bl;for(auto&h:hp){u32 v=-((q>>h.y)&1); // all ones if v=1
      int D=(v?__builtin_popcount(q&h.mx):h.nn-__builtin_popcount(q&h.mx))-__builtin_popcount((q^v)&h.my);k+=(U128)1<<(8+28*h.c+4*(D+3));}A.insert(k);}
  vector<Rl> v;for(auto k:A){Rl r;r.bl=(int)(k&255);for(size_t c=0;c<das.size();c++)for(int D=-3;D<=3;D++){int z=(int)((k>>(8+28*c+4*(D+3)))&15);for(int i=0;i<z;i++)r.h.push_back({das[c],D});}sort(r.h.begin(),r.h.end());v.push_back(r);}
  return prune(v);}
static vector<P2> canon3(vector<P2> h){vector<P2> best;for(int s=0;s<8;s++){vector<P2> v;for(auto p:h){int x=p.first,y=p.second;if(s&4)x=-x;for(int q=0;q<(s&3);q++){int t=x;x=-y;y=t;}v.push_back({x,y});}sort(v.begin(),v.end());P2 o=v[0];for(auto&p:v){p.first-=o.first;p.second-=o.second;}if(s==0||v<best)best=v;}return best;}
struct Rows{vector<Rl> tri[3];vector<Rl> pr[2],one;int ntri=0,nex=0;map<P2,vector<Rl>> sh; // sh[(a,b)]: near sets with b-e broken bonds plus closed lines elsewhere, e>=4
  static vector<Rl> merge(const vector<Rl>&A,const vector<Rl>&B){vector<Rl> o;for(auto&r:A)for(auto&s:B){Rl q;q.bl=max(r.bl,s.bl);q.h=r.h;q.h.insert(q.h.end(),s.h.begin(),s.h.end());sort(q.h.begin(),q.h.end());o.push_back(q);if(o.size()>400000)o=prune(o);}return prune(o);}
  void init(int nmax){one=rules({{0,0}},1);for(auto q:vector<P2>{{1,0},{1,1},{2,0},{2,1},{3,0}}){auto r=rules({{0,0},q},2);int a=L1(q,{0,0})==1;pr[a].insert(pr[a].end(),r.begin(),r.end());}for(auto&p:pr)p=prune(p);
    set<vector<P2>> T;const int R=6;for(int x=-3;x<=3;x++)for(int y=-3;y<=3;y++)for(int u=-R;u<=R;u++)for(int v=-R;v<=R;v++){P2 h[3]={{0,0},{x,y},{u,v}};if(h[0]==h[1]||h[0]==h[2]||h[1]==h[2])continue;if(L1(h[0],h[1])>3||min(L1(h[0],h[2]),L1(h[1],h[2]))>3)continue;T.insert(canon3({h[0],h[1],h[2]}));}
    for(auto&t:T){int a=(L1(t[0],t[1])==1)+(L1(t[0],t[2])==1)+(L1(t[1],t[2])==1);ntri++;vector<Rl> r;if(nsites(t,3)<=nmax){r=rules(t,3);nex++;}else{int bi=0,bs=-1;for(int i=0;i<3;i++){int s=L1(t[i],t[(i+1)%3])+L1(t[i],t[(i+2)%3]);if(s>bs){bs=s;bi=i;}}r=merge(rules({t[(bi+1)%3],t[(bi+2)%3],t[bi]},2),rules({t[bi],t[(bi+1)%3],t[(bi+2)%3]},1));}
      tri[a].insert(tri[a].end(),r.begin(),r.end());if(tri[a].size()>20000)tri[a]=prune(tri[a]);}
    for(auto&t:tri)t=prune(t);printf("geometries with links <=3: %d (exact %d); rules a=0,1,2: %zu %zu %zu; pair rules %zu %zu; single %zu\n",ntri,nex,tri[0].size(),tri[1].size(),tri[2].size(),pr[0].size(),pr[1].size(),one.size());}
};
const int BM=60;typedef array<array<double,BM+16>,4> Gt;
// X[a][b] = max of the row sums: linked triples for b>Br, unlinked (budget) for all b
template<class V,class GG> static void rowmax(const Rows&R,int Br,GG g,V X[3][BM+1]){for(int a=0;a<3;a++)for(int b=0;b<=BM;b++)X[a][b]=0;
  auto sum=[&](const Rl&r,int a,int b){V s=0;for(auto&h:r.h)s+=g(a+h.first,max(b+h.second,0));return s;};
  for(int a=0;a<3;a++)for(int b=Br+1;b<=BM;b++)for(auto&r:R.tri[a])if(r.bl<=b)X[a][b]=max(X[a][b],sum(r,a,b));
  for(auto&z:R.sh)for(auto&r:z.second)X[z.first.first][z.first.second]=max(X[z.first.first][z.first.second],sum(r,z.first.first,z.first.second));
  for(int b=0;b<=BM;b++){auto pre=[&](const vector<Rl>&v,int a){vector<V> m(b+1,(V)-1);for(auto&r:v)if(r.bl<=b){V s=sum(r,a,b);for(int z=r.bl;z<=b;z++)m[z]=max(m[z],s);}return m;};
    for(int a=0;a<2;a++){auto one=pre(R.one,a);if(a==0)for(int i=0;i<=b;i++)for(int j=0;i+j<=b;j++)X[0][b]=max(X[0][b],one[i]+one[j]+one[b-i-j]);auto m=pre(R.pr[a],a);for(int i=0;i<=b;i++)if(m[i]>=0)X[a][b]=max(X[a][b],m[i]+one[b-i]);}}}
// best eta for the region outside, by value iteration
static bool trial(const Rows&R,int Br,double J,double K,double e,Gt&F,int itmax){auto w=[&](int b,int a){return J*b/2-a*K/4-e;};for(int it=0;it<itmax;it++){double X[3][BM+1];rowmax<double>(R,Br,[&](int a,int b){return F[a][min(b,BM+15)];},X);Gt Y=F;for(int a=0;a<3;a++)for(int b=0;b<=BM;b++){double ww=w(b,a);if(ww<=0&&X[a][b]>0)return false;Y[a][b]=X[a][b]>0?X[a][b]/ww:0;}for(int a=0;a<3;a++){for(int b=BM+1;b<BM+16;b++)Y[a][b]=Y[a][BM];for(int b=BM+14;b>=0;b--)Y[a][b]=max(Y[a][b],Y[a][b+1]);}double r=0,m=0;for(int a=0;a<3;a++)for(int b=0;b<=BM;b++)r=max(r,Y[a][b]/F[a][b]);if(r<=1)return true;for(int a=0;a<3;a++)for(int b=0;b<BM+16;b++){Y[a][b]=(Y[a][b]+F[a][b])/2;m=max(m,Y[a][b]);}for(int a=0;a<3;a++)for(int b=0;b<BM+16;b++)F[a][b]=max(Y[a][b]/m,1e-11);}return false;}
#include <string>
#include <cstring>
#include <sys/resource.h>
typedef unsigned short u16; typedef __int128 LL; static double rssMB(){rusage r;getrusage(RUSAGE_SELF,&r);return r.ru_maxrss/
#ifdef __APPLE__
1048576.0
#else
1024.0
#endif
;}
const int MF=21; const u16 NO=0xffff; struct Cf{u16 v[3+MF];bool operator==(const Cf&o)const{return !memcmp(v,o.v,sizeof v);}bool operator<(const Cf&o)const{return memcmp(v,o.v,sizeof v)<0;}};
static inline u16 enc(int x,int y){return (u16)(((x+64)<<8)|(y+64));}static inline int X_(u16 a){return (a>>8)-64;}static inline int Y_(u16 a){return (a&255)-64;}
struct C{int nf;P2 h[3];P2 f[MF+1];};static C dec(const Cf&k){C c;for(int i=0;i<3;i++)c.h[i]={X_(k.v[i]),Y_(k.v[i])};c.nf=0;for(int i=3;i<3+MF&&k.v[i]!=NO;i++)c.f[c.nf++]={X_(k.v[i]),Y_(k.v[i])};return c;}
static Cf canon(const C&c){Cf best;for(int s=0;s<8;s++){auto f=[&](P2 p){int x=p.first,y=p.second;if(s&4)x=-x;for(int q=0;q<(s&3);q++){int t=x;x=-y;y=t;}return P2(x,y);};P2 h[3];for(int i=0;i<3;i++)h[i]=f(c.h[i]);sort(h,h+3);Cf k;for(auto&z:k.v)z=NO;for(int i=0;i<3;i++)k.v[i]=enc(h[i].first-h[0].first,h[i].second-h[0].second);if(s&&memcmp(k.v,best.v,6)>0){bool gr=false;for(int i=0;i<3;i++)if(k.v[i]!=best.v[i]){gr=k.v[i]>best.v[i];break;}(void)gr;}
    for(int i=0;i<c.nf;i++){P2 p=f(c.f[i]);k.v[3+i]=enc(p.first-h[0].first,p.second-h[0].second);}sort(k.v+3,k.v+3+c.nf);if(s==0||k<best)best=k;}return best;}
static void ab(const C&c,int&a,int&b){a=(L1(c.h[0],c.h[1])==1)+(L1(c.h[0],c.h[2])==1)+(L1(c.h[1],c.h[2])==1);b=0;for(int i=0;i<c.nf;i++){for(int d=0;d<4;d++){P2 q(c.f[i].first+dx4[d],c.f[i].second+dy4[d]);if(q==c.h[0]||q==c.h[1]||q==c.h[2])continue;bool in=false;for(int j=0;j<c.nf;j++)if(c.f[j]==q){in=true;break;}b+=!in;}}}
template<class F> static bool hops(const C&c,F fn){bool full=false;for(int i=0;i<3;i++)for(int d=0;d<4;d++){P2 x=c.h[i],y(x.first+dx4[d],x.second+dy4[d]);if(y==c.h[0]||y==c.h[1]||y==c.h[2])continue;C e=c;e.h[i]=y;int w=-1;for(int j=0;j<c.nf;j++)if(c.f[j]==y)w=j;if(w>=0){e.nf--;e.f[w]=e.f[e.nf];}else{if(e.nf==MF){full=true;}e.f[e.nf]=x;e.nf++;}fn(e);}return !full;}
static size_t hsh(const Cf&k){unsigned long long h=1469598103934665603ULL;const unsigned long long*p=(const unsigned long long*)k.v;for(size_t i=0;i<sizeof(k.v)/8;i++){h^=p[i];h*=0x9E3779B97F4A7C15ULL;h^=h>>29;}return h;}
static vector<Cf> ks;static vector<u32> ht;static size_t hm;static void rehash(size_t s){ht.assign(s,~0u);hm=s-1;for(u32 i=0;i<ks.size();i++){size_t p=hsh(ks[i])&hm;while(ht[p]!=~0u)p=(p+1)&hm;ht[p]=i;}}
static u32 fnd(const Cf&k){size_t p=hsh(k)&hm;while(ht[p]!=~0u){if(ks[ht[p]]==k)return ht[p];p=(p+1)&hm;}return ~0u;}
static bool addk(const Cf&k){if(fnd(k)!=~0u)return false;if(2*(ks.size()+1)>ht.size())rehash(2*ht.size());size_t p=hsh(k)&hm;while(ht[p]!=~0u)p=(p+1)&hm;ht[p]=ks.size();ks.push_back(k);return true;}
// ---- listing of all near sets for linked holes, b<=BE (window 64x64)
const int W=64;static const int off[4]={1,W,-1,-W};static signed char val[W*W];static char inl[W*W];static int H[3];static vector<int> L;static int BE;static int rc[W],cc[W],nrc,hn;static size_t nst;static long cnt;
static inline bool hole(int s){return s==H[0]||s==H[1]||s==H[2];}static int hopa[12],hopD[12],nhop,A0;static u32 mxx[12][3];
template<class F> static void grow(size_t i,int b,F&leaf){if(i==L.size()){leaf(b);return;}int s=L[i];for(int v=0;v<2;v++){int e=0;for(int k=0;k<4;k++){int z=s+off[k];if(!hole(z)&&val[z]>=0)e+=val[z]!=v;}if(b+e>BE)continue;int h0=0;
   if(v){for(int k=0;k<4;k++)h0+=hole(s+off[k]);if(!rc[s/W]++)nrc++;if(!cc[s%W]++)nrc++;hn+=h0;if(i>=nst&&2*nrc-hn>BE){if(!--rc[s/W])nrc--;if(!--cc[s%W])nrc--;hn-=h0;continue;}}
   val[s]=v;size_t o=L.size();if(v)for(int k=0;k<4;k++){int z=s+off[k];if(!hole(z)&&!inl[z]){inl[z]=1;L.push_back(z);}}grow(i+1,b+e,leaf);while(L.size()>o){inl[L.back()]=0;L.pop_back();}val[s]=-1;if(v){if(!--rc[s/W])nrc--;if(!--cc[s%W])nrc--;hn-=h0;}}}
static void deltas(){auto v=[&](int s){return val[s]==1?1:0;};nhop=0;for(int i=0;i<3;i++)for(int k=0;k<4;k++){int x=H[i],y=x+off[k];if(hole(y))continue;int nd=1-v(y),D=0,da=0;for(int j=0;j<4;j++){int z=x+off[j];if(hole(z))da--;else if(j!=k)D+=v(z)!=nd;int w=y+off[j];if(w!=x){if(hole(w))da++;else D-=v(w)!=v(y);}}hopa[nhop]=da;hopD[nhop]=D;nhop++;}}
static C cur(){C c;for(int i=0;i<3;i++)c.h[i]={H[i]%W-H[0]%W,H[i]/W-H[0]/W};c.nf=0;for(int s:L)if(val[s]==1){if(c.nf==MF){printf("flipped set too large\n");exit(1);}c.f[c.nf++]={s%W-H[0]%W,s/W-H[0]/W};}return c;}
template<class F> static void nearsets(F leaf){set<vector<P2>> T;for(int x=-3;x<=3;x++)for(int y=-3;y<=3;y++)for(int u=-6;u<=6;u++)for(int v=-6;v<=6;v++){P2 h[3]={{0,0},{x,y},{u,v}};if(h[0]==h[1]||h[0]==h[2]||h[1]==h[2])continue;if(L1(h[0],h[1])>3||min(L1(h[0],h[2]),L1(h[1],h[2]))>3)continue;T.insert(canon3({h[0],h[1],h[2]}));}
  for(auto&t:T){int c0=W*32+32;for(int i=0;i<3;i++)H[i]=c0+t[i].first+W*t[i].second;A0=(L1(t[0],t[1])==1)+(L1(t[0],t[2])==1)+(L1(t[1],t[2])==1);memset(val,-1,sizeof val);memset(inl,0,sizeof inl);memset(rc,0,sizeof rc);memset(cc,0,sizeof cc);nrc=hn=0;L.clear();for(int r=0;r<2;r++){vector<int> src=r?L:vector<int>(H,H+3);for(int s:src)for(int k=0;k<4;k++){int y=s+off[k];if(!hole(y)&&!inl[y]){inl[y]=1;L.push_back(y);}}}nst=L.size();grow(0,0,leaf);}}
int main(int ac,char**av){setvbuf(stdout,0,_IOLBF,0);int nmax=atoi(av[1]);int Be=atoi(av[2]);double mix=atof(av[3]);size_t maxT=atol(av[4]);BE=Be;Rows R;R.init(nmax);{BE=Be-4;auto lf=[&](int b){deltas();Rl r;r.bl=b;for(int k=0;k<nhop;k++)r.h.push_back({hopa[k],hopD[k]});sort(r.h.begin(),r.h.end());for(int e=4;b+e<=Be;e++)R.sh[P2(A0,b+e)].push_back(r);};if(BE>=0)nearsets(lf);for(auto&z:R.sh)z.second=prune(z.second);BE=Be;}bool all=true;
  for(int q=5;q<ac;q++){long jj,gg,cl;if(sscanf(av[q],"%ld:%ld:%ld",&jj,&gg,&cl)!=3)return 1;double J=jj/1000.,K=J*(1+gg),eta=cl/1e4-3*K;auto w=[&](int b,int a){return J*b/2-a*K/4-eta;};
    auto fail=[&](const char*s){printf("claim J %ld/1000 g %ld: E3-E0 >= %ld/10000  NOT PROVED (%s) %.0f MB\n",jj,gg,cl,s,rssMB());all=false;};
    // g: rows outside at a level between eta and the threshold
    double l=eta,h=eta+8;Gt G,F0;for(int a=0;a<4;a++)for(int b=0;b<BM+16;b++)F0[a][b]=pow(0.75,b);{Gt F=F0;if(!trial(R,Be,J,K,l,F,200)){fail("no g");continue;}G=F;}for(int t=0;t<9;t++){double e=(l+h)/2;Gt F=F0;if(trial(R,Be,J,K,e,F,120)){l=e;G=F;}else h=e;}double thr=l;{double e=eta+mix*(thr-eta);Gt F=F0;if(trial(R,Be,J,K,e,F,400))G=F;}
    auto gg_=[&](int a,int b){return G[a][min(max(b,0),BM)];};
    ks.clear();rehash(1<<16);for(auto h:vector<vector<P2>>{{{0,0},{1,0},{2,0}},{{0,0},{1,0},{0,1}}}){C c;c.nf=0;for(int i=0;i<3;i++)c.h[i]=h[i];addk(canon(c));}
    long nv=0,nn=0,shift=0;auto lf=[&](int b){nn++;deltas();double s=0;for(int k=0;k<nhop;k++)s+=gg_(A0+hopa[k],b+hopD[k]);if(s>(w(b,A0)-1e-3)*gg_(A0,b)){nv++;addk(canon(cur()));}for(int e=4;b+e<=Be;e++){double z=0;for(int k=0;k<nhop;k++)z+=gg_(A0+hopa[k],b+e+hopD[k]);if(z>(w(b+e,A0)-1e-6)*gg_(A0,b+e))shift++;}};nearsets(lf);
    printf("J %g g %ld: threshold outside %.4f, near sets %ld, violating %ld, violating with a far closed line %ld, T %zu  %.0f MB\n",J,gg,3*K+thr,nn,nv,shift,ks.size(),rssMB());if(shift){fail("shift");continue;}
    vector<double> u;vector<array<int,12>> nb;vector<double> bg;vector<float> ww;bool ok=true;for(int round=0;;round++){size_t n0=nb.size(),n=ks.size();
      nb.resize(n);bg.assign(n,0);ww.resize(n);for(size_t i=0;i<n;i++){C c=dec(ks[i]);int a,b;ab(c,a,b);ww[i]=w(b,a);int m=0;nb[i].fill(-1);bool f=hops(c,[&](const C&e){u32 j=e.nf>MF?~0u:fnd(canon(e));if(j!=~0u)nb[i][m]=j;else{int a1,b1;ab(e,a1,b1);bg[i]+=gg_(a1,b1);}m++;});(void)f;(void)n0;}
      u.resize(n,0);double ch=1;int it=0;for(;it<4000&&ch>1e-11;it++){ch=0;for(size_t i=n;i-->0;){double s=bg[i];for(int j:nb[i])if(j>=0)s+=u[j];double z=s/(ww[i]-2e-5);ch=max(ch,fabs(z-u[i])/(z+1e-300));u[i]=z;}double mx=0;if(it%50==49)for(double z:u)mx=max(mx,z);if(mx>1e12){it=4000;break;}}
      if(it>=4000){ok=false;printf("  round %d T %zu: table equation has no positive solution (claim above the energy of T)\n",round,n);break;}
      // outside neighbours
      size_t added=0;double um=0;for(double z:u)um=max(um,z);for(size_t i=0;i<n;i++){C c=dec(ks[i]);vector<C> o;hops(c,[&](const C&e){o.push_back(e);});int m=0;for(auto&e:o){if(nb[i][m++]>=0)continue;if(e.nf>MF){continue;}int a,b;ab(e,a,b);double s=0;hops(e,[&](const C&f){u32 j=f.nf>MF?~0u:fnd(canon(f));if(j!=~0u&&j<n)s+=u[j];else{int a1,b1;ab(f,a1,b1);s+=gg_(a1,b1);}});if(s>(w(b,a)-1e-5)*gg_(a,b))added+=addk(canon(e));}}
      printf("  round %d T %zu, sweeps %d, max u %.2f, next to T violating %zu  %.0f MB\n",round,n,it,um,added,rssMB());if(!added)break;if(ks.size()>maxT||rssMB()>1500){ok=false;break;}}
    if(!ok){fail("no closed table");continue;}
    // ---- exact check
    const LL q0=40000;auto wi=[&](long b,long a)->LL{return (LL)20*jj*b-(LL)10*a*jj*(1+gg)-4*(cl-30*jj*(1+gg));};double um=0;for(double z:u)um=max(um,z);double sc=(double)(1LL<<56)/max(um,1.0);
    vector<long long> U(u.size());for(size_t i=0;i<U.size();i++)U[i]=llround(u[i]*sc);long long Gi[3][BM+1];long f0=0,f1=0,f2=0,f3=0,f4=0,f5=0;for(int a=0;a<3;a++)for(int b=0;b<=BM;b++){Gi[a][b]=llround(G[a][b]*sc);if(Gi[a][b]<=0||(b&&Gi[a][b]>Gi[a][b-1]))f0++;}for(auto z:U)if(z<=0)f0++;auto gi=[&](int a,int b)->LL{if(a<0||a>2||b<0){f0++;return (LL)1<<62;}return Gi[a][min(b,BM)];};
    auto val_=[&](const C&e)->LL{u32 j=e.nf>MF?~0u:fnd(canon(e));if(j!=~0u)return U[j];int a,b;ab(e,a,b);return gi(a,b);};size_t nout=0;int ext=0,mf=0;
    for(size_t i=0;i<ks.size();i++){C c=dec(ks[i]);int a,b;ab(c,a,b);LL t=0;mf=max(mf,c.nf);for(int j=0;j<3;j++)ext=max(ext,max(abs(c.h[j].first),abs(c.h[j].second)));for(int j=0;j<c.nf;j++)ext=max(ext,max(abs(c.f[j].first),abs(c.f[j].second)));vector<C> o;hops(c,[&](const C&e){t+=val_(e);if(e.nf>MF||fnd(canon(e))==~0u)o.push_back(e);});if(q0*t>wi(b,a)*(LL)U[i])f1++;
      for(auto&e:o){nout++;if(e.nf>MF){f2++;continue;}int a1,b1;ab(e,a1,b1);LL s=0;hops(e,[&](const C&f){s+=val_(f);});if(q0*s>wi(b1,a1)*gi(a1,b1))f2++;}}
    long n2=0,nin=0;auto lf2=[&](int b){n2++;deltas();LL s=0;for(int k=0;k<nhop;k++)s+=gi(A0+hopa[k],b+hopD[k]);if(q0*s>wi(b,A0)*gi(A0,b)){if(fnd(canon(cur()))==~0u)f3++;else nin++;}for(int e=4;b+e<=Be;e++){LL z=0;for(int k=0;k<nhop;k++)z+=gi(A0+hopa[k],b+e+hopD[k]);if(q0*z>wi(b+e,A0)*gi(A0,b+e))f3++;}};nearsets(lf2);
    {static LL Xr[3][BM+1];rowmax<LL>(R,Be,[&](int a,int b)->LL{return Gi[a][min(b,BM)];},Xr);for(int a=0;a<3;a++)for(int b=0;b<=BM;b++)if(q0*Xr[a][b]>wi(b,a)*(LL)Gi[a][b])f4++;for(int a=0;a<3;a++){LL m=0;for(int a1=0;a1<3;a1++)m=max(m,(LL)Gi[a1][BM-3]);if(q0*12*m>wi(BM+1,a)*(LL)Gi[a][BM])f5++;}}
    if(const char*dn=getenv("CERTDIR")){char fn[400];snprintf(fn,sizeof fn,"%s/low3_%ld_%ld.txt",dn,jj,gg);FILE*f=fopen(fn,"w");fprintf(f,"J1000 %ld g %ld claim10000 %ld Be %d nmax %d\n",jj,gg,cl,Be,nmax);for(int a=0;a<3;a++){fprintf(f,"g %d",a);for(int b=0;b<=BM;b++)fprintf(f," %lld",Gi[a][b]);fprintf(f,"\n");}for(size_t i=0;i<ks.size();i++){C c=dec(ks[i]);fprintf(f,"%lld",U[i]);for(auto&p:c.h)fprintf(f," %d,%d",p.first,p.second);fprintf(f," ;");for(int j=0;j<c.nf;j++)fprintf(f," %d,%d",c.f[j].first,c.f[j].second);fprintf(f,"\n");}fclose(f);}
    bool good=!f0&&!f1&&!f2&&!f3&&!f4&&!f5;all&=good;printf("claim J %ld/1000 g %ld: E3-E0 >= %ld/10000  T %zu (extent %d, flipped <=%d), next to T %zu, near sets %ld (violating, in T: %ld); failed: sign %ld table %ld next %ld listed %ld patterns %ld high %ld  %s  %.0f MB\n",jj,gg,cl,ks.size(),ext,mf,nout,n2,nin,f0,f1,f2,f3,f4,f5,good?"PROVED":"NOT PROVED",rssMB());}
  printf("RESULT %s\n",all?"True":"False");return all?0:2;}
