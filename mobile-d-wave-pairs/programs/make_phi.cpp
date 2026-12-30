// Minima of B for clusters of n = 1..4 holes. Clusters: joined at l1 distance <= R+2. Comparison function Phi = product over clusters of Phi_k(cluster);
// Phi_1 = 1, Phi_2 = phi(r) (= 1 beyond R), Phi_3 and Phi_4 = solution of  (pot - extra - target_n) Phi = t' sum Phi(neighbours)  on all clusters (iteration from 0).
// A hop can join two clusters, so B is checked for all shapes joined at l1 distance <= R+4; beyond that B is additive (plus V/r >= 0).
// usage: make_phi t1 t2 t3 t4 phi target3 target4 [out]     stdin: J tp V ut us e R t       target4 < -50: only n <= 3
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <vector>
#include <map>
#include <unordered_map>
#include <unordered_set>
#include <algorithm>
#include <sys/resource.h>
using namespace std;struct P{int x,y;bool operator<(const P&o)const{return x!=o.x?x<o.x:y<o.y;}bool operator==(const P&o)const{return x==o.x&&y==o.y;}};typedef uint64_t U;
struct C{int n;P h[4];};
const int W=100;double f[W][W];double J,tp,V,ut,us,es;int R;unordered_map<U,double> T[5],F[5];
inline int l1(P a,P b){return abs(a.x-b.x)+abs(a.y-b.y);}
void srt(P*h,int n){for(int i=1;i<n;i++)for(int j=i;j>0&&h[j]<h[j-1];j--)swap(h[j],h[j-1]);}
U key(const C&c){U best=~0ULL;for(int s=0;s<8;s++){P t[4];for(int i=0;i<c.n;i++){int a=c.h[i].x,b=c.h[i].y;if(s&1)a=-a;if(s&2)b=-b;if(s&4)swap(a,b);t[i]={a,b};}srt(t,c.n);U k=0;for(int i=1;i<c.n;i++)k=(k<<14)|((U)(t[i].x-t[0].x)<<7)|(U)(t[i].y-t[0].y+64);best=min(best,k);}return best;}
C unkey(U k,int n){C c;c.n=n;c.h[0]={0,0};for(int i=n-1;i>=1;i--){c.h[i]={(int)(k>>7&127),(int)(k&127)-64};k>>=14;}return c;}
int comps(const C&c,int r,C*o){int m=0;bool d[4]={0,0,0,0};for(int i=0;i<c.n;i++){if(d[i])continue;C&q=o[m++];q.n=0;int st[4],ns=0;st[ns++]=i;d[i]=true;while(ns){int a=st[--ns];q.h[q.n++]=c.h[a];for(int b=0;b<c.n;b++)if(!d[b]&&l1(c.h[a],c.h[b])<=r){d[b]=true;st[ns++]=b;}}}return m;}
double Phi(const C&c){C o[4];int m=comps(c,R+2,o);double s=1;for(int i=0;i<m;i++){if(o[i].n==1)continue;if(o[i].n==2){int x=abs(o[i].h[0].x-o[i].h[1].x),y=abs(o[i].h[0].y-o[i].h[1].y);if(x+y<=R)s*=f[x][y];}else{auto it=F[o[i].n].find(key(o[i]));if(it==F[o[i].n].end()){printf("no Phi\n");exit(1);}s*=it->second;}}return s;}
double pot(const C&c){C o[4];int m=comps(c,3,o);double s=-c.n*es/2;for(int i=0;i<m;i++){auto it=T[o[i].n].find(key(o[i]));if(it==T[o[i].n].end()){printf("no T\n");exit(1);}s+=it->second;}for(int i=0;i<c.n;i++)for(int j=0;j<i;j++)s+=V/hypot(c.h[i].x-c.h[j].x,c.h[i].y-c.h[j].y);return s;}
bool in(const C&c,P q){for(int i=0;i<c.n;i++)if(c.h[i]==q)return true;return false;}
int hops(const C&c,C*o){int m=0;for(int i=0;i<c.n;i++)for(int a=-1;a<2;a+=2)for(int b=-1;b<2;b+=2){P q={c.h[i].x+a,c.h[i].y+b};if(in(c,q))continue;o[m]=c;o[m++].h[i]=q;}return m;}
double tq=1;
// Straight stars (hole i, its only hole neighbour w, the opposite end free): if every other hole has l1 distance > R+2 from the centre and the four end points, Phi is the same
// in the four states of the star and the slack of the four t' edges covers the hop (us t' >= t^2): no cost. Otherwise the pair state pays 2 t^2/us.
double extra(const C&h){double ex=0;int m=h.n;for(int i=0;i<m;i++){int c=0,w=0;for(int j=0;j<m;j++)if(j!=i&&l1(h.h[i],h.h[j])==1){c++;w=j;}if(c!=1)continue;P z={2*h.h[i].x-h.h[w].x,2*h.h[i].y-h.h[w].y};bool ok=!in(h,z),iso=true;
   for(int j=0;j<m;j++)if(j!=i&&j!=w){if(l1(h.h[j],z)==1||l1(h.h[j],h.h[w])==1)ok=false;if(l1(h.h[j],h.h[i])<=R+3)iso=false;}if(ok&&!iso)ex+=2*tq*tq/us;}return ex;}
double B(const C&c){C o[16];int m=hops(c,o);double k=0;for(int i=0;i<m;i++)k+=Phi(o[i]);return pot(c)-tp*k/Phi(c)-extra(c);}
vector<U> grow(int n,int r){vector<U> cur={0};if(n==1)return cur;for(int k=1;k<n;k++){unordered_set<U> nx;for(U u:cur){C c=unkey(u,k);for(int i=0;i<k;i++)for(int a=-r;a<=r;a++)for(int b=-r+abs(a);b<=r-abs(a);b++){P q={c.h[i].x+a,c.h[i].y+b};if(in(c,q))continue;C d=c;d.n=k+1;d.h[k]=q;nx.insert(key(d));}}cur.assign(nx.begin(),nx.end());sort(cur.begin(),cur.end());}return cur;}
void show(U u,int n){C c=unkey(u,n);for(int i=0;i<n;i++)printf("(%d,%d)",c.h[i].x,c.h[i].y);}
bool solve(int n,double target){auto S=grow(n,R+2);int N=S.size();unordered_map<U,int> ix;for(int i=0;i<N;i++){ix[S[i]]=i;}vector<double> d(N),src(N,0),x(N,0),p(N);vector<vector<int>> nb(N);C o[16];
 for(int i=0;i<N;i++){C c=unkey(S[i],n);p[i]=pot(c);int m=hops(c,o);for(int j=0;j<m;j++){auto it=ix.find(key(o[j]));if(it==ix.end())src[i]+=Phi(o[j]);else nb[i].push_back(it->second);}}
 int it=0;for(int pass=0;pass<14;pass++){for(int i=0;i<N;i++){d[i]=p[i]-target-(pass?extra(unkey(S[i],n)):0);if(d[i]<=0){printf("n=%d: potential below target at ",n);show(S[i],n);printf(" %.3f\n",d[i]);return false;}}
  double ch=1;for(int k=0;k<100000&&ch>1e-12;k++,it++){ch=0;for(int i=0;i<N;i++){double s=src[i];for(int j:nb[i])s+=x[j];s*=tp/d[i];if(s>1e14){printf("n=%d: diverges at target %.3f\n",n,target);return false;}ch=max(ch,fabs(s-x[i])/(s+1e-300));x[i]=s;}}double mv=0;for(int i=0;i<N;i++){double&o=F[n][S[i]];mv=max(mv,fabs(o-x[i])/x[i]);o=x[i];}if(pass>1&&mv<1e-7)break;}
 printf("n=%d target %.3f: %d clusters, %d sweeps\n",n,target,N,it);return true;}
void minima(int n,FILE*g){auto S=grow(n,R+4);vector<pair<double,U>> b;for(U u:S)b.push_back({B(unkey(u,n)),u});sort(b.begin(),b.end());struct rusage ru;getrusage(RUSAGE_SELF,&ru);printf("n=%d shapes %zu MIN=%.5f",n,S.size(),b[0].first);printf(" |");for(int i=0;i<3;i++){printf(" %.4f:",b[i].first);show(b[i].second,n);}printf(" MB=%ld\n",ru.ru_maxrss/1000000);fflush(stdout);
 if(g)for(auto&q:F[n])fprintf(g,"%d %llu %.17g\n",n,(unsigned long long)q.first,q.second);}
int main(int ac,char**av){if(scanf("%lf %lf %lf %lf %lf %lf %d %lf",&J,&tp,&V,&ut,&us,&es,&R,&tq)!=8)return 1;
 for(int k=1;k<=4;k++){FILE*g=fopen(av[k],"r");C h;h.n=k;while(g){bool ok=true;for(int i=0;i<k;i++)if(fscanf(g,"%d %d",&h.h[i].x,&h.h[i].y)!=2){ok=false;break;}double v;if(!ok||fscanf(g,"%lf",&v)!=1)break;T[k][key(h)]=v;}if(g)fclose(g);}
 {FILE*g=fopen(av[5],"r");int x,y;double v;while(fscanf(g,"%d %d %lf",&x,&y,&v)==3)f[x][y]=f[y][x]=v;fclose(g);}
 double t3=atof(av[6]),t4=atof(av[7]);FILE*g=ac>8?fopen(av[8],"w"):0;minima(1,0);minima(2,0);if(!solve(3,t3))return 0;minima(3,g);if(t4>-50){if(!solve(4,t4))return 0;minima(4,g);}if(g)fclose(g);}
