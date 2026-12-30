// Program A, final check of one cell of parameters (8 corner points). Data per corner (made by corners.py, treated here only as a certificate):
//   parameters, T-tables for 1..4 holes, phi(r), Phi_3, Phi_4.  Checked: the lower bound B~_i(c) of every corner i for every hole set c of n = 1..4 holes joined at l1 distance <= R+4,
//   straight star: no cost if all other holes have l1 distance > R+3 from its centre (then us t' >= t^2 suffices, checked for the whole cell), else the pair state pays 2 t^2/us.
// usage: check_a DIR R corner1 ... corner8     (files DIR/corner_T1..4, DIR/corner.ph2, DIR/corner.ph34, DIR/corner.par: "J V t tp ut us e")
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstdint>
#include <string>
#include <vector>
#include <unordered_map>
#include <unordered_set>
#include <algorithm>
#include <sys/resource.h>
using namespace std;struct P{int x,y;bool operator<(const P&o)const{return x!=o.x?x<o.x:y<o.y;}bool operator==(const P&o)const{return x==o.x&&y==o.y;}};typedef uint64_t U;
struct C{int n;P h[4];};const int M=8;typedef double Vec[M];struct A{double a[M];};
int R,m;double J[M],V[M],t[M],tp[M],ut[M],us[M],e[M],f[M][40][40];unordered_map<U,A> T[5],F[5];
inline int l1(P a,P b){return abs(a.x-b.x)+abs(a.y-b.y);}
void srt(P*h,int n){for(int i=1;i<n;i++)for(int j=i;j>0&&h[j]<h[j-1];j--)swap(h[j],h[j-1]);}
U key(const C&c){U best=~0ULL;for(int s=0;s<8;s++){P t[4];for(int i=0;i<c.n;i++){int a=c.h[i].x,b=c.h[i].y;if(s&1)a=-a;if(s&2)b=-b;if(s&4)swap(a,b);t[i]={a,b};}srt(t,c.n);U k=0;for(int i=1;i<c.n;i++)k=(k<<14)|((U)(t[i].x-t[0].x)<<7)|(U)(t[i].y-t[0].y+64);best=min(best,k);}return best;}
C unkey(U k,int n){C c;c.n=n;c.h[0]={0,0};for(int i=n-1;i>=1;i--){c.h[i]={(int)(k>>7&127),(int)(k&127)-64};k>>=14;}return c;}
int comps(const C&c,int r,C*o){int m=0;bool d[4]={0,0,0,0};for(int i=0;i<c.n;i++){if(d[i])continue;C&q=o[m++];q.n=0;int st[4],ns=0;st[ns++]=i;d[i]=true;while(ns){int a=st[--ns];q.h[q.n++]=c.h[a];for(int b=0;b<c.n;b++)if(!d[b]&&l1(c.h[a],c.h[b])<=r){d[b]=true;st[ns++]=b;}}}return m;}
void Phi(const C&c,Vec s){C o[4];int k=comps(c,R+2,o);for(int v=0;v<m;v++)s[v]=1;for(int i=0;i<k;i++){if(o[i].n==1)continue;if(o[i].n==2){int x=abs(o[i].h[0].x-o[i].h[1].x),y=abs(o[i].h[0].y-o[i].h[1].y);if(x+y<=R)for(int v=0;v<m;v++)s[v]*=f[v][x][y];}else{const A&a=F[o[i].n].at(key(o[i]));for(int v=0;v<m;v++)s[v]*=a.a[v];}}}
bool in(const C&c,P q){for(int i=0;i<c.n;i++)if(c.h[i]==q)return true;return false;}
double tmax;long alt=0;
void B(const C&c,Vec b){C o[4];int k=comps(c,3,o);double co=0;for(int i=0;i<c.n;i++)for(int j=0;j<i;j++)co+=1/hypot(c.h[i].x-c.h[j].x,c.h[i].y-c.h[j].y);for(int v=0;v<m;v++)b[v]=V[v]*co-c.n*e[v]/2;for(int i=0;i<k;i++){const A&a=T[o[i].n].at(key(o[i]));for(int v=0;v<m;v++)b[v]+=a.a[v];}
 Vec p0,p,kin;Phi(c,p0);for(int v=0;v<m;v++)kin[v]=0;for(int i=0;i<c.n;i++)for(int a=-1;a<2;a+=2)for(int g=-1;g<2;g+=2){C d=c;d.h[i].x+=a;d.h[i].y+=g;if(in(c,d.h[i]))continue;Phi(d,p);for(int v=0;v<m;v++)kin[v]+=p[v];}
 for(int v=0;v<m;v++)b[v]-=tp[v]*kin[v]/p0[v];
 for(int i=0;i<c.n;i++){int cn=0,w=0;for(int j=0;j<c.n;j++)if(j!=i&&l1(c.h[i],c.h[j])==1){cn++;w=j;}if(cn!=1)continue;int d0=c.h[w].x-c.h[i].x,d1=c.h[w].y-c.h[i].y;int ord[4][2]={{d0,d1},{-d0,-d1},{-d1,d0},{d1,-d0}};P o={2*c.h[i].x-c.h[w].x,2*c.h[i].y-c.h[w].y};bool ok=!in(c,o),iso=true;(void)d0;(void)d1;(void)ord;
  for(int j=0;j<c.n;j++)if(j!=i&&j!=w){if(l1(c.h[j],o)==1||l1(c.h[j],c.h[w])==1)ok=false;if(l1(c.h[j],c.h[i])<=R+3)iso=false;}if(!ok)continue;if(!iso){alt++;for(int v=0;v<m;v++)b[v]-=2*t[v]*t[v]/us[v];}}}
vector<U> grow(int n,int r){vector<U> cur={0};if(n==1)return cur;for(int k=1;k<n;k++){unordered_set<U> nx;for(U u:cur){C c=unkey(u,k);for(int i=0;i<k;i++)for(int a=-r;a<=r;a++)for(int b=-r+abs(a);b<=r-abs(a);b++){P q={c.h[i].x+a,c.h[i].y+b};if(in(c,q))continue;C d=c;d.n=k+1;d.h[k]=q;nx.insert(key(d));}}cur.assign(nx.begin(),nx.end());sort(cur.begin(),cur.end());}return cur;}
int main(int ac,char**av){string D=av[1];R=atoi(av[2]);m=ac-3;tmax=0;for(int v=0;v<m;v++){string s=D+"/"+av[3+v];FILE*g=fopen((s+".par").c_str(),"r");if(!g||fscanf(g,"%lf %lf %lf %lf %lf %lf %lf",&J[v],&V[v],&t[v],&tp[v],&ut[v],&us[v],&e[v])!=7){printf("no data %s\n",s.c_str());return 1;}fclose(g);tmax=max(tmax,t[v]/tp[v]);
  for(int k=1;k<=4;k++){g=fopen((s+"_T"+to_string(k)).c_str(),"r");if(!g)return 1;C h;h.n=k;while(true){bool ok=true;for(int i=0;i<k;i++)if(fscanf(g,"%d %d",&h.h[i].x,&h.h[i].y)!=2){ok=false;break;}double x;if(!ok||fscanf(g,"%lf",&x)!=1)break;T[k][key(h)].a[v]=x;}fclose(g);}
  for(int x=0;x<40;x++)for(int y=0;y<40;y++)f[v][x][y]=1;g=fopen((s+".ph2").c_str(),"r");int x,y;double z;while(fscanf(g,"%d %d %lf",&x,&y,&z)==3)f[v][x][y]=f[v][y][x]=z;fclose(g);
  g=fopen((s+".ph34").c_str(),"r");int n;unsigned long long k;while(fscanf(g,"%d %llu %lf",&n,&k,&z)==3){if(!(z>0)){printf("Phi not positive\n");return 1;}F[n][k].a[v]=z;}fclose(g);}
 {double r=1e9;for(int v=0;v<m;v++)r=min(r,us[v]/tp[v]);printf("star condition min(us/t')/max(t/t')^2 = %.3f %s\n",r/(tmax*tmax),r>=tmax*tmax?"ok":"FAILS");}
 for(int n=1;n<=4;n++){auto S=grow(n,R+4);Vec mn;U arg[M];for(int v=0;v<m;v++)mn[v]=1e9;for(U u:S){Vec b;B(unkey(u,n),b);for(int v=0;v<m;v++)if(b[v]<mn[v])mn[v]=b[v],arg[v]=u;}
  printf("n=%d shapes %zu (stars without the slack rule: %ld)  min B (units J/9):",n,S.size(),alt);alt=0;double all=1e9;for(int v=0;v<m;v++){double x=mn[v]*9/J[v];all=min(all,x);printf(" %.4f",x);}printf("  smallest %.5f\n",all);}
 struct rusage ru;getrusage(RUSAGE_SELF,&ru);printf("memory %ld MB\n",ru.ru_maxrss/1000000);}
