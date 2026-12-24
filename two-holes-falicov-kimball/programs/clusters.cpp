// All connected finite C in Z^2 (up to translation) with lambda(C) > (t12 + c12 (e+f+o)) 1e-12: e = bonds of C, f = bonds between sites of the outer boundary (all heavy),
// o = number of rows and columns with an odd number of these bonds. Everything that decides is integer arithmetic (units 1e-12).
// Depth first: each site next to C is decided "in" or "out"; the first site is the lexicographic minimum. usage: clusters c12 t12 TABLE_G OUT
// A branch is cut only if (number of bonds so far, f so far) cannot be completed: lambda <= G(e') for every final e' >= e, and e, f never decrease.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <cstring>
#include <algorithm>
using namespace std; typedef long long ll; typedef __int128 LL;
static const int W=96; static signed char st[W*W]; // 0 undecided, 1 in, 2 out
static ll c12,t12; static int emax_; static long fcap[400]; static long nodes=0,leaves=0,kept=0; static FILE*fo; static size_t maxn=0; static bool wall=false;
static const int D[4]={1,-1,W,-W}; static vector<int> K;
static ll lam(ll target){ int n=K.size(); static int ix[W*W]; static double x[W*W+1],y[W*W]; static int nb[W*W][4]; static ll X[W*W+1]; for(int i=0;i<n;i++)ix[K[i]]=i; for(int i=0;i<n;i++)for(int d=0;d<4;d++){int q=K[i]+D[d]; nb[i][d]=st[q]==1?ix[q]:n;}
  for(int i=0;i<n;i++)x[i]=1; x[n]=0; X[n]=0; for(int it=0;;it++){ double hi=0,M=0,a=0,b=0; for(int i=0;i<n;i++){ y[i]=1.5*x[i]+x[nb[i][0]]+x[nb[i][1]]+x[nb[i][2]]+x[nb[i][3]]; hi=max(hi,y[i]/x[i]); M=max(M,y[i]); a+=y[i]*x[i]; b+=x[i]*x[i]; }
    hi-=1.5; if(hi*1e12<=target-20||hi-(a/b-1.5)<1e-11||it>40000){ ll best=0; for(int i=0;i<n;i++)X[i]=(ll)(x[i]*1125899906842624.)+1;
      for(int i=0;i<n;i++){ LL s=(LL)X[nb[i][0]]+X[nb[i][1]]+X[nb[i][2]]+X[nb[i][3]]; best=max(best,(ll)((s*(LL)1000000000000LL+X[i]-1)/X[i])); } return best; }
    for(int i=0;i<n;i++)x[i]=y[i]/M; } }
static bool bnd(int q){return st[q]==2&&(st[q+1]==1||st[q-1]==1||st[q+W]==1||st[q-W]==1);}
static int fcount(){int f=0; static int seen[W*W]; static int tick=0; tick++; for(int p:K)for(int d=0;d<4;d++){int q=p+D[d]; if(st[q]==2&&seen[q]!=tick){seen[q]=tick; if(st[q+1]==2&&bnd(q+1))f++; if(st[q+W]==2&&bnd(q+W))f++;}} return f;}
static int odd(){ static int r[W],k[W]; memset(r,0,sizeof r);memset(k,0,sizeof k); static int seen[W*W]; static int tick=0; tick++;
  for(int p:K){ if(st[p+1]==1)r[p/W]^=1; if(st[p+W]==1)k[p%W]^=1; for(int d=0;d<4;d++){int q=p+D[d]; if(st[q]==2&&seen[q]!=tick){seen[q]=tick; if(st[q+1]==2&&bnd(q+1))r[q/W]^=1; if(st[q+W]==2&&bnd(q+W))k[q%W]^=1;}} } int o=0; for(int i=0;i<W;i++)o+=r[i]+k[i]; return o; }
static void go(int e,int f){ nodes++; int best=-1,bk=0; for(int p:K)for(int d=0;d<4;d++){int q=p+D[d]; if(st[q]==0){int k=0,o=0;for(int g=0;g<4;g++){k+=st[q+D[g]]==1;o+=st[q+D[g]]==2;} if(8*k+o>bk){bk=8*k+o;best=q;}}}
  if(best<0){ leaves++; int n=e+f+odd(); ll thr=t12+c12*n,l=lam(thr); if(l>thr){ kept++; fprintf(fo,"%d %d %d %lld",e,f,n-e-f,l); for(int p:K)fprintf(fo," %d %d",p/W-W/2,p%W-W/2); fprintf(fo,"\n"); maxn=max(maxn,K.size()); } return; }
  int k=0; for(int g=0;g<4;g++)k+=st[best+D[g]]==1;
  if(e+k<=emax_&&f<=fcap[e+k]){ int a=best%W,b=best/W; if(a<4||a>=W-4||b>=W-4)wall=true; st[best]=1;K.push_back(best); go(e+k,f); K.pop_back(); }
  st[best]=2; int f2=fcount(); if(f2<=fcap[e])go(e,f2); st[best]=0; }
int main(int ac,char**av){ c12=atoll(av[1]);t12=atoll(av[2]); if(c12<=0||t12<=0)return 1; vector<ll> G(400,0); int E=0,e; ll l; { FILE*g=fopen(av[3],"r"); while(fscanf(g,"%d %lld",&e,&l)==2){G[e]=l;E=e;} fclose(g); }
  emax_=0; for(e=1;e<=E;e++)if(G[e]>t12+c12*e)emax_=e; if(emax_==E){puts("table too short");return 2;} long m=-1; for(e=emax_;e>=0;e--){ if(e>=1&&G[e]>t12)m=max(m,(long)((G[e]-t12-1)/c12)-e); fcap[e]=m; }
  fo=fopen(av[4],"w"); memset(st,0,sizeof st); int o=(W/2)*W+W/2; for(int p=0;p<W*W;p++)if(p<o||p%W<2||p%W>=W-2||p/W>=W-2)st[p]=2;
  st[o]=1;K.push_back(o); go(0,0); fclose(fo); printf("emax %d nodes %ld leaves %ld kept %ld largest %zu\nRESULT clusters %s\n",emax_,nodes,leaves,kept,maxn,wall?"WALL REACHED":"OK"); return wall?3:0; }
