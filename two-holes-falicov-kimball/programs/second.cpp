// Program 2, separately written. Modes:
//  G E            : table g(e) = largest eigenvalue over pairs of partitions (rows m, columns n) with e bonds, e <= E; partitions discarded by chains of rows; Collatz-Wielandt ratios in double precision
//  A n G          : all fixed site animals with <= n sites (Redelmeier's order); checks lambda(C) <= g(e(C)); prints the largest value of lambda(C) - g(e)
//  C c T G out    : all animals C with lambda(C) > T + c(e+f+o) (o = lower bound of the other bad bonds from rows, columns and plaquettes), Redelmeier's order (queue of untried cells)
//  H file         : lines "e x"; checks lambda(S) <= x for every pair of partitions with e bonds
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <string>
#include <vector>
#include <algorithm>
#include <map>
#include <set>
#include <sys/resource.h>
using namespace std; typedef vector<signed char> P;
static double cw(int n,const vector<vector<int>>&nb,double stop){ vector<double>x(n,1.),y(n); double hi=9; for(int it=0;it<20000;it++){ hi=0; double M=0,a=0,b=0; for(int i=0;i<n;i++){double s=1.4*x[i]; for(int j:nb[i])s+=x[j]; y[i]=s; hi=max(hi,s/x[i]); M=max(M,s); a+=s*x[i]; b+=x[i]*x[i];} hi-=1.4; if(hi<=stop||hi-(a/b-1.4)<1e-11)break; for(int i=0;i<n;i++)x[i]=y[i]/M;} return hi; }
static int pos(int i){return i==0?0:(i%2?(i+1)/2:-(i/2));}
static double lamS(const P&m,const P&n,double stop){ map<pair<int,int>,int> id; vector<vector<int>> nb; auto g=[&](int x,int y){auto k=make_pair(x,y);auto it=id.find(k);if(it!=id.end())return it->second;int i=id.size();id[k]=i;nb.push_back({});return i;};
  for(size_t j=0;j<m.size();j++)for(int b=0;b<m[j];b++){int u=g(pos(b?b-1:0),pos(j)),v=g(pos(b+1),pos(j));nb[u].push_back(v);nb[v].push_back(u);}
  for(size_t i=0;i<n.size();i++)for(int b=0;b<n[i];b++){int u=g(pos(i),pos(b?b-1:0)),v=g(pos(i),pos(b+1));nb[u].push_back(v);nb[v].push_back(u);} return cw(nb.size(),nb,stop); }
static double al[200];
static bool chainle(const P&p,double x){ double t=(x-sqrt(x*x-4))/2,s[2]={t,t}; if(x<=2)return false; for(int j=(int)p.size();j>=2;j--){double d=x-al[p[j-1]]-s[j&1]; if(d<=0)return false; s[j&1]=1/d;} return x-al[p[0]]-s[0]-s[1]>=0; }
static vector<vector<pair<double,P>>> Ls; static vector<double> T; static int Emax;
static void rec(P&p,int s,int left){ if(s>0){ if(!chainle(p,max(T[s+1<=Emax?s+1:Emax],2.0001))){double lo=2,hi=4;for(int i=0;i<30;i++){double q=(lo+hi)/2; if(chainle(p,q))hi=q;else lo=q;} Ls[s].push_back({hi,p});} } if(left==0)return; for(int x=min(left,s?(int)p.back():left);x>=1;x--){p.push_back(x);rec(p,s+x,left-x);p.pop_back();} }
static vector<double> readG(const char*f){ vector<double>g(1,0.); FILE*h=fopen(f,"r"); int e; double l; char rest[400]; while(fscanf(h,"%d %lf%399[^\n]",&e,&l,rest)>=2)g.push_back(l); fclose(h); return g; }
static const int W=80; static signed char st[W*W]; static const int D[4]={1,-1,W,-W}; static vector<int> K; static vector<double> g; static double c,TT; static int nmax,emx; static vector<int> cap; static long nodes=0,cnt=0; static double worst=-9; static bool wall=false; static FILE*fo; static bool modeA;
// st: 0 free, 1 in, 2 out (heavy if next to K), 3 queued
static double lamK(double stop){ static int ix[W*W]; int n=K.size(); for(int i=0;i<n;i++)ix[K[i]]=i; vector<vector<int>>nb(n); for(int i=0;i<n;i++)for(int d=0;d<4;d++)if(st[K[i]+D[d]]==1)nb[i].push_back(ix[K[i]+D[d]]); return cw(n,nb,stop); }
static void known(bool all,int&f,int&o){ // f = heavy-heavy bonds among the decided outer sites; o = parity bound (only for a complete cluster)
  static vector<int> bd; bd.clear(); static int mark[W*W]; static int tk=0; tk++; for(int p:K)for(int d=0;d<4;d++){int q=p+D[d]; if(st[q]==2&&mark[q]!=tk){mark[q]=tk;bd.push_back(q);}}
  f=0; for(int q:bd){ if(mark[q+1]==tk)f++; if(mark[q+W]==tk)f++; } if(!all)return;
  static int r[W],k[W]; memset(r,0,sizeof r);memset(k,0,sizeof k); map<int,int> pl; auto add=[&](int p,int d){ if(d==1){r[p/W]^=1;pl[p]^=1;pl[p-W]^=1;}else{k[p%W]^=1;pl[p]^=1;pl[p-1]^=1;} };
  for(int p:K){if(st[p+1]==1)add(p,1);if(st[p+W]==1)add(p,W);} for(int q:bd){if(mark[q+1]==tk)add(q,1);if(mark[q+W]==tk)add(q,W);} int a=0,b=0; for(int i=0;i<W;i++)a+=r[i]+k[i]; for(auto&z:pl)b+=z.second; o=max(a,(b+1)/2); if(b==0)o+=1000; }
static void go(vector<int>&Q,size_t h,int e){ nodes++; // Q[h..] = untried cells
  if(h==Q.size()){ if(modeA)return; int f,o; known(true,f,o); bool cl=o>=1000; if(cl)o-=1000; double l=lamK(TT+c*(e+f+o)); if(l>TT+c*(e+f+o)){cnt++; fprintf(fo,"%d %d %d %d %.12f",e,f,o,(int)cl,l); for(int p:K)fprintf(fo," %d %d",p%W-W/2,p/W-W/2); fprintf(fo,"\n");} return; }
  int q=Q[h]; int k=0; for(int d=0;d<4;d++)k+=st[q+D[d]]==1;
  bool in= modeA ? (int)K.size()<nmax : e+k<=emx; int f=0,o=0; 
  if(in){ if(q%W<4||q%W>=W-4||q/W>=W-4)wall=true; st[q]=1; K.push_back(q); size_t s=Q.size(); for(int d=0;d<4;d++)if(st[q+D[d]]==0){st[q+D[d]]=3;Q.push_back(q+D[d]);}
    bool ok=true; if(!modeA){known(false,f,o); ok=f<=cap[e+k];} else { cnt++; double l=lamK(-1); worst=max(worst,l-g[e+k]); }
    if(ok)go(Q,h+1,e+k); while(Q.size()>s){st[Q.back()]=0;Q.pop_back();} K.pop_back(); }
  st[q]=2; bool ok=true; if(!modeA){known(false,f,o); ok=f<=cap[e];} if(ok)go(Q,h+1,e); st[q]=3; }
int main(int ac,char**av){ for(int m=0;m<200;m++)al[m]=m?2*cos(M_PI/(m+2)):0;
  if(av[1][0]=='G'){ Emax=atoi(av[2]); T.assign(Emax+2,0); P bm{1},bn{}; T[1]=1; // greedy lower values
    for(int e=2;e<=Emax;e++){ double b=0; P m1,n1; auto t=[&](const P&m,const P&n){double l=lamS(m,n,b);if(l>b){b=l;m1=m;n1=n;}}; for(int z=0;z<2;z++){ const P&p=z?bn:bm; for(size_t i=0;i<=p.size();i++){ P q=p; if(i==p.size())q.push_back(1); else { if(i&&p[i-1]==p[i])continue; q[i]++; } if(z)t(bm,q);else t(q,bn);} } bm=m1;bn=n1;T[e]=b-1e-9; }
    Ls.resize(Emax+1); P p; rec(p,0,Emax-1); size_t tot=0; for(auto&l:Ls)tot+=l.size(); struct rusage ru; getrusage(RUSAGE_SELF,&ru); fprintf(stderr,"partitions kept %zu rss %.0f MB\n",tot,ru.ru_maxrss/1048576.);
    for(int e=1;e<=Emax;e++){ if(e<=8){ // small: complete, no pruning
        vector<vector<P>> al2(e+1); P q; auto r2=[&](auto&&self,int s,int left,int tgt)->void{ if(left==0){al2[tgt].push_back(q);return;} for(int x=min(left,s?(int)q.back():left);x>=1;x--){q.push_back(x);self(self,s+x,left-x,tgt);q.pop_back();} }; for(int s=0;s<=e;s++)r2(r2,0,s,s); double b=0; for(int s=0;s<=e;s++)for(auto&m:al2[s])for(auto&n:al2[e-s])b=max(b,lamS(m,n,b)); printf("%d %.10f\n",e,b); continue; }
      double b=T[e]; long tested=0; string best; for(int s=1;2*s<=e;s++)for(auto&m:Ls[s])if(m.first>b)for(auto&n:Ls[e-s])if(n.first>b){ if((int)m.second.size()>n.second[0]+1||(int)n.second.size()>m.second[0]+1)continue; tested++; double l=lamS(m.second,n.second,b); if(l>b){b=l;best="m=";for(int x:m.second)best+=to_string(x)+",";best+="n=";for(int x:n.second)best+=to_string(x)+",";} } printf("%d %.10f tested %ld %s\n",e,b,tested,best.c_str()); fflush(stdout); }
    puts("RESULT G done"); return 0; }
  if(av[1][0]=='H'){ // H file : lines "e x"; checks lambda(S) <= x for every pair of partitions with e bonds
    vector<pair<int,double>> q; FILE*h=fopen(av[2],"r"); int e; double x; Emax=0; while(fscanf(h,"%d %lf",&e,&x)==2){q.push_back({e,x});Emax=max(Emax,e);} fclose(h); T.assign(Emax+2,9); for(auto&z:q)for(int s=0;s<=z.first;s++)T[s]=min(T[s],z.second); T[Emax+1]=T[Emax];
    Ls.resize(Emax+1); P p; rec(p,0,Emax-1); size_t tot=0; for(auto&l:Ls)tot+=l.size(); long bad=0; for(auto&z:q){ long tested=0; double b=0; for(int s=1;2*s<=z.first;s++)for(auto&m:Ls[s])if(m.first>z.second)for(auto&n:Ls[z.first-s])if(n.first>z.second){ if((int)m.second.size()>n.second[0]+1||(int)n.second.size()>m.second[0]+1)continue; tested++; double l=lamS(m.second,n.second,z.second); b=max(b,l); if(l>z.second)bad++; } printf("e %d x %.6f tested %ld largest certified %.6f\n",z.first,z.second,tested,b); }
    printf("partitions %zu\nRESULT H violations %ld\n",tot,bad); return bad!=0; }
  modeA=av[1][0]=='A'; int o=(W/2)*W+W/2; memset(st,0,sizeof st); for(int p=0;p<W*W;p++)if(p<o||p%W<2||p%W>=W-2||p/W>=W-2)st[p]=2; vector<int>Q;
  if(modeA){ nmax=atoi(av[2]); g=readG(av[3]); }
  else { c=atof(av[2]); TT=atof(av[3]); g=readG(av[4]); int E=g.size()-1; emx=0; for(int e=1;e<=E;e++)if(g[e]+1e-9>TT+c*e)emx=e; if(emx==E){puts("table too short");return 2;} cap.assign(emx+1,-1); int m=-1; for(int e=emx;e>=0;e--){ if(e)m=max(m,(int)floor((g[e]+1e-9-TT)/c-e)); cap[e]=m; } fo=fopen(av[5],"w"); }
  st[o]=1;K.push_back(o);for(int d=0;d<4;d++)if(st[o+D[d]]==0){st[o+D[d]]=3;Q.push_back(o+D[d]);} go(Q,0,0); if(modeA)printf("animals %ld largest lambda-g(e) %.3e\nRESULT A done\n",cnt+1,worst); else {fclose(fo);printf("emax %d cap0 %d nodes %ld kept %ld\nRESULT C %s\n",emx,cap[0],nodes,cnt,wall?"WALL REACHED":"done");} }
