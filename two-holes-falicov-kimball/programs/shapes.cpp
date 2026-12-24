// Largest eigenvalue of "monotone" bond sets S (pairs of partitions m, n: row j holds the first m_j horizontal bonds, column i the first n_i vertical ones, order 0,1,-1,2,-2,..).
// shapes G E            : table  e  G12   with  lambda(S) <= G12 * 1e-12  for every monotone S with e bonds, e <= E  (certified in integers)
// shapes T < file       : lines "c12 t12" (units 1e-12); prints  c12 p12  with p12 >= t12 and  lambda(S) <= (p12 + c12 |S|) 1e-12  for every monotone S with |S| >= 41
//                         (sets whose rows and columns do not hang together are left out: then lambda(S) = lambda(S') for a smaller monotone set S'; certificate.py checks p12 + 41 c12 >= G(40))
// Certificate of lambda(S) <= g: a positive integer vector X with (A X)_i 10^12 <= g12 X_i for all i, tested in 128-bit integers (Collatz-Wielandt).
// Mode T discards partitions by tridiagonal chains, tested in double precision at x - 1e-9: every pivot that is accepted is exact for a matrix whose entries are changed by less than 1e-13.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
#include <sys/resource.h>
using namespace std; typedef vector<int> P; typedef long long ll; typedef __int128 LL;
struct Gr{int n;vector<int>a,b;};
static void build(const P&m,const P&n,Gr&g){
  int R=max(n.empty()?1:n[0]+1,(int)m.size()),C=max(m.empty()?1:m[0]+1,(int)n.size()); static int id[200][200]; g.a.clear();g.b.clear();g.n=0;
  for(int i=0;i<C;i++)for(int j=0;j<R;j++){ bool in=(j<(int)m.size()&&i<=m[j])||(i<(int)n.size()&&j<=n[i]); id[i][j]=in?g.n++:-1; }
  auto nb=[](int k,int&u,int&v){ if(k==1){u=0;v=1;} else {u=k-2;v=k;} }; int u,v;   // k-th bond of a line joins the places number u and v of the order 0,1,-1,2,-2,..
  for(size_t j=0;j<m.size();j++)for(int k=1;k<=m[j];k++){nb(k,u,v);g.a.push_back(id[u][j]);g.b.push_back(id[v][j]);}
  for(size_t i=0;i<n.size();i++)for(int k=1;k<=n[i];k++){nb(k,u,v);g.a.push_back(id[i][u]);g.b.push_back(id[i][v]);} }
static ll certified(const Gr&g,ll target){   // integer upper bound of lambda in units 1e-12; stops as soon as "target" is certified
  int n=g.n,e=g.a.size(); vector<double> x(n,1.),y(n); vector<ll> X(n); vector<LL> Y(n); double hi=9; ll best=9000000000000LL;
  for(int it=0;it<40000;it++){ for(int i=0;i<n;i++)y[i]=1.5*x[i]; for(int k=0;k<e;k++){y[g.a[k]]+=x[g.b[k]];y[g.b[k]]+=x[g.a[k]];}
    hi=0; double M=0,s=0,t=0; for(int i=0;i<n;i++){hi=max(hi,y[i]/x[i]);M=max(M,y[i]);s+=x[i]*y[i];t+=x[i]*x[i];} hi-=1.5; bool last=hi*1e12<=target-20||hi-(s/t-1.5)<1e-11||it==39999;
    if(last){ for(int i=0;i<n;i++)X[i]=(ll)(x[i]*1125899906842624.)+1; for(int i=0;i<n;i++)Y[i]=0; for(int k=0;k<e;k++){Y[g.a[k]]+=X[g.b[k]];Y[g.b[k]]+=X[g.a[k]];}
      best=0; for(int i=0;i<n;i++){ LL q=(Y[i]*(LL)1000000000000LL+X[i]-1)/X[i]; best=max(best,(ll)q);} return best; }
    for(int i=0;i<n;i++)x[i]=y[i]/M; } return best; }
static vector<vector<P>> L; static void rec(P&p,int left,int mx,int tot){ if(left==0){L[tot].push_back(p);return;} for(int x=min(mx,left);x>=1;x--){p.push_back(x);rec(p,left-x,x,tot);p.pop_back();} }
static double al[400],c,tau; static const double MARGIN=1e-9;
static bool below(const P&p,double x,int R){ x-=MARGIN; // top eigenvalue of the chain with diagonal al[p_j] (al=0 beyond p; R rows, R<0: infinitely many), couplings 1, is <= x
  if(x<=2.0001)return false; double t=R<0?(x-sqrt(x*x-4))/2:0; int k=p.size(); double sg[2]={t,t}; int top=R<0?k:max(R,k);
  for(int j=top;j>=2;j--){ double a=j<=k?al[p[j-1]]:0,d=x-a-sg[j&1]; if(d<=0.01)return false; sg[j&1]=1/d; } return x-al[p[0]]-sg[0]-sg[1]>=0; }
static bool belowinf(const P&p,double x){ x-=MARGIN; double y=x-al[p.back()]; if(y<=2.0001)return false; double t=(y-sqrt(y*y-4))/2; int k=p.size(); double sg[2]={t,t}; // all later rows equal to the last one
  for(int j=k;j>=2;j--){double d=x-al[p[j-1]]-sg[j&1]; if(d<=0.01)return false; sg[j&1]=1/d;} return x-al[p[0]]-sg[0]-sg[1]>=0; }
static vector<P> Q; static void rec2(P&p,int s){ if(!below(p,tau+c*(s+1),-1))Q.push_back(p); if(tau+c*(s+2)>=4+MARGIN)return; if(belowinf(p,tau+c*(s+1)))return; for(int x=p.back();x>=1;x--){p.push_back(x);rec2(p,s+x);p.pop_back();} }
int main(int ac,char**av){ Gr g; if(ac<2)return 1;
  if(av[1][0]=='G'){ int E=atoi(av[2]); L.resize(E+1); for(int s=0;s<=E;s++){P p;rec(p,s,s,s);} long cnt=0; ll run=0;
    for(int e=1;e<=E;e++){ ll b=run; for(int s=0;2*s<=e;s++)for(const P&m:L[s])for(const P&n:L[e-s]){ build(m,n,g); b=max(b,certified(g,b)); cnt++; } run=b; printf("%d %lld\n",e,b); fflush(stdout); }
    printf("RESULT table G: %ld bond sets, every bound certified in integers OK\n",cnt); return 0; }
  for(int m=1;m<400;m++)al[m]=2*cos(acos(-1.)/(m+2)); al[0]=0; ll c12,t12; int lines=0; const int emin=41;
  while(scanf("%lld %lld",&c12,&t12)==2){ c=c12*1e-12;tau=t12*1e-12; Q.clear(); for(int x=1;tau+c*(x+1)<4+MARGIN;x++){ if(x>=390){puts("STOP al");return 3;} P p{x};rec2(p,x);}
    vector<int> sz(Q.size()),o(Q.size()); for(size_t i=0;i<Q.size();i++){int s=0;for(int x:Q[i])s+=x;sz[i]=s;o[i]=i;} stable_sort(o.begin(),o.end(),[&](int a,int b){return sz[a]<sz[b];}); long tested=0,above=0; ll best=t12;
    for(size_t a=0;a<o.size();a++){ const P&m=Q[o[a]]; if(below(m,tau+2*c*sz[o[a]],-1))continue;
      for(size_t b=a;b<o.size();b++){ const P&n=Q[o[b]]; int e=sz[o[a]]+sz[o[b]]; if(t12+(LL)c12*e>=(LL)4000000000000LL)break; if(e<emin||(int)m.size()>n[0]+1||(int)n.size()>m[0]+1)continue;
        double x=tau+c*e; if(below(m,x,n[0]+1)||below(n,x,m[0]+1))continue; tested++; build(m,n,g); ll thr=best+c12*e,l=certified(g,thr); if(l>thr){above++;best=l-c12*e;} } }
    struct rusage ru; getrusage(RUSAGE_SELF,&ru); double mb=ru.ru_maxrss/(
#ifdef __APPLE__
      1048576.0
#else
      1024.0
#endif
      ); printf("%lld %lld partitions %zu tested %ld raised %ld memory %.0f MB\n",c12,best,Q.size(),tested,above,mb); fflush(stdout); lines++; if(mb>900){puts("STOP memory");return 3;} }
  printf("RESULT table T: %d lines OK\n",lines); }
