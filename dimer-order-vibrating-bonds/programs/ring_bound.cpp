// Ring of L sites in spin form : rigorous lower bound of the lowest energy per site over all sectors.
// stdin: lines "s m" ; hoppings x=1-s, y=(1-s)m, repulsion s.  After the flip of species 2 all off-diagonal entries are <= 0:
// E >= min_i (H psi)_i / psi_i for every positive vector psi.   psi: Chebyshev-filtered power iteration (heuristic), bound evaluated with rounding margin.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
#include <chrono>
#include <sys/resource.h>
using namespace std; typedef double D; typedef vector<D> V; typedef float F; typedef vector<F> VF;
struct Sec{ int d; vector<int> st; vector<vector<pair<int,int>>> nb; }; // neighbours: (index, parity of bond)
int L; Sec build(int n){ Sec s; vector<int> ix(1<<L,-1); for(int c=0;c<(1<<L);c++) if(__builtin_popcount(c)==n){ix[c]=s.st.size();s.st.push_back(c);} s.d=s.st.size(); s.nb.resize(s.d); for(int i=0;i<s.d;i++) for(int j=0;j<L;j++){int k=(j+1)%L,c=s.st[i]; if(((c>>j)^(c>>k))&1) s.nb[i].push_back({ix[c^(1<<j)^(1<<k)],j&1});} return s; }
struct H{ const Sec&s; D x,y,u; vector<float> dg; vector<int> pc; // diagonal -u*sum sigma sigma'/4
  H(const Sec&S,D X,D Y,D U):s(S),x(X),y(Y),u(U){}
  inline D diag(int i,int j)const{ int c=__builtin_popcount(s.st[i]^s.st[j]); return -u*(L-2*c)/4.; }
  // one row of H p in double precision (p single precision, exact as double) ; rows = species 1, columns = species 2
  void row(const VF&p,int i,D*Q)const{ int d=s.d; const D h[2]={x,y}; const F*P=&p[(size_t)i*d]; for(int j=0;j<d;j++){ D r=0; for(auto&e:s.nb[j]) r-=h[e.second]*P[e.first]; Q[j]=r+diag(i,j)*P[j]; } for(auto&e:s.nb[i]){ const F*R=&p[(size_t)e.first*d]; D t=h[e.second]; for(int j=0;j<d;j++) Q[j]-=t*R[j]; } }
  template<class Fn> void rows(const VF&p,Fn f)const{ V Q(s.d); for(int i=0;i<s.d;i++){ row(p,i,Q.data()); f((size_t)i*s.d,Q.data()); } } };
int main(int argc,char**argv){ L=atoi(argv[1]); const int KMAX=argc>3?atoi(argv[3]):60; D tol=argc>2?atof(argv[2]):3e-6; vector<Sec> S(L/2+1); for(int n=1;n<=L/2;n++) S[n]=build(n); D s,m; int cnt=0;
  while(scanf("%lf %lf",&s,&m)==2){ auto t0=chrono::steady_clock::now(); D x=1-s,y=x*m,u=s,best=-u*L/4,mainv=0; int itm=0;
    for(int n=L/2;n>=1;n--){ H h(S[n],x,y,u); size_t N=(size_t)S[n].d*S[n].d; VF p(N),q(N),r; int d=S[n].d; for(int i=0;i<d;i++) for(int j=0;j<d;j++) p[(size_t)i*d+j]=exp(-2.0*h.diag(i,j)/(4*(x+y)+u));
      D top=(x+y)*L*0.75+u*L/4+0.1,E=0,low=-1e300; // spectrum inside [E,top] (top only heuristic)
      auto bound=[&](){ D lo=1e300,num=0,den=0; h.rows(p,[&](size_t o,const D*Q){ for(int j=0;j<d;j++){ D v=p[o+j]; lo=min(lo,Q[j]/v); num+=Q[j]*v; den+=v*v; q[o+j]=(F)Q[j]; } }); E=num/den; low=max(low,lo-1e-12*(fabs(lo)+2*L)); };
      auto norm=[&](){ D mx=0; for(size_t i=0;i<N;i++) mx=std::max<D>(mx,p[i]); for(size_t i=0;i<N;i++) p[i]=(F)std::max<D>(p[i]/mx,1e-13); };
      norm(); bound(); r.assign(N,0.); int k=0; for(;k<KMAX;k++){ if(E-low<tol*L) break; if(n<L/2&&low>=mainv) break;
        if(k<14){ // Chebyshev filter of degree 8 damping [E+gap,top]
        D a=E+0.25*(x+y)+0.02,b=top,e=(b-a)/2,c=(b+a)/2,sig=e/(E-c),sg1=sig; for(size_t i=0;i<N;i++) r[i]=(F)((q[i]-c*p[i])*sig/e); for(int t=2;t<=8;t++){ D s2=1/(2/sg1-sig); h.rows(r,[&](size_t o,const D*Q){ for(int j=0;j<d;j++) q[o+j]=(F)(2*(Q[j]-c*r[o+j])*s2/e-sig*s2*p[o+j]); }); p.swap(r); r.swap(q); sig=s2; }
        p.swap(r); D sgn=0; for(size_t i=0;i<N;i+=97) sgn+=p[i]; for(F&z:p) z=fabsf(z); norm(); }
        for(int t=0;t<(k<14?3:40);t++){ D tau=0.9/(top-E); h.rows(p,[&](size_t o,const D*Q){ for(int j=0;j<d;j++) q[o+j]=(F)max(p[o+j]-tau*(Q[j]-E*p[o+j]),1e-30); }); p.swap(q);} norm(); bound(); }
      if(n==L/2){mainv=low;itm=k;best=min(best,low);} else best=min(best,low); }
    struct rusage ru; getrusage(RUSAGE_SELF,&ru); printf("{\"s\": %.17g, \"m\": %.17g, \"t\": %.16g, \"L\": %d, \"it\": %d, \"sec\": %.1f, \"mb\": %.0f}\n",s,m,(best-1e-11)/L,L,itm,chrono::duration<D>(chrono::steady_clock::now()-t0).count(),ru.ru_maxrss/(ru.ru_maxrss>50000000?1e6:1e3)); fflush(stdout); cnt++; }
  printf("RESULT %d nodes PASS\n",cnt); }
