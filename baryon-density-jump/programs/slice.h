// The signed slice operator (transfer matrix in time) of SU(3) lattice gauge theory at beta = 0 with one staggered field, on any space graph with at most 8 sites.
// Built from the Grassmann integral of one time slice (not from loop enumeration). Site content during a slice:
// 0..3 = meson degree, 4 = B, 5 = Bbar, 6 = Bbar B. Gauge of the phases: eta_0 = parity of the site, eta_i time independent.
#include <vector>
#include <cmath>
using namespace std;
struct Bond{int a,b;double eta;};
static int V; static vector<Bond> B; static vector<double> et; static double M,nrm; static vector<long> pw; static vector<int> par7; static vector<double> F,G;
static const double al[4]={1,1./3,1./12,1./36}, fa[4]={1,1,2,6};
extern "C" void setup(int v,int nb,const int*a,const int*b,const double*eta,const double*eta0,double m,double norm){
  V=v;M=m;nrm=norm;B.clear();for(int i=0;i<nb;i++)B.push_back({a[i],b[i],eta[i]});et.assign(eta0,eta0+v);
  pw.assign(V+1,1);for(int i=0;i<V;i++)pw[i+1]=7*pw[i]; F.assign(pw[V],0);G.assign(7,0);
  par7.assign(pw[V>1?V-1:1],0);for(size_t i=0;i<par7.size();i++){size_t j=i;int p=0;while(j){int c=j%7;p^=(c==4||c==5);j/=7;}par7[i]=p;} }
static inline int odd(int c){return c==4||c==5;}
// multiply by Bbar_p B_q ; local contents cp,cq ; returns sign (0 if none)
static int hop(int cp,int cq,int&np,int&nq){int s=1; if(cq==0)nq=4; else if(cq==5){nq=6;s=-s;} else return 0; if(cp==0)np=5; else if(cp==4)np=6; else return 0; return s;}
extern "C" void apply(){ // F <- slice operator F
  for(auto&bd:B){ int x=min(bd.a,bd.b),y=max(bd.a,bd.b); struct Tr{int f,t;double w;}; vector<Tr> T[2];
    for(int pm=0;pm<2;pm++)for(int cx=0;cx<7;cx++)for(int cy=0;cy<7;cy++){
      if(cx<4&&cy<4)for(int k=1;k<=3;k++)if(cx+k<4&&cy+k<4)T[pm].push_back({cx+7*cy,cx+k+7*(cy+k),al[k]});
      for(int o=0;o<2;o++){ // o=0: + eta Bbar_a B_b ; o=1: - eta Bbar_b B_a
        int p=o?bd.b:bd.a,q=o?bd.a:bd.b; int cp=p==x?cx:cy,cq=q==x?cx:cy,np,nq; int s=hop(cp,cq,np,nq); if(!s)continue;
        // B_q first: passes odd contents on sites below q ; then Bbar_p passes those below p. Sites below x cancel.
        int e=0; if(q==y)e+=odd(cx)+pm; if(p==y)e+=odd(nq)+pm; if(e&1)s=-s;
        int nx=p==x?np:nq,ny=p==x?nq:np; T[pm].push_back({cx+7*cy,nx+7*ny,s*(o?-1.:1.)*bd.eta}); } }
    long px=pw[x],py=pw[y],nm=pw[y-x-1]; double L[49],N[49];
    for(long hi=0;hi<pw[V-1-y];hi++)for(long m=0;m<nm;m++){auto&t=T[par7[m]];for(long lo=0;lo<px;lo++){ double*f=&F[hi*pw[y+1]+m*pw[x+1]+lo]; double sm=0;
      for(int i=0;i<49;i++){L[i]=f[(i%7)*px+(i/7)*py];N[i]=L[i];sm+=fabs(L[i]);} if(sm==0)continue; for(auto&r:t)N[r.t]+=r.w*L[r.f]; for(int i=0;i<49;i++)f[(i%7)*px+(i/7)*py]=N[i];}}
  }
  double O[7][7]={{0}}; for(int d=0;d<4;d++)for(int k=0;k+d<4;k++)O[k][d]=6/fa[3-d-k]*pow(M,3-d-k)*al[k]/nrm; O[0][6]=1/nrm;
  for(int x=0;x<V;x++){O[4][4]=-et[x]/nrm;O[5][5]=et[x]/nrm; long px=pw[x]; for(long hi=0;hi<pw[V-1-x];hi++)for(long lo=0;lo<px;lo++){double*f=&F[hi*pw[x+1]+lo];double g[7]; for(int i=0;i<7;i++){g[i]=0;for(int j=0;j<7;j++)g[i]+=O[i][j]*f[j*px];} for(int i=0;i<7;i++)f[i*px]=g[i];}}
}
extern "C" void act(long n,const long*idx,const double*in,double*out){ fill(F.begin(),F.end(),0.); for(long i=0;i<n;i++)F[idx[i]]=in[i]; apply(); for(long i=0;i<n;i++)out[i]=F[idx[i]]; }
extern "C" double leak(long n,const long*idx){double s=0,t=0;for(double v:F)s+=v*v;for(long i=0;i<n;i++)t+=F[idx[i]]*F[idx[i]];return s-t;}
