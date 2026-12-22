// Upper bound, program C: single precision (32-bit floating point), used only as a confirmation of program A for N = 31.
// usage: upper_c GATEFILE TOLERANCE MAXSTEPS THREADS. Two-sided bounds min (Tx)/x <= growth <= max (Tx)/x in the sector with N/2 arrows up.
// All numbers are non-negative and are only added or scaled by powers of two; the factor (1+2^-24)^(number of gates) is added for the rounding.
// Not tested: that no entry falls below 2^-126, where single precision becomes less accurate. So the output is a confirmation, not a certificate.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <thread>
#include <atomic>
#include <algorithm>
using namespace std; typedef unsigned long long u64; typedef unsigned u32;
int N,Lb,Hb,K,NT=4; vector<u64> off; vector<u32> rl; vector<vector<u32>> lolist;
template<class F> void par(u64 n,F f){ atomic<u64> nx{0}; u64 ch=max<u64>(1,n/(NT*16)); vector<thread> t; for(int i=0;i<NT;i++)t.emplace_back([&]{for(;;){u64 a=nx.fetch_add(ch); if(a>=n)break; f(a,min(n,a+ch));}}); for(auto&x:t)x.join(); }
int main(int c,char**v){ // cyl gatefile tol maxit threads
  FILE*f=fopen(v[1],"r"); double tol=atof(v[2]); int maxit=atoi(v[3]); if(c>4)NT=atoi(v[4]);
  char lat; int h1,h2,h3,M,ns,ng; if(fscanf(f," %c %d %d %d %d %d %d %d",&lat,&h1,&h2,&h3,&N,&M,&ns,&ng)!=8)return 1;
  vector<int> ga(ng),gb(ng),perm(N); for(int i=0;i<ng;i++)if(fscanf(f,"%d %d",&ga[i],&gb[i])!=2)return 1; for(auto&x:perm)if(fscanf(f,"%d",&x)!=1)return 1;
  K=N/2; Lb=N/2; Hb=N-Lb; u64 HS=1ull<<Hb,LS=1ull<<Lb; lolist.assign(Lb+1,{}); rl.assign(LS,0); for(u64 s=0;s<LS;s++){int p=__builtin_popcountll(s); rl[s]=lolist[p].size(); lolist[p].push_back(s);} 
  off.assign(HS+1,0); u64 D=0; for(u64 h=0;h<HS;h++){off[h]=D; int p=K-__builtin_popcountll(h); if(p>=0&&p<=Lb)D+=lolist[p].size();} off[HS]=D;
  vector<float> x(D,1.0f),y; fprintf(stderr,"N=%d dim=%llu\n",N,D);
  // per-gate low tables
  auto gate=[&](int a,int b){ if(a<b)swap(a,b); // a>b
    if(b>=Lb){ u64 A=1ull<<(a-Lb),B=1ull<<(b-Lb); par(HS,[&](u64 s,u64 e){for(u64 h=s;h<e;h++)if((h&A)&&!(h&B)){u64 g=h^A^B; u64 n=off[h+1]-off[h]; float*p=&x[off[h]],*q=&x[off[g]]; for(u64 i=0;i<n;i++){float t=p[i]+q[i];p[i]=t;q[i]=t;}}}); }
    else if(a<Lb){ u32 A=1u<<a,B=1u<<b; vector<vector<pair<u32,u32>>> T(Lb+1); for(int p=0;p<=Lb;p++)for(u32 s:lolist[p])if((s&A)&&!(s&B))T[p].push_back({rl[s],rl[s^A^B]});
      par(HS,[&](u64 s,u64 e){for(u64 h=s;h<e;h++){int p=K-__builtin_popcountll(h); if(p<0||p>Lb)continue; float*q=&x[off[h]]; for(auto&t:T[p]){float z=q[t.first]+q[t.second]; q[t.first]=z;q[t.second]=z;}}}); }
    else { u64 A=1ull<<(a-Lb); u32 B=1u<<b; vector<vector<pair<u32,u32>>> T(Lb+1); for(int p=0;p<Lb;p++)for(u32 s:lolist[p])if(!(s&B))T[p].push_back({rl[s],rl[s|B]}); // h has A set, lo popcount p, B clear
      par(HS,[&](u64 s,u64 e){for(u64 h=s;h<e;h++)if(h&A){int p=K-__builtin_popcountll(h); if(p<0||p>=Lb)continue; float*q=&x[off[h]],*r=&x[off[h^A]]; for(auto&t:T[p]){float z=q[t.first]+r[t.second]; q[t.first]=z;r[t.second]=z;}}}); } };
  // permutation tables: state s at time 0 has bit e; at time M edge e sits in slot perm[e]
  vector<u64> P0(1<<16,0),P1(1<<16,0),P2(1<<16,0); for(int s=0;s<65536;s++)for(int i=0;i<16;i++)if(s>>i&1){ if(i<N)P0[s]|=1ull<<perm[i]; if(i+16<N)P1[s]|=1ull<<perm[i+16]; if(i+32<N)P2[s]|=1ull<<perm[i+32]; }
  double best=1e9,bestlo=0; double lg=0; 
  auto norm=[&]{ vector<float> m(100000,0.f); atomic<int> id{0}; par(D,[&](u64 a,u64 b){float q=0;for(u64 i=a;i<b;i++)q=max(q,x[i]); m[id++]=q;}); float q=0; for(float z:m)q=max(q,z);
    if(!(q>0&&q<1e37f)){fprintf(stderr,"overflow\n");exit(3);} float c=ldexpf(1.f,-ilogbf(q)); par(D,[&](u64 a,u64 b){for(u64 i=a;i<b;i++)x[i]*=c;}); };
  for(int it=1;it<=maxit;it++){ norm(); bool chk=(it%2==0||it==maxit); if(chk)y=x; double sc=1; int gi=0; int se=0;
    for(int g=0;g<ng;g++){ gate(ga[g],gb[g]); if((g+1)%(16*ns)==0){ int e=-(int)floor(16*ns*0.41*1.4427); se+=e; float m=ldexpf(1.f,e); par(D,[&](u64 a,u64 b){for(u64 i=a;i<b;i++)x[i]*=m;}); } }
    // new vector in permuted order; compare; and to iterate relabel gates instead of data: apply perm to the data
    { double lo=1e300,hi=0; vector<double> L(4096,1e300),H(4096,0); atomic<int> id{0}; vector<float> z; if(!chk){z.resize(D);} 
      float*dst=chk?nullptr:z.data(); vector<float> w; if(chk){w.resize(0);} 
      if(chk){ par(HS,[&](u64 a,u64 b){int me=id++; double l=1e300,m=0; for(u64 h=a;h<b;h++){int p=K-__builtin_popcountll(h); if(p<0||p>Lb)continue; u64 o=off[h]; const auto&Lp=lolist[p]; for(size_t i=0;i<Lp.size();i++){u64 s=(h<<Lb)|Lp[i]; u64 t=P0[s&65535]|P1[(s>>16)&65535]|P2[s>>32]; float nv=x[off[t>>Lb]+rl[t&(LS-1)]]; double r=(double)nv/y[o+i]; if(!(r>0&&r<1e300)){fprintf(stderr,"bad ratio\n");exit(4);} if(r<l)l=r; if(r>m)m=r; y[o+i]=nv;}} L[me]=l;H[me]=m;}); x.swap(y);
        for(double q:L)lo=min(lo,q); for(double q:H)hi=max(hi,q); double e=ng*ldexp(1.0,-24)*1.01; // rounding
        double U=(log(hi)-se*log(2.0)+e)/(M*ns),Lw=(log(lo)-se*log(2.0)-e)/(M*ns); best=min(best,U); bestlo=max(bestlo,Lw);
        printf("%c %d,%d,%d N=%d it=%d  growth per site: %.9f <= g <= %.9f\n",lat,h1,h2,h3,N,it,exp(bestlo),exp(best)); fflush(stdout); if(best-bestlo<tol)break; }
      else { par(HS,[&](u64 a,u64 b){for(u64 h=a;h<b;h++){int p=K-__builtin_popcountll(h); if(p<0||p>Lb)continue; u64 o=off[h]; const auto&Lp=lolist[p]; for(size_t i=0;i<Lp.size();i++){u64 s=(h<<Lb)|Lp[i]; u64 t=P0[s&65535]|P1[(s>>16)&65535]|P2[s>>32]; dst[o+i]=x[off[t>>Lb]+rl[t&(LS-1)]];}}}); x.swap(z); } }
  } }
