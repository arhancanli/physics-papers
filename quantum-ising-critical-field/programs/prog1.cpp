// Program 1. Free cluster C of the quantum Ising model H = - sum_{bonds} Z_i Z_j - g sum_i X_i, g = G/D rational.
// Componentwise certificate (Section 6 of the paper), X basis. Trial vectors are found in floating point;
// everything that is CHECKED is checked in exact integers (64 and 128 bit). Compile with overflow trapping, see verify_all.sh.
// Input, one case per line: name d n (n points, d coordinates each) G D z w np (np pairs)      [w = -1: no flow]
// Output: exact integers ("FACT1 name key value ..."), read by bounds1.py, which does the rest in rational arithmetic.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>
#include <thread>
#include <algorithm>
using namespace std;
typedef uint32_t u32; typedef int64_t I; typedef __int128 J;
const int S=48, T=36, SW=24;           // scales: vectors 2^-48, energy 1/(D 2^36), weights 2^-24
int n,nb; u32 N,B; I G,Dn,Eint,DT; vector<u32> M; vector<int> nout;
// a state is the set s of sites with X=-1; sites 1..n-1 are the bits of t, site 0 follows from the parity par of |s|
static inline int bit0(u32 t,int par){return (__builtin_popcount(t)+par)&1;}
static inline int size(u32 t,int par){return __builtin_popcount(t)+bit0(t,par);}
static inline int has(u32 t,int par,int x){return x?(t>>(x-1))&1:bit0(t,par);}
static inline u32 flip(u32 t,int x){return x?t^(1u<<(x-1)):t;}
template<class A,class V> static void nbsum(const V*x,u32 b,A*a){ // a[l] = sum over bonds m of x[(b+l)^m]
  for(u32 l=0;l<B;l++)a[l]=0;
  for(u32 m:M){u32 lo=m&(B-1); const V*q=x+((b^m)&~(B-1)); for(u32 l=0;l<B;l++)a[l]+=q[l^lo];}}
template<class Fn> static void blocks(Fn fn){ // fn(thread,blockstart); two threads
  int P=N>65536?2:1; vector<thread> th; auto run=[&](int k){for(uint64_t b=(uint64_t)N/B*k/P*B,e=(uint64_t)N/B*(k+1)/P*B;b<e;b+=B)fn(k,(u32)b);};
  for(int k=1;k<P;k++)th.emplace_back(run,k); run(0); for(auto&t:th)t.join();}
string str(J v){ if(v==0)return "0"; bool m=v<0; string s; while(v!=0){int r=(int)(v%10);s+=char('0'+(r<0?-r:r));v/=10;} if(m)s+='-'; reverse(s.begin(),s.end()); return s;}
// ---------- floating-point solver (its result is not trusted) ----------
typedef vector<float> VF;
void cg(int par,VF&x,VF&r,VF&p,VF&q,double tol,int itmax){ // (H_par - E) x = r approximately; r destroyed; par=0: empty set removed
  double E=(double)Eint/(double)DT; vector<float> dg(n+1); for(int k=0;k<=n;k++)dg[k]=float(-(double)G/Dn*(n-2*k)-E); if(!par)dg[0]=1;
  double s1[2],s2[2]; auto zero=[&]{s1[0]=s1[1]=s2[0]=s2[1]=0;}; zero();
  blocks([&](int k,u32 b){for(u32 t=b;t<b+B;t++){x[t]=0;if(!par&&!t)r[t]=0;p[t]=r[t]/dg[size(t,par)];s1[k]+=(double)r[t]*p[t];}}); double rz=s1[0]+s1[1],rz0=rz;
  for(int it=0;it<itmax&&rz>tol*tol*rz0&&rz>0;it++){ zero();
    blocks([&](int k,u32 b){float a[1024];nbsum(p.data(),b,a);for(u32 l=0;l<B;l++){u32 t=b+l;q[t]=(!par&&!t)?0:dg[size(t,par)]*p[t]-a[l];s1[k]+=(double)p[t]*q[t];}});
    float al=float(rz/(s1[0]+s1[1])); zero();
    blocks([&](int k,u32 b){for(u32 t=b;t<b+B;t++){x[t]+=al*p[t];r[t]-=al*q[t];s2[k]+=(double)r[t]*r[t]/dg[size(t,par)];}});
    double r2=s2[0]+s2[1]; float be=float(r2/rz); rz=r2;
    blocks([&](int,u32 b){for(u32 t=b;t<b+B;t++)p[t]=((!par&&!t)?0:r[t]/dg[size(t,par)])+be*p[t];}); } }
// ---------- exact integer part ----------
struct Res{J R=0,s1=0,s2=0;I mx=0,mn=INT64_MAX;};
// residual of (H_par - E) v = rhs, in units 1/(D 2^T 2^S); the coupling to the empty set (value 2^S at t=0) is inside the sum
Res residual(int par,const vector<I>&v,const vector<I>*rhs_from,VF*out){
  vector<I> c(n+1); for(int k=0;k<=n;k++)c[k]=-G*(n-2*k)*((I)1<<T)-Eint; Res A[2]; double sc=1/((double)DT*(double)((I)1<<S));
  blocks([&](int k,u32 b){I a[1024];nbsum(v.data(),b,a);Res&Z=A[k];for(u32 l=0;l<B;l++){u32 t=b+l;I bb=0;if(rhs_from)for(int i=0;i<n;i++)if(nout[i])bb+=nout[i]*(*rhs_from)[flip(t,i)];
    Z.s1+=v[t];Z.s2+=(J)v[t]*v[t];Z.mx=max(Z.mx,v[t]);Z.mn=min(Z.mn,v[t]); if(!par&&!t){if(out)(*out)[t]=0;continue;}
    J q=(J)c[size(t,par)]*v[t]-(J)DT*(a[l]+bb); if(out)(*out)[t]=float(-(double)q*sc); J u=q<0?-q:q; if(u>Z.R)Z.R=u;}});
  A[0].R=max(A[0].R,A[1].R);A[0].s1+=A[1].s1;A[0].s2+=A[1].s2;A[0].mx=max(A[0].mx,A[1].mx);A[0].mn=min(A[0].mn,A[1].mn);return A[0];}
J energyrow(const vector<I>&v){J s=0;for(u32 m:M)s+=v[m];return -(J)G*n*((I)1<<S)-(J)Dn*s;} // D 2^S (H phi)(empty set)
// weight w: solve (H_par - E) w = 1 in floating point, round to integers; exact q = min ((H_par-E) w), W = max w, m = min w
void weight(int par,VF&d,VF&r,VF&p,VF&q,vector<int32_t>&w,J&qmin,I&W,I&m,int spoil){
  for(auto&t:r)t=1; cg(par,d,r,p,q,1e-4,400); for(u32 t=0;t<N;t++)w[t]=(int32_t)lrintf(d[t]*(1<<SW)); if(!par)w[0]=0; if(spoil==2)w[N/3+1]=-w[N/3+1];
  vector<I> c(n+1); for(int k=0;k<=n;k++)c[k]=-G*(n-2*k)*((I)1<<T)-Eint; J Q[2]={(J)1<<120,(J)1<<120}; I mm[2]={INT64_MAX,INT64_MAX},WW[2]={0,0};
  blocks([&](int k,u32 b){I a[1024];nbsum(w.data(),b,a);for(u32 l=0;l<B;l++){u32 t=b+l;if(!par&&!t)continue;J v=(J)c[size(t,par)]*w[t]-(J)DT*a[l];if(v<Q[k])Q[k]=v;mm[k]=min(mm[k],(I)w[t]);WW[k]=max(WW[k],(I)w[t]);}});
  qmin=min(Q[0],Q[1]);W=max(WW[0],WW[1]);m=min(mm[0],mm[1]);}
int main(int argc,char**argv){ int spoil=argc>1?atoi(argv[1]):0; // 1: one entry of the trial vector altered; 2: one weight made negative; 3: one bond left out of the matrix
 char nm[64]; int d; while(scanf("%63s %d %d",nm,&d,&n)==3){
  vector<vector<int>> P(n,vector<int>(d)); for(auto&p:P)for(int&c:p)if(scanf("%d",&c)!=1)return 1; int z,w,np; long long gg,dd; if(scanf("%lld %lld %d %d %d",&gg,&dd,&z,&w,&np)!=5)return 1; G=gg;Dn=dd;
  vector<pair<int,int>> pr(np); for(auto&q:pr)if(scanf("%d %d",&q.first,&q.second)!=2)return 1;
  M.clear();nout.assign(n,2*d); for(int i=0;i<n;i++)for(int j=0;j<i;j++){int s=0;for(int k=0;k<d;k++)s+=abs(P[i][k]-P[j][k]);if(s==1){M.push_back(((1u<<i)|(1u<<j))>>1);nout[i]--;nout[j]--;}}
  nb=M.size(); N=1u<<(n-1);B=min<u32>(1024,N);DT=Dn<<T; if(spoil==3)M.pop_back(); int NO=0; for(int i=0;i<n;i++)NO+=nout[i];
  Eint=(I)llround((-(double)G/Dn*n-nb/(4.*G/Dn)*1.05)*(double)DT); vector<I> phi(N,0); phi[0]=(I)1<<S; VF r(N),p(N),q(N),x(N); Res A;
  for(int k=0;k<16;k++){A=residual(0,phi,nullptr,&r);double fe=(double)energyrow(phi)/((double)Dn*pow(2,S))-(double)Eint/(double)DT,R=(double)A.R/((double)DT*pow(2,S));
    if(k>2&&R<1.5e-12&&fabs(fe)<2e-12)break; if(k==15)break; // the exact check below decides
    cg(0,x,r,p,q,k<3?1e-3:1e-5,300); blocks([&](int,u32 b){for(u32 t=b;t<b+B;t++)if(t)phi[t]=max((I)0,phi[t]+(I)llround((double)x[t]*(double)((I)1<<S)));});
    A=residual(0,phi,nullptr,nullptr); fe=(double)energyrow(phi)/((double)Dn*pow(2,S))-(double)Eint/(double)DT; Eint+=(I)llround(fe/((double)A.s2*pow(2,-2*S))*(double)DT);}
  if(spoil==1)phi[N/5+1]+=(I)1<<(S-8);
  A=residual(0,phi,nullptr,nullptr); vector<int32_t> wt(N); J q0;I W0,m0; weight(0,x,r,p,q,wt,q0,W0,m0,spoil);
  printf("FACT1 %s n %d nb %d N %u G %lld D %lld S %d T %d SW %d E %lld R %s F %s l1 %s phimax %lld phimin %lld S2 %s q %s W %lld wmin %lld",nm,n,nb,N,(long long)G,(long long)Dn,S,T,SW,(long long)Eint,str(A.R).c_str(),str(energyrow(phi)).c_str(),str(A.s1).c_str(),(long long)A.mx,(long long)A.mn,str(A.s2).c_str(),str(q0).c_str(),(long long)W0,(long long)m0);
  {J a[2]={0,0};blocks([&](int k,u32 b){for(u32 t=b;t<b+B;t++)if(has(t,0,z))a[k]+=(J)phi[t]*phi[t];});printf(" Sz %s",str(a[0]+a[1]).c_str());}
  for(auto&e:pr){J a[2]={0,0};blocks([&](int k,u32 b){for(u32 t=b;t<b+B;t++)a[k]+=(J)phi[t]*phi[flip(flip(t,e.first),e.second)];});printf(" G%d_%d %s",e.first,e.second,str(a[0]+a[1]).c_str());}
  if(w>=0){ weight(1,x,r,p,q,wt,q0,W0,m0,0); vector<I> xi(N,0); Res Z;
    for(int k=0;k<10;k++){Z=residual(1,xi,&phi,&r);if((double)Z.R/((double)DT*pow(2,S))<4e-12)break;cg(1,x,r,p,q,1e-5,400);blocks([&](int,u32 b){for(u32 t=b;t<b+B;t++)xi[t]=max((I)0,xi[t]+(I)llround((double)x[t]*(double)((I)1<<S)));});}
    Z=residual(1,xi,&phi,nullptr); J a0[2]={0,0},a1[2]={0,0},a2[2]={0,0}; blocks([&](int k,u32 b){for(u32 t=b;t<b+B;t++){J y=(J)phi[flip(t,z)]*xi[t];a0[k]+=y;if(!has(t,1,w))a1[k]+=y;if(!has(t,0,w))a2[k]+=(J)phi[t]*phi[t];}});
    printf(" NO %d q1 %s W1 %lld wmin1 %lld R1 %s ximax %lld ximin %lld xl1 %s T0 %s T1 %s S2w %s",NO,str(q0).c_str(),(long long)W0,(long long)m0,str(Z.R).c_str(),(long long)Z.mx,(long long)Z.mn,str(Z.s1).c_str(),str(a0[0]+a0[1]).c_str(),str(a1[0]+a1[1]).c_str(),str(a2[0]+a2[1]).c_str());}
  printf("\n"); fflush(stdout);} }
