// PROGRAM 2. Every decisive inequality is an exact integer inequality; floating point only proposes (inverse, eigenvectors, Cholesky factor).
// usage: cert2 NAME w1 w2 (units 1e-4) Rlow Rup rangecheck(0/1) cover(0/1); eta = sum c_G e^{iGx}/10000 (integers c_G). Environment variables:
//   COEF = coefficient file to compare with; TILES = output file for the list of cubes found by division;
//   LIST, FIRST, COUNT: check the cubes FIRST,...,FIRST+COUNT-1 (from 0) of the file LIST instead, without division; LIST=cube: the one cube CUBE="x y z h" (units 1/1024)
#include <cstdio>
#include <string>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <map>
#include <array>
#include <algorithm>
#include <ctime>
#include <cstring>
#include <cstdint>
using namespace std; typedef __int128 I; typedef long long ll; typedef array<int,3> V3; typedef vector<double> vd;
extern "C"{ void dpotrf_(const char*,const int*,double*,const int*,int*); void dpotri_(const char*,const int*,double*,const int*,int*);
void dsyevr_(const char*,const char*,const char*,const int*,double*,const int*,const double*,const double*,const int*,const int*,const double*,int*,double*,double*,const int*,int*,double*,const int*,int*,const int*,int*);}
map<V3,ll> C; int EMAXN,EMAXD=100; ll W1,W2; double Rl,Ru; const ll KS=1024; // k integer/1024
static void build(const vector<pair<V3,ll>>&s){ for(auto&t:s){ vector<V3> st{t.first}; C[t.first]=t.second; while(!st.empty()){V3 g=st.back();st.pop_back(); ll v=C[g];
  V3 im[4]={{g[1],g[0],g[2]},{g[1],g[2],g[0]},{-g[0],-g[1],g[2]},{-g[0],-g[1],-g[2]}}; for(int i=0;i<4;i++){ int d=g[0]+g[1]+g[2]-im[i][0]-im[i][1]-im[i][2]; ll w=v; if(i<3){ if(d%4){puts("bad");exit(1);} if((d/4)%2) w=-w; }
  auto f=C.find(im[i]); if(f==C.end()){C[im[i]]=w; st.push_back(im[i]);} else if(f->second!=w){printf("inconsistent star\n");exit(1);} } } } }
// ---- range of eta: cubes in x in [0,2pi]x[0,2pi]x[0,pi] (translations (pi,pi,0).. cover the rest), first order term exact gradient at the centre, second order global
static bool range(){ vector<V3> g; vector<double> c; double M2=0; for(auto&t:C){ if(t.first<V3{0,0,0}) continue; double m=t.first==V3{0,0,0}?1:2; g.push_back(t.first); c.push_back(m*t.second/1e4);
   M2+=fabs(c.back())*(double)(t.first[0]*t.first[0]+t.first[1]*t.first[1]+t.first[2]*t.first[2]); }
  struct B{double x,y,z,h;}; vector<B> st; int n=16; double H=M_PI/n; for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n/2;k++) st.push_back({(2*i+1)*H,(2*j+1)*H,(2*k+1)*H,H}); ll cnt=0; double lo=9,hi=-9;
  while(!st.empty()){ B b=st.back(); st.pop_back(); cnt++; double cx[3][8],sx[3][8]; double p[3]={b.x,b.y,b.z}; for(int d=0;d<3;d++)for(int m=0;m<8;m++){cx[d][m]=cos(m*p[d]);sx[d][m]=sin(m*p[d]);}
    double f=0,gr[3]={0,0,0}; for(size_t i=0;i<g.size();i++){ double re=1,im=0; for(int d=0;d<3;d++){int a=g[i][d],s=a<0?-1:1;a=abs(a); double r=re*cx[d][a]-im*s*sx[d][a]; im=re*s*sx[d][a]+im*cx[d][a]; re=r;} f+=c[i]*re; for(int d=0;d<3;d++) gr[d]-=c[i]*g[i][d]*im; }
    lo=min(lo,f);hi=max(hi,f); double e=b.h*(fabs(gr[0])+fabs(gr[1])+fabs(gr[2]))+1.5*M2*b.h*b.h+1e-9; if(f*EMAXN<EMAXD||f>1){printf("range fails at %f %f %f eta %f\n",b.x,b.y,b.z,f);return false;}
    if((f-e)*EMAXN<EMAXD*(1+1e-12)||f+e>1-1e-12){ if(b.h<1e-5) return false; double h=b.h/2; for(int s=0;s<8;s++) st.push_back({b.x+(s&1?h:-h),b.y+(s&2?h:-h),b.z+(s&4?h:-h),h}); } }
  printf("range proved: eta sample min %.6f max %.6f cells %lld\n",lo,hi,cnt); return true; }
// ---- majorant of 1/(eta-mu): coefficients scale 2^-36 on |n_i|<=NC (primitive indices n=(g2+g3,g3+g1,g1+g2)/2)
const int NG=60,NC=26,SE=36; int WC=0; vector<ll> Eh; ll deltaE; ll muI; /* mu, scale 2^-36 */ static inline int ix(int a,int b,int c){return ((a+NC)*(2*NC+1)+b+NC)*(2*NC+1)+c+NC;}
static void major(double mu){ muI=(ll)floor(mu*pow(2,SE)); mu=muI/pow(2,SE); int n=NG; vd v(n*n*n,0.); // eta on the grid x=(2pi/n)(j1 a1'+..): G.x = 2pi (n.j)/n
  vector<pair<V3,double>> P; for(auto&t:C){V3 g=t.first; P.push_back({{(g[1]+g[2])/2,(g[2]+g[0])/2,(g[0]+g[1])/2},t.second/1e4}); for(int d=0;d<3;d++)WC=max(WC,abs(P.back().first[d]));}
  vd cs(n); for(int i=0;i<n;i++)cs[i]=cos(2*M_PI*i/n); for(int a=0;a<n;a++)for(int b=0;b<n;b++)for(int c=0;c<n;c++){double f=0; for(auto&p:P){int e=(p.first[0]*a+p.first[1]*b+p.first[2]*c)%n; if(e<0)e+=n; f+=p.second*cs[e];} v[(a*n+b)*n+c]=1/(f-mu);}
  int L=2*NC+1; vector<double> A1r(L*n*n),A1i(L*n*n),A2r(L*L*n),A2i(L*L*n); vd sn(n); for(int i=0;i<n;i++)sn[i]=sin(2*M_PI*i/n); auto md=[&](int x){x%=n;return x<0?x+n:x;};
  for(int p=0;p<L;p++)for(int b=0;b<n;b++)for(int c=0;c<n;c++){double r=0,i=0;for(int a=0;a<n;a++){int e=md((p-NC)*a);r+=v[(a*n+b)*n+c]*cs[e];i-=v[(a*n+b)*n+c]*sn[e];}A1r[(p*n+b)*n+c]=r;A1i[(p*n+b)*n+c]=i;}
  for(int p=0;p<L;p++)for(int q=0;q<L;q++)for(int c=0;c<n;c++){double r=0,i=0;for(int b=0;b<n;b++){int e=md((q-NC)*b);double x=A1r[(p*n+b)*n+c],y=A1i[(p*n+b)*n+c];r+=x*cs[e]+y*sn[e];i+=y*cs[e]-x*sn[e];}A2r[(p*L+q)*n+c]=r;A2i[(p*L+q)*n+c]=i;}
  Eh.assign(L*L*L,0); for(int p=0;p<L;p++)for(int q=0;q<L;q++)for(int s=0;s<L;s++){double r=0;for(int c=0;c<n;c++){int e=md((s-NC)*c);r+=A2r[(p*L+q)*n+c]*cs[e]+A2i[(p*L+q)*n+c]*sn[e];}Eh[(p*L+q)*L+s]=llround(r/n/n/n*pow(2,SE));}
  for(size_t i=0;i<Eh.size();i++){size_t j=Eh.size()-1-i; if(i<j){ll m=(Eh[i]+Eh[j])/2;Eh[i]=Eh[j]=m;}}
  // residual 1 - eps0*(eta-mu), exact, scale 10^4*2^72 ... unit u=1/(10^4*2^36*2^36): eta coefficient c*2^36, mu: muI*10^4
  int LL=2*(NC+WC)+1; vector<I> r((size_t)LL*LL*LL,0); size_t mid=(((size_t)(NC+WC)*LL+NC+WC)*LL+NC+WC); r[mid]=((I)10000)<<72; for(auto&p:P){ I c=((I)llround(p.second*1e4))<<36; if(p.first==V3{0,0,0}) c-=(I)muI*10000;
    for(int a=0;a<L;a++)for(int b=0;b<L;b++)for(int s=0;s<L;s++) r[((size_t)(a+p.first[0]+WC)*LL+b+p.first[1]+WC)*LL+s+p.first[2]+WC]-=c*Eh[(a*L+b)*L+s]; }
  I sum=0; for(auto&x:r) sum+=x<0?-x:x; long double rho=(long double)sum/((long double)10000*powl(2,72))*(1+1e-15L); long double mn=(long double)EMAXD/EMAXN-(long double)mu; deltaE=(ll)ceill(rho/mn*(1+1e-12L)*powl(2,SE))+1; printf("majorant: mu %.6f rho %.3Le delta %.3e\n",mu,rho,deltaE/pow(2,SE)); fflush(stdout); }
struct Tile{ int k[3]; int h; };
static vector<V3> pset(const int*k,double R,int margin,double*rmin){ vector<V3> P; int n=(int)R+3; ll r2=(ll)floor(R*R*KS*KS); for(int a=-n;a<=n;a++)for(int b=-n;b<=n;b++)for(int c=-n;c<=n;c++){ if(((a-b)&1)||((b-c)&1))continue; ll x=a*KS+k[0],y=b*KS+k[1],z=c*KS+k[2]; if(x*x+y*y+z*z<=r2) P.push_back({a,b,c}); } return P; }
static bool psd(vector<I>&M,int n,double c){ // M scale 2^-56, proves M>=0 : M' = floor(M/2^8) (scale 2^-48) minus n units on the diagonal, M' - L L^T diagonally dominant with L integer/2^24
  static vector<double> A; static vector<ll> Mp; A.assign((size_t)n*n,0); Mp.assign((size_t)n*n,0); for(int i=0;i<n;i++)for(int j=0;j<=i;j++){ ll v=(ll)(M[(size_t)i*n+j]>>8); if(i==j)v-=n; Mp[(size_t)i*n+j]=v; A[(size_t)i*n+j]=ldexp((double)v,-48)-(i==j?c:0); }
  int info; dpotrf_("U",&n,A.data(),&n,&info); if(info) return false; // row major lower
  static vector<int32_t> L; L.assign((size_t)n*n,0); for(int i=0;i<n;i++)for(int j=0;j<=i;j++){ double x=A[(size_t)i*n+j]*16777216.0; if(!(fabs(x)<9.4e7)) return false; L[(size_t)i*n+j]=(int32_t)lrint(x); }
  // sum of n products below 2^53: |sum| < 1080*2^53.0 < 2^63.1 ; safe because sum_j L_ij^2 <= M_ii*2^48 < 2^62 is checked first (Cauchy-Schwarz)
  for(int i=0;i<n;i++){ long double s=0; for(int j=0;j<=i;j++) s+=(long double)L[(size_t)i*n+j]*L[(size_t)i*n+j]; if(s>4.6e18L) return false; }
  vector<ll> off(n,0),di(n,0); for(int i=0;i<n;i++){ const int32_t*a=&L[(size_t)i*n]; for(int j=0;j<=i;j++){ const int32_t*b=&L[(size_t)j*n]; ll s=0; for(int t=0;t<=j;t++) s+=(ll)a[t]*b[t]; ll e=Mp[(size_t)i*n+j]-s; if(i==j)di[i]=e; else{ e=e<0?-e:e; if(e>(1LL<<50)) return false; /* so the sums off[] cannot overflow */ off[i]+=e; off[j]+=e; } } }
  for(int i=0;i<n;i++) if(di[i]<=off[i]) return false; return true; }
static int eigs(vd A,int n,int m,vd&w,vd&z){ w.assign(n,0); z.assign((size_t)n*m,0); int il=1,iu=m,M,info,lw=-1,li=-1; double abst=0,vl=0,vu=0,wk; int iwk; vector<int> is(2*m+2); dsyevr_("V","I","U",&n,A.data(),&n,&vl,&vu,&il,&iu,&abst,&M,w.data(),z.data(),&n,is.data(),&wk,&lw,&iwk,&li,&info); lw=(int)wk; li=iwk; vd W(lw); vector<int> IW(li); dsyevr_("V","I","U",&n,A.data(),&n,&vl,&vu,&il,&iu,&abst,&M,w.data(),z.data(),&n,is.data(),W.data(),&lw,IW.data(),&li,&info); return info; }
struct Fr{ vector<array<double,3>> e1,e2; vector<double> n; };
static Fr frame(const vector<V3>&P,const int*k){ Fr f; for(auto&g:P){ double q[3]; for(int d=0;d<3;d++)q[d]=g[d]+k[d]/(double)KS; double n=sqrt(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]); int m=0; for(int d=1;d<3;d++) if(fabs(q[d])<fabs(q[m]))m=d; double a[3]={0,0,0};a[m]=1; double x[3]={q[1]*a[2]-q[2]*a[1],q[2]*a[0]-q[0]*a[2],q[0]*a[1]-q[1]*a[0]}; double l=sqrt(x[0]*x[0]+x[1]*x[1]+x[2]*x[2]); for(double&t:x)t/=l;
   f.e1.push_back({x[0],x[1],x[2]}); f.e2.push_back({(q[1]*x[2]-q[2]*x[1])/n,(q[2]*x[0]-q[0]*x[2])/n,(q[0]*x[1]-q[1]*x[0])/n}); f.n.push_back(n);} return f; }
template<class T> static void modes(const vector<V3>&P,const int*k,T coef,int m,vd&w,vector<vd>&H){ int N=P.size(),n=2*N; Fr f=frame(P,k); vd A((size_t)n*n); for(int a=0;a<N;a++)for(int b=0;b<=a;b++){ double t=coef(a,b)*f.n[a]*f.n[b]; double s11=0,s12=0,s21=0,s22=0; for(int d=0;d<3;d++){s11+=f.e2[a][d]*f.e2[b][d];s12-=f.e2[a][d]*f.e1[b][d];s21-=f.e1[a][d]*f.e2[b][d];s22+=f.e1[a][d]*f.e1[b][d];}
    double v[2][2]={{s11*t,s12*t},{s21*t,s22*t}}; for(int i=0;i<2;i++)for(int j=0;j<2;j++){A[(size_t)(2*a+i)*n+2*b+j]=v[i][j];A[(size_t)(2*b+j)*n+2*a+i]=v[i][j];} } vd z; eigs(A,n,m,w,z); H.assign(m,vd(3*N)); for(int j=0;j<m;j++)for(int a=0;a<N;a++)for(int d=0;d<3;d++)H[j][3*a+d]=z[(size_t)j*n+2*a]*f.e1[a][d]+z[(size_t)j*n+2*a+1]*f.e2[a][d]; }
// upper test: two fields H_j (integers/2^20) with sum eta (q x H)(q' x H') + p (q.H)^2 <= l1 |H|^2 at the given points q=k+v
static bool upper(const Tile&t,const vector<V3>&dl,double l1num /*l1*1e8 lower bound*/){ vector<V3> P=pset(t.k,Ru,0,0); int N=P.size(); vector<ll> e((size_t)N*N); for(int a=0;a<N;a++)for(int b=0;b<N;b++){auto f=C.find({P[a][0]-P[b][0],P[a][1]-P[b][1],P[a][2]-P[b][2]}); e[(size_t)a*N+b]=f==C.end()?0:f->second;}
  vd w; vector<vd> H; modes(P,t.k,[&](int a,int b){return e[(size_t)a*N+b]/1e4;},2,w,H); if(w[1]*1e8>l1num) return false; vector<ll> h[2]; for(int j=0;j<2;j++){h[j].resize(3*N);for(int i=0;i<3*N;i++)h[j][i]=llround(H[j][i]*1048576.0);}
  long double Nm[3]={0,0,0}; for(int c=0;c<3;c++){I s=0;int i=c==2,j=c>=1;for(int a=0;a<3*N;a++)s+=(I)h[i][a]*h[j][a];Nm[c]=(long double)s/powl(2,40);}
  for(auto&v:dl){ vector<ll> u[2],dv[2]; vector<ll> p(N); for(int j=0;j<2;j++){u[j].resize(3*N);dv[j].resize(N);} for(int a=0;a<N;a++){ ll q[3],q0[3]; for(int d=0;d<3;d++){q0[d]=P[a][d]*KS+t.k[d];q[d]=q0[d]+v[d];} double n2=(double)(q0[0]*q0[0]+q0[1]*q0[1]+q0[2]*q0[2])/KS/KS; p[a]=llround(max(.75,1/n2)*1024); for(int j=0;j<2;j++){ll*x=&h[j][3*a]; u[j][3*a]=q[1]*x[2]-q[2]*x[1];u[j][3*a+1]=q[2]*x[0]-q[0]*x[2];u[j][3*a+2]=q[0]*x[1]-q[1]*x[0];dv[j][a]=q[0]*x[0]+q[1]*x[1]+q[2]*x[2];} }
    vector<I> Tu(3*N); long double F[3]; I S1[3]={0,0,0},S2[3]={0,0,0}; for(int j=0;j<2;j++){ for(int a=0;a<N;a++)for(int d=0;d<3;d++){I s=0;for(int b=0;b<N;b++)s+=(I)(e[(size_t)a*N+b]*(I)u[j][3*b+d]);Tu[3*a+d]=s;} for(int i=0;i<=j;i++){I s=0;for(int a=0;a<3*N;a++)s+=(I)u[i][a]*Tu[a];S1[i+j]=s;} }
    for(int c=0;c<3;c++){int i=c==2,j=c>=1;I s=0;for(int a=0;a<N;a++)s+=(I)dv[i][a]*dv[j][a]*p[a];S2[c]=s; F[c]=(long double)S1[c]/(powl(2,60)*1e4L)+(long double)S2[c]/powl(2,70);} long double l1=l1num/1e8L-1e-9L; long double a=l1*Nm[0]-F[0],b=l1*Nm[1]-F[1],d=l1*Nm[2]-F[2]; if(!(a>1e-9L&&d>1e-9L&&a*d-b*b>1e-12L)) return false; }
  return true; }
struct Low{ int N; vector<V3> P; vector<I> X; vector<ll> V; };  // X scale 2^-36
static bool prepLow(const Tile&t,Low&L){ L.P=pset(t.k,Rl,0,0); int N=L.N=L.P.size(); vector<ll> E((size_t)N*N); vd A((size_t)N*N); for(int a=0;a<N;a++)for(int b=0;b<N;b++){int g[3];for(int d=0;d<3;d++)g[d]=L.P[a][d]-L.P[b][d];int p=(g[1]+g[2])/2,q=(g[2]+g[0])/2,r=(g[0]+g[1])/2; if(abs(p)>NC||abs(q)>NC||abs(r)>NC){puts("NC too small");exit(1);} E[(size_t)a*N+b]=Eh[ix(p,q,r)]+(a==b?deltaE:0); A[(size_t)a*N+b]=ldexp((double)E[(size_t)a*N+b],-SE);}
  int info; dpotrf_("U",&N,A.data(),&N,&info); if(info)return false; dpotri_("U",&N,A.data(),&N,&info); vector<ll> F((size_t)N*N); for(int a=0;a<N;a++)for(int b=0;b<=a;b++){ll f=llround(A[(size_t)a*N+b]*4194304.0);F[(size_t)a*N+b]=F[(size_t)b*N+a]=f;}
  vector<I> W((size_t)N*N,0); for(int a=0;a<N;a++)for(int c=0;c<N;c++){I f=F[(size_t)a*N+c];if(f==0)continue;for(int b=0;b<N;b++)W[(size_t)a*N+b]+=f*E[(size_t)c*N+b];} L.X.assign((size_t)N*N,0);
  for(int a=0;a<N;a++)for(int b=0;b<=a;b++){I s=0;for(int c=0;c<N;c++)s+=W[(size_t)a*N+c]*F[(size_t)c*N+b]; I x=(((I)F[(size_t)a*N+b])<<59)-s; x>>=44; /* scale 2^-36, rounding error <1 unit */ if(a==b) x+=muI-N; L.X[(size_t)a*N+b]=L.X[(size_t)b*N+a]=x;}
  vd w;vector<vd> H; modes(L.P,t.k,[&](int a,int b){return ldexp((double)L.X[(size_t)a*N+b],-36);},3,w,H); if(w[2]*1e8<(double)W2*W2) return false; L.V.resize((size_t)2*3*N); for(int j=0;j<2;j++)for(int i=0;i<3*N;i++)L.V[(size_t)j*3*N+i]=llround(H[j][i]*262144.0);
  vector<I> Xp(L.X); for(auto&x:Xp)x<<=20; return psd(Xp,N,1e-3); }
static bool lower(const Tile&t,Low&L,const vector<V3>&dl,I l2 /* scale 2^-56, upper bound*/){ int N=L.N,n=3*N; vector<I> M((size_t)n*n); vector<array<ll,3>> q(N); vector<ll> p(N); for(int a=0;a<N;a++){for(int d=0;d<3;d++)q[a][d]=L.P[a][d]*KS+t.k[d];double n2=(double)(q[a][0]*q[a][0]+q[a][1]*q[a][1]+q[a][2]*q[a][2])/KS/KS;p[a]=llround(max(.75,1/n2)*1024);}
  for(auto&v:dl){ for(int a=0;a<N;a++)for(int b=0;b<=a;b++){ ll dot=0; for(int d=0;d<3;d++)dot+=q[a][d]*q[b][d]+v[d]*(q[a][d]+q[b][d]); I x=L.X[(size_t)a*N+b]; for(int i=0;i<3;i++)for(int j=0;j<3;j++){ ll K=(i==j?dot:0)-(q[b][i]*q[a][j]+v[i]*q[a][j]+q[b][i]*v[j]); I m=x*K; if(a==b){ m+=((I)p[a]*(q[a][i]*q[a][j]+v[i]*q[a][j]+q[a][i]*v[j]))<<26; if(i==j)m-=l2; }
        m+=((I)L.V[3*a+i]*L.V[3*b+j]+(I)L.V[(size_t)n+3*a+i]*L.V[(size_t)n+3*b+j])<<21; M[(size_t)(3*a+i)*n+3*b+j]=m; } } if(!psd(M,n,3e-4)) return false; } return true; }
static bool outside(const Tile&t){ int x=t.k[0],y=t.k[1],z=t.k[2],h=t.h; return x+h<y-h||y+h<z-h||z+h<0||x-h>KS||2*(x+y+z-3*h)>3*KS; }
int main(int c,char**v){ string nm=v[1]; W1=atoll(v[2]);W2=atoll(v[3]);Rl=atof(v[4]);Ru=atof(v[5]); EMAXN=1200; vector<pair<V3,ll>> s;
  if(nm=="A") s={{{0,0,0},4220},{{1,1,1},968},{{2,2,0},-105},{{3,1,1},-57},{{2,2,2},152}}; else if(nm=="B") s={{{0,0,0},5890},{{1,1,1},1150},{{2,2,0},137},{{3,1,1},-117},{{2,2,2},-126},{{4,0,0},-37},{{3,3,1},119},{{4,2,2},10},{{3,3,3},-91},{{5,1,1},-38}};
  else if(nm=="C"){EMAXN=576; s={{{0,0,0},6275},{{1,1,1},1057},{{2,2,0},95},{{3,1,1},-94},{{2,2,2},-87},{{4,0,0},-57},{{3,3,1},93},{{4,2,2},16},{{3,3,3},-84},{{5,1,1},-39}};}
  else if(nm=="M"){EMAXN=400; s={{{0,0,0},6500},{{1,1,1},969},{{2,2,0},61},{{3,1,1},-90},{{2,2,2},-55},{{4,0,0},-38},{{3,3,1},87},{{4,2,2},9},{{3,3,3},-79},{{5,1,1},-35}};}
  else if(nm=="N"){ s={{{0,0,0},5400},{{1,1,1},300}}; } else return 1; build(s); time_t T=time(0); printf("START %s w1 %lld w2 %lld R %.2f %.2f coefficients %zu %s",nm.c_str(),W1,W2,Rl,Ru,C.size(),ctime(&T)); if(getenv("COEF")){ map<V3,ll> Q; FILE*f=fopen(getenv("COEF"),"r"); char l[256]; while(f&&fgets(l,256,f)){V3 g;ll x; if(l[0]!='#'&&sscanf(l,"%d %d %d %lld",&g[0],&g[1],&g[2],&x)==4)Q[g]=x;} printf("coefficient file agrees: %s\n",Q==C?"True":"False"); }
  if(atoi(v[6])&&!range()){puts("RESULT range NOT PROVED");return 1;} if(!atoi(v[7])) return 0;
  FILE*TF=getenv("TILES")?fopen(getenv("TILES"),"w"):0; double w2=W2/1e4,mu=pow((w2+.16)/(Rl-.17),2); major(mu); mu=muI/pow(2,36); vector<Tile> st; const int h0=48; for(int a=0;a<11;a++)for(int b=0;b<11;b++)for(int d=0;d<11;d++) st.push_back({{(2*a+1)*h0,(2*b+1)*h0,(2*d+1)*h0},h0}); ll ev=0,ti=0; map<int,ll> cn; map<int,ll> cm;
  int Nmin=1<<30,Nmax=0; const char*LF=getenv("LIST"); if(LF){ st.clear(); int x,y,z,h,p,i=0,first=atoi(getenv("FIRST")?getenv("FIRST"):"0"),count=atoi(getenv("COUNT")?getenv("COUNT"):"0");
    if(!strcmp(LF,"cube")){ if(getenv("CUBE")&&sscanf(getenv("CUBE"),"%d %d %d %d",&x,&y,&z,&h)==4) st.push_back({{x,y,z},h}); }
    else if(FILE*f=fopen(LF,"r")){ while(fscanf(f,"%d %d %d %d %d",&x,&y,&z,&h,&p)==5){ if(i>=first&&i<first+count) st.push_back({{x,y,z},h}); i++; } fclose(f); }
    if(st.empty()){puts("no cubes: NOT PROVED");return 1;} }
  while(!st.empty()){ Tile t=st.back(); st.pop_back(); if(!LF&&outside(t))continue; ev++; double h=t.h/(double)KS,r=h*1.7320508076; bool ok=false; vector<V3> z0{{0,0,0}},ve; for(int i=0;i<8;i++)ve.push_back({i&1?t.h:-t.h,i&2?t.h:-t.h,i&4?t.h:-t.h}); Low L; bool pl=prepLow(t,L); int how=0; Nmin=min(Nmin,L.N); Nmax=max(Nmax,L.N);
    if(pl){ double b=w2+r; bool okmu=b*b/(Rl*Rl)<mu*(1-1e-9); double a=W1/1e4-r; if(okmu&&a>0&&upper(t,z0,a*a*1e8*(1-1e-12))){ I l2=(I)ceill((long double)(b*b)*(1+1e-13L)*powl(2,56)); if(lower(t,L,z0,l2)){ok=true;how=1;} }
      if(!ok&&w2*w2/pow(Rl-r-1e-9,2)<mu*(1-1e-9)&&upper(t,ve,(double)W1*W1)){ I l2=(((I)W2*W2)<<56)/100000000+1; if(lower(t,L,ve,l2)){ok=true;how=2;} } }
    if(ok){ ti++; if(TF)fprintf(TF,"%d %d %d %d %d\n",t.k[0],t.k[1],t.k[2],t.h,how); cn[t.h]++; cm[how]++; }
    else if(LF){ printf("PIECE %s %lld %lld cube %d %d %d %d NOT PROVED\n",nm.c_str(),W1,W2,t.k[0],t.k[1],t.k[2],t.h); return 1; }
    else { if(t.h%2){printf("FAIL at k=(%d,%d,%d)/1024 half side %d\nRESULT %s NOT PROVED\n",t.k[0],t.k[1],t.k[2],t.h,nm.c_str());return 1;} int g=t.h/2; for(int i=0;i<8;i++) st.push_back({{t.k[0]+(i&1?g:-g),t.k[1]+(i&2?g:-g),t.k[2]+(i&4?g:-g)},g}); }
    if(ev%100==0){printf("evals %lld tiles %lld stack %zu sec %ld\n",ev,ti,st.size(),(long)(time(0)-T));fflush(stdout);} }
  if(TF)fclose(TF);
  if(LF){ printf("PIECE %s %lld %lld cubes %lld (F) %lld (V) %lld N %d to %d cpu %ld s PROVED\n",nm.c_str(),W1,W2,ti,cm[1],cm[2],Nmin,Nmax,(long)(clock()/CLOCKS_PER_SEC)); return 0; }
  T=time(0); printf("COVERED evals %lld tiles %lld (first order %lld, vertices %lld):",ev,ti,cm[1],cm[2]); for(auto&x:cn)printf(" half %d/1024: %lld;",x.first,x.second); printf("\nRESULT %s gap (%.4f,%.4f) PROVED %s",nm.c_str(),W1/1e4,W2/1e4,ctime(&T)); }
