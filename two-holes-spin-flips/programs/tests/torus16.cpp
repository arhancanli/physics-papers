// Test for Section 9, floating point, no part of the proof: second difference of the energies on small tori.
// exact diagonalisation of the anisotropic t-J model on small tori; floating point, forecast only
// usage: ed N(16|18|20) ; prints E0,E1,E2 and second difference for a grid
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <random>
using namespace std; typedef uint32_t u;
int N; vector<pair<int,int>> bonds;
void lattice(){ int a1,a2,b1,b2; // torus vectors (a1,a2),(b1,b2)
 if(N==16){a1=4;a2=0;b1=0;b2=4;} else if(N==18){a1=3;a2=3;b1=3;b2=-3;} else {a1=4;a2=2;b1=-2;b2=4;}
 vector<pair<int,int>> s; int D=a1*b2-a2*b1; auto eq=[&](int x,int y){ int p=x*b2-y*b1,q=-x*a2+y*a1; return p%D==0&&q%D==0;};
 for(int x=0;x<8&&(int)s.size()<N;x++)for(int y=0;y<8;y++){bool nw=true;for(auto&z:s)if(eq(x-z.first,y-z.second))nw=false; if(nw)s.push_back({x,y});}
 auto id=[&](int x,int y){for(int i=0;i<N;i++)if(eq(x-s[i].first,y-s[i].second))return i;return -1;};
 for(int i=0;i<N;i++){bonds.push_back({i,id(s[i].first+1,s[i].second)});bonds.push_back({i,id(s[i].first,s[i].second+1)});}
}
struct Sec{ int nh,nup; vector<u> hs; vector<int> hr; vector<u> us; vector<int> ur; size_t dim; vector<uint32_t> ptr,col; vector<uint8_t> nap; };
u compress(u m,u occ){u r=0;int k=0;while(occ){int i=__builtin_ctz(occ);occ&=occ-1;if(m>>i&1)r|=1u<<k;k++;}return r;}
u expand(u r,u occ){u m=0;while(occ){int i=__builtin_ctz(occ);occ&=occ-1;if(r&1)m|=1u<<i;r>>=1;}return m;}
Sec build(int nh){Sec S;S.nh=nh;int ne=N-nh;S.nup=(ne+1)/2;u full=(1u<<N)-1;S.hr.assign(1u<<N,-1);S.ur.assign(1u<<ne,-1);
 for(u m=0;m<=full;m++)if(__builtin_popcount(m)==nh){S.hr[m]=S.hs.size();S.hs.push_back(m);}
 for(u m=0;m<(1u<<ne);m++)if(__builtin_popcount(m)==S.nup){S.ur[m]=S.us.size();S.us.push_back(m);}
 S.dim=S.hs.size()*S.us.size();S.ptr.push_back(0);
 for(u h:S.hs)for(u r:S.us){u occ=full&~h,up=expand(r,occ);int ap=0;
  for(auto&b:bonds){int x=b.first,y=b.second;bool ox=occ>>x&1,oy=occ>>y&1;
   if(ox&&oy){bool sx=up>>x&1,sy=up>>y&1; if(sx!=sy){ap++;u up2=up^(1u<<x)^(1u<<y);S.col.push_back((S.hr[h]*S.us.size()+S.ur[compress(up2,occ)])|(2u<<30));}}
   else if(ox!=oy){int f=ox?x:y,to=ox?y:x;u h2=h^(1u<<x)^(1u<<y),occ2=full&~h2,up2=up; if(up>>f&1){up2^=(1u<<f)|(1u<<to);}
     int lo=min(x,y),hi=max(x,y);u btw=((1u<<hi)-1)&~((2u<<lo)-1);int s=__builtin_popcount(occ&btw)&1; S.col.push_back((S.hr[h2]*S.us.size()+S.ur[compress(up2,occ2)])|((u)s<<30));}}
  S.nap.push_back(ap);S.ptr.push_back(S.col.size());}
 return S;}
double lanczos(const Sec&S,double J,double lam,double gd){size_t n=S.dim;vector<double>v(n),w(n),p(n,0.);mt19937_64 g(5);normal_distribution<double>nd;double nn=0;for(auto&x:v){x=nd(g);nn+=x*x;}nn=sqrt(nn);for(auto&x:v)x/=nn;
 double amp[3]={-1.,1.,lam*J/2};vector<double>al,be;double last=1e9,b=0;
 // number of occupied bonds is needed for the density term: g/4 per bond with two electrons
 vector<uint8_t> nb(S.hs.size());for(size_t i=0;i<S.hs.size();i++){int c=0;for(auto&bb:bonds)if(!(S.hs[i]>>bb.first&1)&&!(S.hs[i]>>bb.second&1))c++;nb[i]=c;}
 size_t nu=S.us.size();
 for(int it=0;it<300;it++){double a=0;for(size_t i=0;i<n;i++){int B=nb[i/nu],A=S.nap[i];double s=(J*(0.25*(B-A)-0.25*A)-gd*J*0.25*B)*v[i];for(uint32_t k=S.ptr[i];k<S.ptr[i+1];k++)s+=amp[S.col[k]>>30]*v[S.col[k]&0x3fffffff];w[i]=s;a+=s*v[i];}
  al.push_back(a);double r=0;for(size_t i=0;i<n;i++){w[i]-=a*v[i]+b*p[i];r+=w[i]*w[i];}r=sqrt(r);
  if(it%10==9||r<1e-10){ // smallest eigenvalue of tridiagonal by bisection
   double lo=-200,hi=al[0];for(int q=0;q<80;q++){double m=(lo+hi)/2;int c=0;double d=1;for(size_t i=0;i<al.size();i++){d=al[i]-m-(i?be[i-1]*be[i-1]/d:0);if(d==0)d=1e-30;if(d<0)c++;}if(c>0)hi=m;else lo=m;}
   if(fabs(hi-last)<1e-9||r<1e-10)return hi;last=hi;}
  be.push_back(r);b=r;for(size_t i=0;i<n;i++){double x=w[i]/r;p[i]=v[i];v[i]=x;}}
 return last;}
int main(int c,char**v){N=atoi(v[1]);lattice();Sec S0=build(0),S1=build(1),S2=build(2);printf("N=%d dims %zu %zu %zu nnz2 %zu\n",N,S0.dim,S1.dim,S2.dim,S2.col.size());
 double Js[]={.4,.5,.75,1,2,3},ls[]={0,.05,.1,.2,.3,.5,.75,1};printf("second difference (g=1), rows J, columns lam:\n      ");for(double l:ls)printf("%8.2f",l);puts("");
 for(double J:Js){printf("%5.2f ",J);for(double l:ls){double a=lanczos(S0,J,l,1),b=lanczos(S1,J,l,1),d=lanczos(S2,J,l,1);printf("%8.4f",d+a-2*b);fflush(stdout);}puts("");}
 puts("RESULT done");}
