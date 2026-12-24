// Finds trial states with n holes (floating point; used only to choose the integers in the folder states, not part of the proof).
// Configurations are selected by their weight; infinite lattice, momentum kx,ky in {0,pi}, characters of the point group about a site.
// usage: make_states n J g kx ky irrep nmax memoryMB FILE     irrep: A1 A2 B1 B2 PX   n = 1..4;   for example 4 2 0 0 0 B1 12000 300 four_2_0.txt
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <string>
#include <algorithm>
#include <sys/resource.h>
using namespace std; typedef unsigned short u16; typedef unsigned int u32;
static double rssMB(){rusage r;getrusage(RUSAGE_SELF,&r);return r.ru_maxrss/
#ifdef __APPLE__
 1048576.0;}
#else
 1024.0;}
#endif
const int MF=12; int nh;
struct K{u16 v[4+MF]; bool operator==(const K&o)const{return !memcmp(v,o.v,sizeof v);} bool operator<(const K&o)const{return memcmp(v,o.v,sizeof v)<0;}};
static inline u16 enc(int x,int y){return (u16)(((x+64)<<8)|(y+64));} static inline int X(u16 a){return (a>>8)-64;} static inline int Y(u16 a){return (a&255)-64;}
const u16 NO=0xffff; static const int DX[4]={1,0,-1,0},DY[4]={0,1,0,-1};
struct C{int nf;int hx[4],hy[4];int fx[MF+1],fy[MF+1];};
static C dec(const K&k){C c;for(int i=0;i<nh;i++){c.hx[i]=X(k.v[i]);c.hy[i]=Y(k.v[i]);}c.nf=0;for(int i=4;i<4+MF&&k.v[i]!=NO;i++){c.fx[c.nf]=X(k.v[i]);c.fy[c.nf]=Y(k.v[i]);c.nf++;}return c;}
int kx,ky; int chi[8]; bool useg[8]; int ng;
// normal form for one group element; returns sign
static int norm(const C&c,int s,K&k){int hx[4],hy[4];auto f=[&](int x,int y,int&a,int&b){if(s&4)x=-x;for(int q=0;q<(s&3);q++){int t=x;x=-y;y=t;}a=x;b=y;};
  for(int i=0;i<nh;i++)f(c.hx[i],c.hy[i],hx[i],hy[i]);int sg=1;for(int i=1;i<nh;i++)for(int j=i;j>0&&(hx[j]<hx[j-1]||(hx[j]==hx[j-1]&&hy[j]<hy[j-1]));j--){swap(hx[j],hx[j-1]);swap(hy[j],hy[j-1]);sg=-sg;}
  int sx=hx[0],sy=hy[0];if(((sx&1)&&kx)!=((sy&1)&&ky))sg=-sg;for(auto&z:k.v)z=NO;for(int i=0;i<nh;i++)k.v[i]=enc(hx[i]-sx,hy[i]-sy);
  for(int i=0;i<c.nf;i++){int a,b;f(c.fx[i],c.fy[i],a,b);k.v[4+i]=enc(a-sx,b-sy);}sort(k.v+4,k.v+4+c.nf);return sg*chi[s];}
// canonical representative; sign 0 if killed by symmetry; orb = number of different members
static int canon(const C&c,K&best,int&orb){K ks[8];int sg[8],m=0;for(int s=0;s<8;s++)if(useg[s]){sg[m]=norm(c,s,ks[m]);m++;}int b=0;for(int i=1;i<m;i++)if(ks[i]<ks[b])b=i;int st=0,sum=0;for(int i=0;i<m;i++)if(ks[i]==ks[b]){st++;sum+=sg[i];}
  best=ks[b];orb=m/st;return sum==st?1:(sum==-st?-1:0);}
static size_t hsh(const K&k){unsigned long long h=1469598103934665603ULL;const unsigned long long*p=(const unsigned long long*)k.v;for(int i=0;i<4;i++){h^=p[i];h*=0x9E3779B97F4A7C15ULL;h^=h>>29;}return h;}
struct H{vector<u32> t;size_t mask;void init(size_t n){size_t s=1024;while(s<2*n)s*=2;t.assign(s,0xffffffffu);mask=s-1;}
  template<class A> u32 find(const A&ks,const K&k,size_t*pos=0){size_t i=hsh(k)&mask;while(t[i]!=0xffffffffu){if(ks[t[i]]==k)return t[i];i=(i+1)&mask;}if(pos)*pos=i;return 0xffffffffu;}};
double J,g;
static double diag(const C&c,int*bb=0,int*aa=0){int a=0,b=0;auto isF=[&](int x,int y){for(int i=0;i<c.nf;i++)if(c.fx[i]==x&&c.fy[i]==y)return true;return false;};auto isH=[&](int x,int y){for(int i=0;i<nh;i++)if(c.hx[i]==x&&c.hy[i]==y)return true;return false;};
  for(int i=0;i<nh;i++)for(int j=0;j<i;j++)if(abs(c.hx[i]-c.hx[j])+abs(c.hy[i]-c.hy[j])==1)a++;
  for(int i=0;i<c.nf;i++)for(int d=0;d<4;d++){int x=c.fx[i]+DX[d],y=c.fy[i]+DY[d];if(!isH(x,y)&&!isF(x,y))b++;}
  if(bb)*bb=b;if(aa)*aa=a;return J*(1+g)/4*(4*nh-a)+J*b/2;}
template<class F> static void hops(const K&k,F fn){C c=dec(k);for(int i=0;i<nh;i++)for(int d=0;d<4;d++){int x=c.hx[i],y=c.hy[i],u=x+DX[d],v=y+DY[d];bool h=false;for(int j=0;j<nh;j++)if(c.hx[j]==u&&c.hy[j]==v)h=true;if(h)continue;
    C e=c;e.hx[i]=u;e.hy[i]=v;int w=-1;for(int j=0;j<e.nf;j++)if(e.fx[j]==u&&e.fy[j]==v)w=j;
    if(w>=0){e.nf--;e.fx[w]=e.fx[e.nf];e.fy[w]=e.fy[e.nf];}else{if(e.nf==MF)continue;e.fx[e.nf]=x;e.fy[e.nf]=y;e.nf++;}
    bool far=false;for(int j=0;j<nh;j++)if(abs(e.hx[j])>14||abs(e.hy[j])>14)far=true;if(far)continue;fn(e);}}
int main(int ac,char**av){if(ac<8){printf("usage\n");return 1;}
  nh=atoi(av[1]);J=atof(av[2]);g=atof(av[3]);kx=atoi(av[4]);ky=atoi(av[5]);string ir=av[6];size_t nmax=atol(av[7]);double lim=ac>8?atof(av[8]):500;
  for(int s=0;s<8;s++){int r=s&1,f=(s>>2)&1;useg[s]=true;if(ir=="A1")chi[s]=1;else if(ir=="A2")chi[s]=f?-1:1;else if(ir=="B1")chi[s]=r?-1:1;else if(ir=="B2")chi[s]=(r^f)?-1:1;else if(ir=="PX"){useg[s]=!r;chi[s]=(((s&3)==2)!=(f==1))?-1:1;}else{useg[s]=(s==0);chi[s]=1;}}
  vector<K> ks;vector<int> ob;H ht;ht.init(4096);
  auto addc=[&](const C&c){K k;int o;if(!canon(c,k,o))return;size_t p;if(ht.find(ks,k,&p)!=0xffffffffu)return;ht.t[p]=ks.size();ks.push_back(k);ob.push_back(o);};
  // seeds: all lattice animals of n holes with F empty and balanced colours (n=1,3: colours as they come)
  {vector<vector<pair<int,int>>> an={{{0,0}}};for(int s=1;s<nh;s++){vector<vector<pair<int,int>>> nw;for(auto&a:an)for(auto&p:a)for(int d=0;d<4;d++){pair<int,int> q(p.first+DX[d],p.second+DY[d]);if(find(a.begin(),a.end(),q)!=a.end())continue;auto b=a;b.push_back(q);sort(b.begin(),b.end());nw.push_back(b);}sort(nw.begin(),nw.end());nw.erase(unique(nw.begin(),nw.end()),nw.end());an=nw;}
   for(auto&a:an){int s=0;for(auto&p:a)s+=((p.first+p.second)&1)?1:-1;if(nh%2==0&&s!=0)continue;C c;c.nf=0;for(int i=0;i<nh;i++){c.hx[i]=a[i].first;c.hy[i]=a[i].second;}addc(c);}}
  if(ks.empty()){ // symmetry kills the static shapes: take one hop
    printf("no static seed\n");return 1;}
  vector<double> x,xf;size_t nf0=0;double E=0;double cut=0;vector<K> os;vector<double> ov;
  for(int round=0;round<40;round++){
    if(round<3){size_t n=ks.size();vector<C> nw;for(size_t i=0;i<n;i++)hops(ks[i],[&](const C&e){nw.push_back(e);});if(2*(ks.size()+nw.size())>ht.t.size()){ht.init(ks.size()+nw.size());for(size_t i=0;i<ks.size();i++){size_t p;ht.find(ks,ks[i],&p);ht.t[p]=i;}}for(auto&e:nw)addc(e);if(round<2)continue;}
    size_t n=ks.size();x.resize(n,0.0);vector<double> D(n);vector<int> bv(n),av2(n);vector<u32> st(n+1,0),col;vector<float> val;vector<u32> oi;os.clear();ov.clear();
    for(size_t i=0;i<n;i++){D[i]=diag(dec(ks[i]),&bv[i],&av2[i]);hops(ks[i],[&](const C&e){K k;int o;int s=canon(e,k,o);if(!s)return;u32 j=ht.find(ks,k);if(j!=0xffffffffu){col.push_back(j);val.push_back(-s*sqrt((double)ob[i]/ob[j]));}});st[i+1]=col.size();}
    auto mul=[&](const vector<double>&a,vector<double>&b){for(size_t i=0;i<n;i++){double s=D[i]*a[i];for(u32 r=st[i];r<st[i+1];r++)s+=val[r]*a[col[r]];b[i]=s;}};
    // H is symmetric in the normalised basis: row i: sum over hops from i to orbit j of -s sqrt(Oi/Oj)
    double nn=0;for(double z:x)nn+=z*z;if(nn==0){unsigned long long z=88172645463325252ULL;for(size_t i=0;i<n;i++){z^=z<<13;z^=z>>7;z^=z<<17;x[i]=exp(-(D[i]))*(0.5+(z%1000)/1000.0)*((z>>20)&1?1:-1);}}
    int nl=(round<6||ks.size()>=nmax)?3:2;for(int rs=0;rs<nl;rs++){const int M=24;vector<vector<double>> q;vector<double> al,be;vector<double> u=x,w(n);double s=0;for(double z:u)s+=z*z;s=sqrt(s);for(double&z:u)z/=s;
      for(int it=0;it<M;it++){q.push_back(u);mul(u,w);double A=0;for(size_t i=0;i<n;i++)A+=w[i]*u[i];al.push_back(A);for(size_t i=0;i<n;i++){w[i]-=A*u[i];if(it)w[i]-=be[it-1]*q[it-1][i];}if(n<200000)for(auto&p:q){double d=0;for(size_t i=0;i<n;i++)d+=p[i]*w[i];for(size_t i=0;i<n;i++)w[i]-=d*p[i];}double B=0;for(double z:w)B+=z*z;B=sqrt(B);be.push_back(B);if(B<1e-9)break;for(size_t i=0;i<n;i++)u[i]=w[i]/B;}
      int m=al.size();double l=-60,h=300;for(int z=0;z<90;z++){double md=(l+h)/2,p=1;int c=0;for(int i=0;i<m;i++){p=al[i]-md-(i?be[i-1]*be[i-1]/p:0);if(p==0)p=1e-300;if(p<0)c++;}if(c)h=md;else l=md;}E=(l+h)/2;
      vector<double> y(m,1.0);for(int k=0;k<4;k++){vector<double> c(m),d(m);double s0=E-1e-8;c[0]=(m>1?be[0]:0)/(al[0]-s0);d[0]=y[0]/(al[0]-s0);for(int i=1;i<m;i++){double t=al[i]-s0-be[i-1]*c[i-1];c[i]=be[i]/t;d[i]=(y[i]-be[i-1]*d[i-1])/t;}y[m-1]=d[m-1];for(int i=m-2;i>=0;i--)y[i]=d[i]-c[i]*y[i+1];double t=0;for(double z:y)t+=z*z;for(double&z:y)z/=sqrt(t);}
      fill(x.begin(),x.end(),0);for(int k=0;k<m;k++)for(size_t i=0;i<n;i++)x[i]+=y[k]*q[k][i];}
    {double s=0;for(double z:x)s+=z*z;s=1/sqrt(s);for(double&z:x)z*=s;}
    double bm=0,am=0;for(size_t i=0;i<n;i++){bm+=x[i]*x[i]*bv[i];am+=x[i]*x[i]*av2[i];}
    vector<u32>().swap(col);vector<float>().swap(val);
    // outside space (only from states with |x|>thr) 
    H oh;double thr=ks.size()>100000?1e-5:0;size_t est=0;for(size_t i=0;i<n;i++)if(fabs(x[i])>thr)est++;oh.init(min<size_t>(est*(nh==4?7:4)+1000,12000000));
    size_t lost=0;for(size_t i=0;i<n;i++)if(fabs(x[i])>thr)hops(ks[i],[&](const C&e){K k;int o;int s=canon(e,k,o);if(!s)return;if(ht.find(ks,k)!=0xffffffffu)return;size_t p;u32 j=oh.find(os,k,&p);if(j==0xffffffffu){if(os.size()*4>3*oh.t.size()){lost++;return;}j=os.size();oh.t[p]=j;os.push_back(k);ov.push_back(0);}ov[j]+=-s*sqrt((double)ob[i]/o)*x[i];});
    double pt=0;vector<float> am2(os.size());for(size_t j=0;j<os.size();j++){double d=diag(dec(os[j]));pt+=ov[j]*ov[j]/(E-d);am2[j]=fabs(ov[j]/(d-E));}
    if(round%3==2||ks.size()>=nmax)printf("n %d J %g g %g k %d%d %s  states %zu  E %.5f  PT2 %.5f  sum %.5f  <b> %.3f <a> %.3f outside %zu lost %zu  %.0f MB\n",nh,J,g,kx,ky,ir.c_str(),n,E,pt,E+pt,bm,am,os.size(),lost,rssMB()),fflush(stdout);
    if(ks.size()>=nmax||os.empty()){xf=x;nf0=n;break;}if(rssMB()>lim){printf("STOP memory\n");break;}
    size_t want=min(max<size_t>(n*0.8,2000),nmax-n);want=min(want,os.size());vector<u32> idx(os.size());for(size_t j=0;j<idx.size();j++)idx[j]=j;if(want<idx.size())nth_element(idx.begin(),idx.begin()+want,idx.end(),[&](u32 a,u32 b){return am2[a]>am2[b];});
    vector<double>().swap(ov);ks.reserve(n+want);ob.reserve(n+want);
    if(2*(n+want)>ht.t.size()){ht.init(n+want);for(size_t i=0;i<n;i++){size_t p;ht.find(ks,ks[i],&p);ht.t[p]=i;}}
    for(size_t q=0;q<want;q++)addc(dec(os[idx[q]]));}
  // exact sums for the integer trial state; energy = ( -T + J B/2 + J(1+g)/4 (4 n N - A) )/N for every J, g
  if(ac>9){double mx=0;for(size_t i=0;i<nf0;i++)mx=max(mx,fabs(xf[i])/sqrt((double)ob[i]));vector<long long> Z(nf0);for(size_t i=0;i<nf0;i++)Z[i]=llround(xf[i]/sqrt((double)ob[i])/mx*(1<<20));typedef __int128 LL;LL N=0,T=0,B=0,A=0;FILE*f=fopen(av[9],"w");long nz=0;
    for(size_t i=0;i<nf0;i++){if(!Z[i])continue;nz++;C c=dec(ks[i]);int bb,aa;diag(c,&bb,&aa);LL q=(LL)Z[i]*Z[i]*ob[i];N+=q;B+=q*bb;A+=q*aa;hops(ks[i],[&](const C&e){K k;int o;int s=canon(e,k,o);if(!s)return;u32 j=ht.find(ks,k);if(j!=0xffffffffu&&j<nf0)T+=(LL)ob[i]*Z[i]*s*Z[j];});
      fprintf(f,"%lld",Z[i]);for(int h=0;h<nh;h++)fprintf(f," %d,%d",c.hx[h],c.hy[h]);fprintf(f," ;");for(int h=0;h<c.nf;h++)fprintf(f," %d,%d",c.fx[h],c.fy[h]);fprintf(f,"\n");}fclose(f);
    printf("SUMS J %g g %g states %ld N %lld T %lld B %lld A %lld\n",J,g,nz,(long long)N,(long long)T,(long long)B,(long long)A);}
  printf("RESULT done\n");}
