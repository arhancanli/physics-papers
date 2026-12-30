// Section 7 of the paper (floating point, not part of the proof): lowest energies of n = 1..4 holes on the infinite lattice, exact fermionic signs.
// Configurations are selected by their weight; Evar is the energy in the selected space, PT2 the second-order contribution of the rest.
// usage: KX=0|1 KY=0|1 energies n J maxconf 0 c V      (total momentum (KX,KY) pi in the gauge (-1)^|h|; H-E(0) = -hops + J/2 (4n-a+b) + V sum 1/r)
//    or: energies n J maxconf 0 l V1 V2 V3 ...         (repulsion at the distances 1, sqrt2, 2, sqrt5, ...).   inv = mean of sum 1/r, rav = mean of sum r
// VEND=V1,V2,... in the environment: the space selected at V is used again at these V (follows a bound state that the selection would lose); one line for each.
// The environment variable TP adds a hopping TP to second neighbours (not used in the paper).
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <string>
#include <functional>
#include <sys/resource.h>
using namespace std;
typedef unsigned long long u64;
typedef signed char s8;
struct Site{s8 x,y;};
inline bool lt(Site a,Site b){return a.x<b.x||(a.x==b.x&&a.y<b.y);}
inline bool eq(Site a,Site b){return a.x==b.x&&a.y==b.y;}
int n;double J,TP=0;int boson;const int ND=8;char mode;vector<double> Vp;double kx=0,ky=0;
struct Conf{Site h[6];vector<Site>F;};
static u64 mix(u64 z){z+=0x9e3779b97f4a7c15ULL;z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);}
u64 key(const Conf&c){u64 s=0;for(int i=0;i<n;i++)s+=mix(((u64)(unsigned char)c.h[i].x<<8|(unsigned char)c.h[i].y)+(1ULL<<40));
 for(auto f:c.F)s+=mix(((u64)(unsigned char)f.x<<8|(unsigned char)f.y)+(1ULL<<41));return s;}
double Vr(int dx,int dy){int r2=dx*dx+dy*dy;
 if(mode=='c'){double v=Vp[0]/sqrt((double)r2); if(Vp.size()>1&&r2>Vp[1]*Vp[1]+1e-9)v=0;return v;}
 static const int R[]={1,2,4,5,8,9,10,13,16,17,18,20,25};for(size_t i=0;i<Vp.size()&&i<13;i++)if(R[i]==r2)return Vp[i];return 0;}
double diag(const Conf&c){int a=0,b=0;double v=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){int dx=c.h[i].x-c.h[j].x,dy=c.h[i].y-c.h[j].y;if(dx*dx+dy*dy==1)a++;v+=Vr(dx,dy);}
 static unsigned char g[256][256];for(auto f:c.F)g[(unsigned char)f.x][(unsigned char)f.y]=1;for(int i=0;i<n;i++)g[(unsigned char)c.h[i].x][(unsigned char)c.h[i].y]=2;
 for(auto f:c.F){static const int dx[4]={1,-1,0,0},dy[4]={0,0,1,-1};for(int e=0;e<4;e++)if(!g[(unsigned char)(f.x+dx[e])][(unsigned char)(f.y+dy[e])])b++;}
 for(auto f:c.F)g[(unsigned char)f.x][(unsigned char)f.y]=0;for(int i=0;i<n;i++)g[(unsigned char)c.h[i].x][(unsigned char)c.h[i].y]=0;
 return J/2*(4*n-a+b)+v;}
// hop: returns false if blocked
bool hop(const Conf&c,int i,int e,Conf&o,int&sg){static const int dx[8]={1,-1,0,0,1,1,-1,-1},dy[8]={0,0,1,-1,1,-1,1,-1};Site x=c.h[i],y={(s8)(x.x+dx[e]),(s8)(x.y+dy[e])};
 for(int j=0;j<n;j++)if(eq(c.h[j],y))return false;
 o.F.clear();bool dyF=false;for(auto f:c.F){if(eq(f,y))dyF=true;else o.F.push_back(f);}if(e<4?!dyF:dyF)o.F.push_back(x);
 memcpy(o.h,c.h,sizeof(o.h));o.h[i]=y;sg=1;
 for(int p=1;p<n;p++)for(int q=p;q>0&&lt(o.h[q],o.h[q-1]);q--){swap(o.h[q],o.h[q-1]);sg=-sg;}
 if(boson)sg=1;
 Site s=o.h[0];if(s.x||s.y){for(int j=0;j<n;j++){o.h[j].x-=s.x;o.h[j].y-=s.y;}for(auto&f:o.F){f.x-=s.x;f.y-=s.y;}
  if(kx!=0&&(s.x&1))sg=-sg;if(ky!=0&&(s.y&1))sg=-sg;}
 return true;}
struct Store{vector<Site>pool;vector<unsigned>off;vector<double>D;unordered_map<u64,int>m;
 int size()const{return D.size();}
 void get(int i,Conf&c)const{const Site*p=&pool[off[i]];memcpy(c.h,p,n*sizeof(Site));c.F.assign(p+n,&pool[0]+off[i+1]);}
 int add(const Conf&c,u64 k){auto it=m.find(k);if(it!=m.end())return it->second;int id=D.size();m.emplace(k,id);if(off.empty())off.push_back(0);
  pool.insert(pool.end(),c.h,c.h+n);pool.insert(pool.end(),c.F.begin(),c.F.end());off.push_back(pool.size());D.push_back(diag(c));return id;}};
Store S;vector<int>nbr;vector<double>psi;
void build(){int M=S.size();nbr.assign((size_t)M*ND*n,0);Conf c,o;int sg;for(int i=0;i<M;i++){S.get(i,c);for(int h=0;h<n;h++)for(int e=0;e<ND;e++)if(hop(c,h,e,o,sg)){auto it=S.m.find(key(o));if(it!=S.m.end())nbr[(size_t)i*ND*n+ND*h+e]=sg*(it->second+1);}}}
void mul(const vector<double>&v,vector<double>&w){int M=S.size(),q=ND*n;w.resize(M);for(int i=0;i<M;i++){double s=S.D[i]*v[i];const int*p=&nbr[(size_t)i*q];double s2=0;for(int k=0;k<q;k++){int a=p[k];if(!a)continue;double z=a>0?v[a-1]:-v[-a-1];if((k&7)<4)s-=z;else s2+=z;}s+=TP*s2;w[i]=s;}}
double dot(const vector<double>&a,const vector<double>&b){double s=0;for(size_t i=0;i<a.size();i++)s+=a[i]*b[i];return s;}
// small symmetric eigenproblem by Jacobi
void jac(vector<vector<double>>A,int m,vector<double>&vec,double&val){vector<vector<double>>U(m,vector<double>(m,0));for(int i=0;i<m;i++)U[i][i]=1;
 for(int sw=0;sw<60;sw++){double off=0;for(int p=0;p<m;p++)for(int q=p+1;q<m;q++){off+=A[p][q]*A[p][q];if(fabs(A[p][q])<1e-300)continue;double th=(A[q][q]-A[p][p])/(2*A[p][q]),t=(th>=0?1:-1)/(fabs(th)+sqrt(th*th+1)),co=1/sqrt(t*t+1),si=t*co;
  for(int k=0;k<m;k++){double a=A[k][p],b=A[k][q];A[k][p]=co*a-si*b;A[k][q]=si*a+co*b;}for(int k=0;k<m;k++){double a=A[p][k],b=A[q][k];A[p][k]=co*a-si*b;A[q][k]=si*a+co*b;}
  for(int k=0;k<m;k++){double a=U[k][p],b=U[k][q];U[k][p]=co*a-si*b;U[k][q]=si*a+co*b;}}if(off<1e-26)break;}
 int b=0;for(int i=1;i<m;i++)if(A[i][i]<A[b][b])b=i;val=A[b][b];vec.resize(m);for(int i=0;i<m;i++)vec[i]=U[i][b];}
double solve(double tol){int M=S.size();const int K=8;vector<vector<double>>B,HB;double E=0;vector<double>r;
 double nr=sqrt(dot(psi,psi));for(auto&x:psi)x/=nr;B.push_back(psi);HB.emplace_back();mul(B[0],HB[0]);
 for(int it=0;it<400;it++){int m=B.size();vector<vector<double>>A(m,vector<double>(m));for(int i=0;i<m;i++)for(int j=0;j<=i;j++)A[i][j]=A[j][i]=dot(B[i],HB[j]);vector<double>y;jac(A,m,y,E);
  vector<double>x(M,0),hx(M,0);for(int i=0;i<m;i++)for(int k=0;k<M;k++){x[k]+=y[i]*B[i][k];hx[k]+=y[i]*HB[i][k];}
  double rn=0;r.resize(M);for(int k=0;k<M;k++){r[k]=hx[k]-E*x[k];rn+=r[k]*r[k];}psi=x;if(sqrt(rn)<tol)break;
  if(m==K){B.clear();HB.clear();B.push_back(x);HB.push_back(hx);}
  for(int k=0;k<M;k++){double d=S.D[k]-E;if(d<0.3)d=0.3;r[k]/=d;}
  for(int rep=0;rep<2;rep++)for(auto&b:B){double s=dot(b,r);for(int k=0;k<M;k++)r[k]-=s*b[k];}double q=sqrt(dot(r,r));if(q<1e-13)break;for(auto&z:r)z/=q;B.push_back(r);HB.emplace_back();mul(B.back(),HB.back());}
 return E;}
int main(int ac,char**av){n=atoi(av[1]);J=atof(av[2]);int maxc=atoi(av[3]);boson=atoi(av[4]);mode=av[5][0];for(int i=6;i<ac;i++)Vp.push_back(atof(av[i]));if(Vp.empty())Vp.push_back(0);
 if(getenv("TP"))TP=atof(getenv("TP"));if(getenv("KX"))kx=atof(getenv("KX"));if(getenv("KY"))ky=atof(getenv("KY"));
 // seeds: all hole sets reachable as compact clusters, Neel background: holes in a (n<=2?3:3) box
 int box=n<=1?1:(n==2?4:3);vector<Site>all;for(int x=0;x<box;x++)for(int y=-box+1;y<box;y++)all.push_back({(s8)x,(s8)y});
 vector<int>id(n);Conf c;{vector<Site>pick;function<void(int)>*dummy=0;(void)dummy;}
 vector<int>st;long cnt=0;{ // combinations containing 0 as the smallest
  sort(all.begin(),all.end(),lt);vector<Site>a2;Site z={0,0};for(auto s:all)if(lt(z,s))a2.push_back(s);int m=a2.size();vector<int>p(n-1);for(int i=0;i<n-1;i++)p[i]=i;
  while(true){c.h[0]=z;for(int i=0;i<n-1;i++)c.h[i+1]=a2[p[i]];c.F.clear();S.add(c,key(c));cnt++;int i=n-2;while(i>=0&&p[i]==m-(n-1)+i)i--;if(i<0)break;p[i]++;for(int j=i+1;j<n-1;j++)p[j]=p[j-1]+1;}}
 psi.assign(S.size(),0);srand(5);for(auto&x:psi)x=0.2+rand()/(double)RAND_MAX*(boson?1:1)-(boson?0:0.7);
 double E=0,eps=0.05;build();E=solve(1e-5);
 while(S.size()<maxc&&eps>1e-7){int M=S.size();Conf o;int sg;for(int i=0;i<M&&S.size()<maxc;i++){double a=fabs(psi[i]);if(a<eps*0.3)continue;S.get(i,c);for(int h=0;h<n;h++)for(int e=0;e<ND;e++)if(hop(c,h,e,o,sg)){u64 k=key(o);if(S.m.count(k))continue;double d=diag(o)-E;if(d<0.3)d=0.3;if((e<4?a:a*fabs(TP))/d>eps)S.add(o,k);}}
  if(S.size()<M*1.15)eps*=0.6;if(S.size()==M)continue;psi.resize(S.size(),0);build();E=solve(1e-4);}
 E=solve(3e-6);
 if(getenv("VEND")){string t=getenv("VEND");for(size_t p=0;p<=t.size();){size_t q=t.find(',',p);if(q==string::npos)q=t.size();Vp[0]=atof(t.substr(p,q-p).c_str());p=q+1;int M=S.size();
   for(int i=0;i<M;i++){S.get(i,c);S.D[i]=diag(c);}E=solve(3e-6);double iv=0;for(int i=0;i<M;i++){S.get(i,c);double s=0;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)s+=1/hypot((double)c.h[a].x-c.h[b].x,(double)c.h[a].y-c.h[b].y);iv+=s*psi[i]*psi[i];}
   printf("n=%d J=%g V=%g K=%g%g conf=%d Evar=%.6f inv=%.4f (same space)\n",n,J,Vp[0],kx,ky,M,E,iv);}return 0;}
 // PT2
 double pt=0;{unordered_map<u64,pair<float,float>>acc;Conf o;int sg;int M=S.size();for(int i=0;i<M;i++){if(fabs(psi[i])<1e-6)continue;S.get(i,c);for(int h=0;h<n;h++)for(int e=0;e<ND;e++)if(nbr[(size_t)i*ND*n+ND*h+e]==0&&hop(c,h,e,o,sg)){u64 k=key(o);auto it=acc.find(k);if(it==acc.end())acc.emplace(k,make_pair((float)((e<4?-1:TP)*sg*psi[i]),(float)diag(o)));else it->second.first+=(e<4?-1:TP)*sg*psi[i];}
   struct rusage u;if((i&4095)==0){getrusage(RUSAGE_SELF,&u);if(u.ru_maxrss>600L*1000*1000){printf("MEMORY STOP in PT2\n");break;}}}
  for(auto&q:acc)pt-=q.second.first*q.second.first/(q.second.second-E);}
 // observables
 double w1=0,w2=0,w3=0,wr=0,rav=0,b0=0,inv=0;int M=S.size();for(int i=0;i<M;i++){double p=psi[i]*psi[i];S.get(i,c);if(c.F.empty())b0+=p;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){int dx=c.h[a].x-c.h[b].x,dy=c.h[a].y-c.h[b].y;int r2=dx*dx+dy*dy;if(r2==1)w1+=p;else if(r2==2)w2+=p;else if(r2==4)w3+=p;else wr+=p;rav+=p*sqrt((double)r2);inv+=p/sqrt((double)r2);}}
 struct rusage u;getrusage(RUSAGE_SELF,&u);
 if(getenv("DUMP")){FILE*f=fopen(getenv("DUMP"),"w");for(int i=0;i<M;i++){S.get(i,c);for(int a=0;a<n;a++)fprintf(f,"%d %d ",c.h[a].x,c.h[a].y);fprintf(f,"|");for(auto q:c.F)fprintf(f," %d %d",q.x,q.y);fprintf(f,"\n");}fclose(f);}
 printf("n=%d J=%g tp=%g V=%g K=%g%g conf=%d Evar=%.6f PT2=%.6f inv=%.6f rav=%.4f P1=%.4f neel=%.3f MB=%ld\n",n,J,TP,Vp[0],kx,ky,M,E,pt,inv,rav,w1,b0,u.ru_maxrss/1000000);}
