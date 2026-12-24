// PROGRAM A: lower bound for TWO holes in the t-J_z model (t=1), all spin states, every even torus L>=64 (Section 3 of the paper).
// Claim J:g:e   E_L(2)-E_L(0) >= 2J(1+g)+eta, eta=-e/10000, J in units of 1/1000.   w(c) = J b/2 - a J(1+g)/4 - eta.
// Outside the block S: a positive function phi with integer values, sum phi(c') <= w(c) phi(c): a table u on T, G(b) elsewhere; decided with 128-bit integers.
// Inside S: the matrix of the hops with their signs + diag(w - sum_{c' not in S} phi(c')/phi(c)) is >= 0 at the corners of an m-gon around |z_j|=1
// (Cholesky in double precision of the matrix minus 1e-6; the rounding bound (n+2)*2.4e-16*trace is printed).
// usage: bound_a nS nT m nS2 Q B h  JOB...     JOB = vJ:g:e  prove;  xJ:g:e  the same with one value of the table damaged (control, must be refused)
// needs LAPACK: macOS -framework Accelerate, elsewhere -llapack
#ifdef __APPLE__
#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>
typedef __LAPACK_int lint;
#else
typedef int lint;
extern "C" void dpotrf_(const char*,const int*,double*,const int*,int*);
#endif
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <string>
#include <set>
#include <unordered_map>
#include <array>
#include <algorithm>
#include <sys/resource.h>
using namespace std; typedef __int128 LL;
static double rssMB(){rusage r;getrusage(RUSAGE_SELF,&r);return r.ru_maxrss/
#ifdef __APPLE__
 1048576.0;}
#else
 1024.0;}
#endif
// ---------- rows for all spin states (window 64x64)
const int W=64;typedef array<signed char,8> D8;struct Rule{int a,b;D8 d;bool operator<(const Rule&o)const{return a!=o.a?a<o.a:b!=o.b?b<o.b:d<o.d;}};
static const int off[4]={1,W,-1,-W};static signed char val[W*W];static char inl[W*W];static int H[2],nh;static vector<int> L;static int BE=10;static long cnt;
static bool hole(int s){return s==H[0]||(nh==2&&s==H[1]);}
static Rule getrule(int b){Rule r;r.b=b;r.d.fill(99);r.a=0;int m=0;auto v=[&](int s){return val[s]==1?1:0;};for(int i=0;i<nh;i++)for(int k=0;k<4;k++){int x=H[i],y=x+off[k];if(hole(y)){r.a=1;continue;}int nd=1-v(y),D=0;for(int j=0;j<4;j++){int z=x+off[j];if(j!=k&&!hole(z))D+=v(z)!=nd;int w=y+off[j];if(w!=x&&!hole(w))D-=v(w)!=v(y);}r.d[m++]=D;}sort(r.d.begin(),r.d.end());return r;}
static set<Rule>*o0,*o4;static int rc[W],cc[W],nrc,hn;static size_t nst;static unordered_map<string,int> id;static long inT;
static string curkey(){vector<pair<int,int>> f;for(int s:L)if(val[s]==1)f.push_back({s%W-H[0]%W,s/W-H[0]/W});sort(f.begin(),f.end());string k;auto p=[&](int x,int y){k+=(char)(x+64);k+=(char)(y+64);};p(0,0);p(H[1]%W-H[0]%W,H[1]/W-H[0]/W);for(auto&q:f)p(q.first,q.second);return k;}
static vector<string> roots;static bool rootmode=false;static void leaf(int b){if(rootmode){roots.push_back(curkey());return;}cnt++;Rule r=getrule(b);if(o4)o4->insert(r);if(nh==2&&id.count(curkey())){inT++;return;}o0->insert(r);}
static void grow(size_t i,int b){if(i==L.size()){leaf(b);return;}int s=L[i];for(int v=0;v<2;v++){int e=0;for(int k=0;k<4;k++){int z=s+off[k];if(!hole(z)&&val[z]>=0)e+=val[z]!=v;}if(b+e>BE)continue;int h0=0;
   if(v){for(int k=0;k<4;k++)h0+=hole(s+off[k]);if(!rc[s/W]++)nrc++;if(!cc[s%W]++)nrc++;hn+=h0;if(i>=nst&&2*nrc-hn>BE){if(!--rc[s/W])nrc--;if(!--cc[s%W])nrc--;hn-=h0;continue;}}
   val[s]=v;size_t o=L.size();if(v)for(int k=0;k<4;k++){int z=s+off[k];if(!hole(z)&&!inl[z]){inl[z]=1;L.push_back(z);}}grow(i+1,b+e);while(L.size()>o){inl[L.back()]=0;L.pop_back();}val[s]=-1;if(v){if(!--rc[s/W])nrc--;if(!--cc[s%W])nrc--;hn-=h0;}}}
static void start(){memset(val,-1,sizeof val);memset(inl,0,sizeof inl);L.clear();for(int i=0;i<nh;i++)for(int k=0;k<4;k++){int y=H[i]+off[k];if(!hole(y)&&!inl[y]){inl[y]=1;L.push_back(y);}}size_t m=L.size();for(size_t q=0;q<m;q++)for(int k=0;k<4;k++){int y=L[q]+off[k];if(!hole(y)&&!inl[y]){inl[y]=1;L.push_back(y);}}nst=L.size();}
static void pats(set<Rule>&P){start();int m=L.size();vector<pair<int,int>> bd;for(int i=0;i<m;i++){int s=L[i];bool nx=false;for(int k=0;k<4;k++)if(hole(s+off[k]))nx=true;for(int k=0;k<4;k++){int z=s+off[k];if(hole(z)||!inl[z])continue;bool nz=false;for(int l=0;l<4;l++)if(hole(z+off[l]))nz=true;if((nx||nz)&&z>s)bd.push_back({s,z});}}
  for(long q=0;q<(1L<<m);q++){for(int i=0;i<m;i++)val[L[i]]=(q>>i)&1;int b=0;for(auto&p:bd)b+=val[p.first]!=val[p.second];P.insert(getrule(b));}}
const int BM=60;
// ---------- normal forms of two holes
typedef pair<int,int> P;struct C{P h[2];vector<P> s;};static const int DX[4]={1,0,-1,0},DY[4]={0,1,0,-1};
static string key(const C&c){string k;auto f=[&](P p){k+=(char)(p.first+64);k+=(char)(p.second+64);};f(c.h[0]);f(c.h[1]);for(auto&p:c.s)f(p);return k;}
static C dec(const string&k){C c;auto f=[&](size_t i){return P(k[2*i]-64,k[2*i+1]-64);};c.h[0]=f(0);c.h[1]=f(1);for(size_t i=2;i<k.size()/2;i++)c.s.push_back(f(i));return c;}
static bool has(const vector<P>&v,P p){return binary_search(v.begin(),v.end(),p);}
static int norm(C&c){int sg=1;if(c.h[1]<c.h[0]){swap(c.h[0],c.h[1]);sg=-1;}P s=c.h[0];for(auto&p:c.h){p.first-=s.first;p.second-=s.second;}for(auto&p:c.s){p.first-=s.first;p.second-=s.second;}sort(c.s.begin(),c.s.end());return sg;}
static int brk(const C&c){int b=0;for(auto&p:c.s)for(int d=0;d<4;d++){P q(p.first+DX[d],p.second+DY[d]);if(q!=c.h[0]&&q!=c.h[1]&&!has(c.s,q))b++;}return b;}
template<class F> static void hops(const string&k,F fn){C c=dec(k);for(int i=0;i<2;i++)for(int d=0;d<4;d++){P x=c.h[i],y(x.first+DX[d],x.second+DY[d]);if(y==c.h[1-i])continue;C e=c;bool dy=has(e.s,y);if(dy)e.s.erase(lower_bound(e.s.begin(),e.s.end(),y));else e.s.push_back(x);e.h[i]=y;int sg=norm(e);fn(key(e),sg,d);}}
struct Out{int b,a;vector<int> in,bo;};
int main(int ac,char**av){setvbuf(stdout,0,_IOLBF,0);int nS=atoi(av[1]),nT=atoi(av[2]),mg=atoi(av[3]),nS2=atoi(av[4]),Qr=atoi(av[5]),Br=atoi(av[6]),hr=atoi(av[7]);
  vector<string> ks;vector<int> lev;auto add=[&](const string&k,int l){if(id.count(k))return;id[k]=ks.size();ks.push_back(k);lev.push_back(l);};
  {C c;c.h[0]=P(0,0);c.h[1]=P(1,0);add(key(c),0);c.h[1]=P(0,1);add(key(c),0);}
  auto ball=[&](vector<int> fr,int n){for(int l=0;l<n;l++){vector<int> nw;for(int i:fr){string k=ks[i];hops(k,[&](const string&e,int,int){if(id.count(e))return;add(e,0);nw.push_back(ks.size()-1);});}fr=nw;}return fr;};
  vector<int> f1=ball({0,1},nS);if(nS2>=0){vector<int> z;int qq[4][2]={{1,1},{1,-1},{2,0},{0,2}};for(auto&q:qq){C c;c.h[0]=P(0,0);c.h[1]=P(q[0],q[1]);if(!id.count(key(c))){add(key(c),0);z.push_back(ks.size()-1);}}z=ball(z,nS2);f1.insert(f1.end(),z.begin(),z.end());}
  int NS=ks.size();ball(f1,nT-nS);size_t nball=ks.size();
  {vector<int> z;int c1=W*32+26;BE=Br;nh=2;H[0]=c1;for(int x=0;x<=Qr;x++)for(int y=-Qr;y<=Qr;y++){if(x+abs(y)>Qr||(x==0&&y<=0))continue;H[1]=c1+x+W*y;roots.clear();rootmode=true;start();grow(0,0);rootmode=false;for(auto&k:roots)if(!id.count(k)){add(k,0);z.push_back(ks.size()-1);}}BE=10;printf("ball %zu, new roots %zu\n",nball,z.size());ball(z,hr);}
  int N=ks.size();
  struct Hp{int j;signed char s,d;short b;};vector<vector<Hp>> nb(N);vector<int> bi(N),ai(N);vector<Out> os;unordered_map<string,int> oid;vector<int> oref;int ext=0;
  for(int i=0;i<N;i++){C c=dec(ks[i]);bi[i]=brk(c);ai[i]=abs(c.h[1].first)+abs(c.h[1].second)==1;for(auto&p:c.s)ext=max(ext,max(abs(p.first),abs(p.second)));ext=max(ext,max(abs(c.h[1].first),abs(c.h[1].second)));
    hops(ks[i],[&](const string&k,int sg,int d){auto it=id.find(k);if(it!=id.end()){nb[i].push_back({it->second,(signed char)sg,(signed char)d,(short)0});return;}int bb;auto jt=oid.find(k);if(jt==oid.end()){Out w;C e=dec(k);w.b=brk(e);w.a=abs(e.h[1].first)+abs(e.h[1].second)==1;hops(k,[&](const string&q,int,int){auto g=id.find(q);if(g!=id.end())w.in.push_back(g->second);else w.bo.push_back(brk(dec(q)));});bb=w.b;oid[k]=os.size();os.push_back(w);}else bb=os[jt->second].b;nb[i].push_back({-1,(signed char)sg,(signed char)d,(short)bb});});}
  {int m=0;for(int i=0;i<NS;i++)for(auto&h:nb[i])if(h.j<0)m++;if(m){printf("S touches the outside of T\n");return 1;}}
  oid.clear();printf("S %d (<=%d hops)  T %d (<=%d hops) extent %d  next to T: %zu  %.0f MB\n",NS,nS,N,nT,ext,os.size(),rssMB());
  // rows elsewhere
  int c0=W*32+26;set<Rule> one,onep;nh=1;H[0]=c0;cnt=0;o0=&one;o4=0;start();grow(0,0);printf("one hole: near sets %ld, rows %zu",cnt,one.size());pats(onep);printf(", patterns %zu\n",onep.size());
  auto comb=[&](set<Rule>&A,int lim){set<Rule> O;for(auto&r:A)for(auto&s:A){Rule q;q.a=0;q.b=r.b+s.b;if(q.b>lim)continue;for(int k=0;k<4;k++){q.d[k]=r.d[k];q.d[4+k]=s.d[k];}sort(q.d.begin(),q.d.end());O.insert(q);}return O;};
  set<Rule> R;auto exp0=[&](set<Rule>&A){for(auto&r:A)R.insert(r);};auto exp4=[&](set<Rule>&A){for(auto&r:A)for(int e=4;r.b+e<=BE;e+=2){Rule q=r;q.b+=e;R.insert(q);}};auto expp=[&](set<Rule>&A){for(auto&r:A)for(int b=max(BE+1,r.b);b<=BM+3;b++){Rule q=r;q.b=b;R.insert(q);}};
  {set<Rule> f=comb(one,BE),fp=comb(onep,BM+3);exp0(f);exp4(f);expp(fp);}
  nh=2;long ns=0;for(int x=1;x<=11;x++)for(int y=0;y<=x&&x+y<=11;y++){H[1]=c0+x+W*y;set<Rule> A,B,Q;o0=&A;o4=&B;cnt=0;start();grow(0,0);ns+=cnt;exp0(A);exp4(B);if(x+y<=4){pats(Q);expp(Q);}}
  vector<Rule> v(R.begin(),R.end());printf("two holes, distance <=11: near sets %ld, of these in T %ld; rows (a,b,D) in all %zu   %.0f MB\n",ns,inT,v.size(),rssMB());
  bool allok=true;
  for(int q=8;q<ac;q++){double J,g,et=0;long jj=0,gg=0,ee=0;bool dam=av[q][0]=='x',given=av[q][0]=='v'||dam;if(given){if(sscanf(av[q]+1,"%ld:%ld:%ld",&jj,&gg,&ee)!=3)return 1;J=jj/1000.;g=gg;et=-ee/1e4;}else return 1;
    auto w=[&](int b,int a,double eta){return J*b/2-a*J*(1+g)/4-eta;};
    // G at its own threshold
    vector<double> G(BM+16,1.0);double thr=-99;{double l=-12,h=0;for(int t=0;t<16;t++){double e=(l+h)/2;vector<double> F(BM+16,1.0);bool ok=true;double m=2;for(int it=0;it<240&&ok;it++){vector<double> X(BM+16,0);for(auto&r:v){if(r.b>BM)continue;double ww=w(r.b,r.a,e);if(ww<=0){ok=false;break;}double s=0;for(int k=0;k<8;k++)if(r.d[k]!=99)s+=F[max(r.b+r.d[k],0)];X[r.b]=max(X[r.b],s/ww);}for(int b=BM+1;b<BM+16;b++)X[b]=X[BM];m=0;for(int b=0;b<BM+16;b++){X[b]=(X[b]+F[b])/2;m=max(m,X[b]);}for(double&z:X)z=max(z/m,1e-9);F=X;}if(ok&&m<=1){l=e;G=F;}else h=e;}thr=l;}
    auto GG=[&](int b){return G[min(max(b,0),BM+15)];};
    // phi on S: lowest vector of T without signs; on T\S: solution of the row equations
    vector<int> uf(N);for(int i=0;i<N;i++)uf[i]=i;auto fd=[&](int i){while(uf[i]!=i)i=uf[i]=uf[uf[i]];return i;};for(int i=0;i<N;i++)for(auto&h:nb[i])if(h.j>=0)uf[fd(i)]=fd(h.j);for(int i=0;i<N;i++)uf[i]=fd(i);
    vector<double> ph(N,0),y(N),cm(N);int mb=0;for(int z:bi)mb=max(mb,z);double stp=min(0.08,0.9/(J*mb/2+1));for(int i=0;i<N;i++)ph[i]=exp(-0.4*bi[i]);for(int it=0;it<300;it++){double m=0;for(int i=0;i<N;i++){double s=0;for(auto&h:nb[i])if(h.j>=0)s+=ph[h.j];y[i]=ph[i]+stp*(s-(J*bi[i]/2-ai[i]*J*(1+g)/4)*ph[i]);y[i]=max(y[i],1e-17);}fill(cm.begin(),cm.end(),0);for(int i=0;i<N;i++)cm[uf[i]]=max(cm[uf[i]],y[i]);(void)m;for(int i=0;i<N;i++)ph[i]=y[i]/cm[uf[i]];}
    vector<double> phB=ph;
    auto build=[&](double eta,vector<double>&u,double&kap)->bool{ // u=u0+kap*u1
      vector<double> u0(N,0),u1(N,0);for(int i=0;i<NS;i++)u0[i]=phB[i];for(int t=0;t<2;t++){vector<double>&z=t?u1:u0;for(int it=0;it<500;it++){double ch=0;for(int i=N-1;i>=NS;i--){double s=0;for(auto&h:nb[i])s+=h.j>=0?z[h.j]:(t?GG(h.b):0);double n=s/(w(bi[i],ai[i],eta)-1e-4);if(w(bi[i],ai[i],eta)<=1e-3)return false;ch=max(ch,fabs(n-z[i])/(n+1e-30));z[i]=n;}if(ch<1e-10)break;if(it==499)return false;}}
      kap=0;for(auto&o:os){double sl=(w(o.b,o.a,eta)-1e-4)*GG(o.b),a0=0;for(int b:o.bo)sl-=GG(b);for(int j:o.in){sl-=u1[j];a0+=u0[j];}if(sl<=0)return false;kap=max(kap,a0/sl);}
      kap*=1.0001;u.resize(N);for(int i=0;i<N;i++)u[i]=u0[i]+kap*u1[i];for(int i=0;i<NS;i++)u[i]=phB[i];return true;};
    vector<vector<double>> mats;auto assemble=[&](const vector<double>&u,double eta,double t1,double t2,vector<double>&A,double shift){int n=2*NS;double rho=1/cos(M_PI/mg)*(1+1e-14);A.assign((size_t)n*n,0.0);double zr[4]={rho*cos(t1),rho*cos(t2),rho*cos(t1),rho*cos(t2)},zi[4]={rho*sin(t1),rho*sin(t2),-rho*sin(t1),-rho*sin(t2)};
      for(int i=0;i<NS;i++){double D=0;for(auto&h:nb[i]){if(h.j<NS){double re=-h.s*zr[(int)h.d],im=-h.s*zi[(int)h.d];A[i+(size_t)n*h.j]+=re;A[i+NS+(size_t)n*(h.j+NS)]+=re;A[i+(size_t)n*(h.j+NS)]-=im;A[i+NS+(size_t)n*h.j]+=im;}else D+=0;}
        for(auto&h:nb[i])if(h.j>=NS)D-=u[h.j]/u[i];double dg=D+w(bi[i],ai[i],eta)-shift;A[i+(size_t)n*i]+=dg;A[i+NS+(size_t)n*(i+NS)]+=dg;}};
    if(given){ // integers decide; q0=40000: w = q0*(J b/2 - a J(1+g)/4 - eta)
      vector<double> u;double kap;if(!build(et,u,kap)){printf("v J %ld g %ld e %ld  no positive function found: NOT PROVED\n",jj,gg,ee);allok=false;continue;}
      auto wi=[&](long b,long a)->LL{return (LL)20*jj*b-(LL)10*a*jj*(1+gg)+4*ee;};const LL q0=40000;
      vector<long long> U(N),Gi(BM+1);for(int i=0;i<N;i++)U[i]=llround(u[i]*(double)(1LL<<60));for(int b=0;b<=BM;b++)Gi[b]=llround(kap*G[b]*(double)(1LL<<60));auto gi=[&](int b){return (LL)Gi[min(b,BM)];};
      if(dam)U[NS]+=U[NS]/20;long f1=0,f2=0,f3=0,f0=0,f4=0;for(auto z:U)if(z<=0)f0++;for(auto z:Gi)if(z<=0)f0++;double sl=1e9;
      for(int i=NS;i<N;i++){LL t=0;for(auto&h:nb[i])t+=h.j>=0?(LL)U[h.j]:gi(h.b);if(q0*t>wi(bi[i],ai[i])*U[i])f1++;}
      for(auto&o:os){LL t=0;for(int j:o.in)t+=U[j];for(int b:o.bo)t+=gi(b);if(q0*t>wi(o.b,o.a)*gi(o.b))f2++;}
      for(auto&r:v){LL t=0;for(int k=0;k<8;k++)if(r.d[k]!=99){if(r.b+r.d[k]<0)f3++;else t+=gi(r.b+r.d[k]);}if(q0*t>wi(r.b,r.a)*gi(r.b))f3++;}
      if(q0*8>wi(BM+4,1))f4++;
      vector<double> Ud(U.begin(),U.end());long nc=0,fc=0;vector<double> A;double ld=0;
      for(int x=0;x<mg/2;x++)for(int y=0;y<mg/2;y++){int x2=mg/2-1-x,y2=mg/2-1-y;if(x2<x||(x2==x&&y2<y))continue;assemble(Ud,et,(2*x+1)*M_PI/mg,(2*y+1)*M_PI/mg,A,1e-6);double tr=0;for(int i=0;i<2*NS;i++)tr+=fabs(A[(size_t)i*(2*NS+1)]);ld=max(ld,tr);lint n=2*NS,info;dpotrf_("L",&n,A.data(),&n,&info);nc++;if(info)fc++;}
      double rb=(2*NS+2)*1.2e-16*ld*2;bool good=!f0&&!f1&&!f2&&!f3&&!f4&&!fc&&rb<5e-7&&N<100000000;allok&=good;
      printf("v J %ld/1000 g %ld eta -%ld/10000: E2-E0 >= %.4f  rows failed: table %ld next %ld rest %ld high %ld sign %ld; corners %ld failed %ld (rounding bound %.1e < shift 1e-6)  %s\n",jj,gg,ee,et+2*J*(1+g),f1,f2,f3,f4,f0,nc,fc,rb,good?"PROVED":"NOT PROVED");continue;}
  }
  printf("RESULT %s\n",allok?"True":"False");return allok?0:2;}
