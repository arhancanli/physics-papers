// Tests of Part I of the paper (Theorems 1, 2 and 7) with exact diagonalisation (Lanczos, floating point). Not a part of any proof.
// T1 all 65536 subsets of the 4x4 torus: static-hole lemma, upper bound, reflection inequality.  T2 rings: runs of occupied sites.  T3 operator inequality of Theorem 1 on tori in d = 1, 2, 3 and
// the energies at K = 8t and 7.6t.  T4 isotropic model.  T5 ground states above and at the threshold.  T6 free energy on a ring.  Z open clusters: states of energy zero at K = 8t.  PAIR two electrons on a ring.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <array>
#include <cmath>
#include <algorithm>
#include <map>
#include <random>
#include <functional>
#include <sys/resource.h>
using namespace std; typedef uint64_t u64; typedef vector<double> V;
static void mem(){ rusage r; getrusage(RUSAGE_SELF,&r); if(r.ru_maxrss/
#ifdef __APPLE__
1048576.
#else
1024.
#endif
>95.){printf("STOP memory %ld\n",(long)r.ru_maxrss);exit(3);} }
static int bad=0; static void chk(bool ok,const char*w){ if(!ok){bad++;printf("FAIL %s\n",w);} }
// smallest eigenvalue of a symmetric tridiagonal matrix by Sturm bisection
static double tri(const V&a,const V&b,int m){ double lo=1e300,hi=1e300;
  for(int i=0;i<m;i++){double r=(i?fabs(b[i-1]):0)+(i<m-1?fabs(b[i]):0);lo=min(lo,a[i]-r);hi=min(hi,a[i]);} hi+=1e-9;
  for(int k=0;k<200;k++){double x=(lo+hi)/2;int c=0;double q=1;for(int i=0;i<m;i++){q=a[i]-x-(i?b[i-1]*b[i-1]/q:0);if(q==0)q=1e-300;if(q<0){c++;break;}} if(c)hi=x;else lo=x;} return (lo+hi)/2;}
struct Csr{ vector<uint32_t> p,c; vector<float> v; V d; size_t n()const{return d.size();}
  void mul(const V&x,V&y)const{ for(size_t i=0;i<n();i++){double s=d[i]*x[i];for(uint32_t k=p[i];k<p[i+1];k++)s+=v[k]*x[c[k]];y[i]=s;} } };
static double lanczos(const Csr&A,V*gs=nullptr){ size_t n=A.n(); if(n==1){if(gs)*gs=V(1,1.0);return A.d[0];}
  auto run=[&](V&al,V&be,const V*co,V*out,int maxit){ mt19937 g(7); normal_distribution<double> N; V q(n),w(n),o(n,0.0);double s=0;for(auto&x:q){x=N(g);s+=x*x;}s=sqrt(s);for(auto&x:q)x/=s;
    double e=1e300,bp=0;int m=0; for(;m<maxit;m++){ if(out)for(size_t i=0;i<n;i++)(*out)[i]+=(*co)[m]*q[i]; A.mul(q,w);double a=0;for(size_t i=0;i<n;i++)a+=w[i]*q[i];
      double b=0;for(size_t i=0;i<n;i++){w[i]-=a*q[i]+bp*o[i];b+=w[i]*w[i];}b=sqrt(b); if(!out){al.push_back(a);be.push_back(b);} 
      if(!out&&(m%5==4||b<1e-10)){double en=tri(al,be,m+1);if(fabs(en-e)<1e-12*(1+fabs(en))||b<1e-10){m++;return m;}e=en;}
      if(b<1e-10){m++;break;} for(size_t i=0;i<n;i++){o[i]=q[i];q[i]=w[i]/b;} bp=b;} return m; };
  V al,be;int m=run(al,be,nullptr,nullptr,600);double e=tri(al,be,m);
  if(gs){ // eigenvector of the tridiagonal matrix by inverse iteration (dense Thomas with shift), then second pass
    V y(m,1.0);double sh=e-1e-9;for(int it=0;it<4;it++){V dd(m),r=y;dd[0]=al[0]-sh;for(int i=1;i<m;i++){double f=be[i-1]/dd[i-1];dd[i]=al[i]-sh-f*be[i-1];r[i]-=f*r[i-1];}
      y[m-1]=r[m-1]/dd[m-1];for(int i=m-2;i>=0;i--)y[i]=(r[i]-be[i]*y[i+1])/dd[i];double s=0;for(double x:y)s+=x*x;s=sqrt(s);for(auto&x:y)x/=s;}
    gs->assign(n,0.0);V a2,b2;run(a2,b2,&y,gs,m);double s=0;for(double x:*gs)s+=x*x;s=sqrt(s);for(auto&x:*gs)x/=s;} return e;}
struct Lat{ int n; vector<pair<int,int>> b; int d;
  Lat(vector<int> L){ n=1;for(int l:L)n*=l;d=L.size();for(int i=0;i<n;i++){int st=1,r=i;for(int l:L){int x=r%l;r/=l;b.push_back({i,i-x*st+((x+1)%l)*st});st*=l;}} } };
typedef pair<u64,u64> S2;
static vector<S2> basis(int n,int nu,int nd){ vector<S2> B; vector<u64> U,D; function<void(int,int,u64,vector<u64>&)> rec=[&](int i,int k,u64 m,vector<u64>&o){if(!k){o.push_back(m);return;}for(int j=i;j<=n-k;j++)rec(j+1,k-1,m|(1ull<<j),o);};
  rec(0,nu,0,U);rec(0,nd,0,D);for(u64 u:U)for(u64 d:D)if(!(u&d))B.push_back({u,d});sort(B.begin(),B.end());return B;}
static int sg(u64 m,int x,int y){int a=min(x,y),b=max(x,y);u64 w=((1ull<<b)-1)&~((2ull<<a)-1);return __builtin_popcountll(m&w)&1?-1:1;}
static void PB(const Lat&L,const S2&s,int&P,int&b){P=b=0;for(auto&e:L.b){int x=(s.first|s.second)>>e.first&1,y=(s.first|s.second)>>e.second&1;if(x!=y)P++;else if(x&&((s.first>>e.first&1)==(s.first>>e.second&1)))b++;}}
// H = -t hop + sum_bonds [J SzSz - (J g/4) nn] + flip (J/2) if iso;  then minus D = cN*N + cP*P + cb*b
static double E(const Lat&L,const vector<S2>&B,double t,double J,double g,bool iso,double cN,double cP,double cb,V*gs=nullptr){ Csr A;size_t n=B.size();A.p.push_back(0);
  for(size_t i=0;i<n;i++){u64 u=B[i].first,d=B[i].second;double di=0;for(auto&e:L.b){int x=e.first,y=e.second;int ux=u>>x&1,uy=u>>y&1,dx=d>>x&1,dy=d>>y&1;
      auto add=[&](S2 s,double v){size_t k=lower_bound(B.begin(),B.end(),s)-B.begin();A.c.push_back(k);A.v.push_back(v);};
      u64 f=(1ull<<x)|(1ull<<y); if((ux|dx)&&(uy|dy)){di+=(ux==uy?1:-1)*J/4-J*g/4; if(iso&&ux!=uy)add({u^f,d^f},-J/2*sg(u,x,y)*sg(d,x,y));}
      else if((ux|dx)!=(uy|dy)){ if(ux|uy)add({u^f,d},-t*sg(u,x,y)); else add({u,d^f},-t*sg(d,x,y)); } }
    int P,b;PB(L,B[i],P,b);int N=__builtin_popcountll(u)+__builtin_popcountll(d);A.d.push_back(di-cN*N-cP*P-cb*b);A.p.push_back(A.c.size());}
  mem();return lanczos(A,gs);}
static double spinE(const Lat&L,u64 A){ vector<int> s,id(L.n,-1);for(int i=0;i<L.n;i++)if(A>>i&1){id[i]=s.size();s.push_back(i);}int k=s.size();if(k<2)return 0;
  vector<pair<int,int>> b;for(auto&e:L.b)if(id[e.first]>=0&&id[e.second]>=0)b.push_back({id[e.first],id[e.second]});if(b.empty())return 0;
  vector<int> tab(1u<<k,-1);vector<uint32_t> B;for(uint32_t m=0;m<(1u<<k);m++)if(__builtin_popcount(m)==k/2){tab[m]=B.size();B.push_back(m);}
  Csr M;M.p.push_back(0);for(uint32_t m:B){double di=0;for(auto&e:b){if((m>>e.first&1)==(m>>e.second&1))di+=.25;else{di-=.25;M.c.push_back(tab[m^(1u<<e.first)^(1u<<e.second)]);M.v.push_back(.5);}}M.d.push_back(di);M.p.push_back(M.c.size());}
  return lanczos(M);}
static vector<double> jacobi(vector<V> a){int n=a.size();for(int sw=0;sw<60;sw++){double o=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)o+=a[i][j]*a[i][j];if(o<1e-20)break;for(int p=0;p<n;p++)for(int q=p+1;q<n;q++){if(fabs(a[p][q])<1e-15)continue;double th=(a[q][q]-a[p][p])/(2*a[p][q]),t=(th>=0?1:-1)/(fabs(th)+sqrt(th*th+1)),c=1/sqrt(t*t+1),s=t*c;for(int k=0;k<n;k++){double x=a[k][p],y=a[k][q];a[k][p]=c*x-s*y;a[k][q]=s*x+c*y;}for(int k=0;k<n;k++){double x=a[p][k],y=a[q][k];a[p][k]=c*x-s*y;a[q][k]=s*x+c*y;}}}V r;for(int i=0;i<n;i++)r.push_back(a[i][i]);return r;}
static int part1(){ setbuf(stdout,0);
 // ---- T1: every subset of the 4x4 torus
 { Lat L({4,4}); vector<int> cls(65536,-1);vector<double> Ec;vector<vector<int>> sym; int hol[16];
   for(int fx=0;fx<2;fx++)for(int fy=0;fy<2;fy++)for(int tr=0;tr<2;tr++)for(int a=0;a<4;a++)for(int c=0;c<4;c++){vector<int> p(16);for(int y=0;y<4;y++)for(int x=0;x<4;x++){int X=fx?3-x:x,Y=fy?3-y:y;if(tr)swap(X,Y);p[4*y+x]=4*((Y+c)%4)+(X+a)%4;}sym.push_back(p);}
   for(int A=0;A<65536;A++)if(cls[A]<0){int k=Ec.size();for(auto&p:sym){int B=0;for(int i=0;i<16;i++)if(A>>i&1)B|=1<<p[i];cls[B]=k;}Ec.push_back(spinE(L,A));} mem();
   auto Es=[&](int A){return Ec[cls[A]];}; double e=Es(65535)/16;auto per=[&](int A){int P=0;for(auto&b:L.b)P+=(A>>b.first&1)!=(A>>b.second&1);return P;};
   double sig[5];for(int m=0;m<=4;m++){int A=0;for(int i=0;i<4*m;i++)A|=1<<i;sig[m]=Es(A)/4-m*e;}
   double w1=1e9,w2=1e9,w3=1e9,wr=1e9,ratio=1e9;int arg=0,cnt=0;
   for(int A=0;A<65536;A++){int P=per(A),k=__builtin_popcount(A);double f=Es(A)-e*k;w1=min(w1,f);w2=min(w2,-f+fabs(e)*P/4);if(P&&f/P<ratio){ratio=f/P;arg=A;}
     // runs in both directions
     double r[2]={0,0};for(int dir=0;dir<2;dir++)for(int l=0;l<4;l++){int C=0;for(int i=0;i<4;i++)if(A>>(dir?4*l+i:4*i+l)&1)C|=1<<i; if(C==15||C==0)continue;for(int s=0;s<4;s++)if((C>>s&1)&&!(C>>((s+3)%4)&1)){int m=0;while(C>>((s+m)%4)&1)m++;r[dir]+=sig[m];}}
     w3=min(w3,f-max(r[0],r[1]));
     // reflection in the bond planes: x -> 2c+1-x
     for(int dir=0;dir<2;dir++)for(int c=0;c<2;c++){int Al=0,Ar=0;for(int y=0;y<4;y++)for(int x=0;x<4;x++){int z=dir?y:x;int zz=((2*c+1-z)%4+4)%4;bool left=((z-c-1+4)%4)<2;int src=4*y+x,img=dir?4*zz+x:4*y+zz;int inl=A>>(left?src:img)&1,inr=A>>(left?img:src)&1;if(inl)Al|=1<<src;if(inr)Ar|=1<<src;}
       wr=min(wr,Es(A)-(Es(Al)+Es(Ar))/2);chk(per(Al)+per(Ar)<=2*P,"perimeter");cnt++;}}
   printf("T1 classes %zu e_4=%.6f minLemma=%.2e minU=%.2e minRuns=%.2e minReflection=%.2e (%d cases)\n",Ec.size(),e,w1,w2,w3,wr,cnt);
   printf("T1 sigma(1,2,3)=%.4f %.4f %.4f  best static constant min f/P=%.4f at set %04x (P=%d,N=%d): J>=%.4f t; Theorem2' s_4/4=%.4f: J>=%.4f t\n",sig[1],sig[2],sig[3],ratio,arg,per(arg),__builtin_popcount(arg),1/(.125+ratio),min(sig[1],sig[2])/4,8/(1+2*min(sig[1],sig[2])));
   chk(w1>-1e-9&&w2>-1e-9&&w3>-1e-9&&wr>-1e-9,"T1");}
 // ---- T2: rings, runs of length m; minimum of sigma at m=2
 for(int L=4;L<=14;L+=2){Lat R({L});double e=spinE(R,(1ull<<L)-1)/L;double mn=1e9;int am=0;printf("T2 L=%d e=%.6f sigma:",L,e);for(int m=1;m<L;m++){double s=spinE(R,(1ull<<m)-1)-m*e;if(s<mn-1e-12){mn=s;am=m;}if(m<5)printf(" %.4f",s);}printf(" ... min at m=%d; 1D condition J>=t/(1/8+min/2)=%.4f t\n",am,1/(.125+mn/2));chk(am==2||(L==4),"T2");}
 printf("T2 limit: sigma(2)=2ln2-5/4=%.6f, J>=t/(ln2-1/2)=%.6f t; pair fails for J<sqrt(2/(ln2-1/2))=%.4f t\n",2*log(2)-1.25,1/(log(2)-.5),sqrt(2/(log(2)-.5)));
 // ---- T3: Ising, operator inequality and thresholds
 struct Sy{const char*nm;vector<int> L;int nmax;};vector<Sy> sys={{"ring6",{6},6},{"ring8",{8},8},{"4x4",{4,4},4},{"4x6",{4,6},3},{"4x4x4",{4,4,4},2}};
 for(auto&s:sys){Lat L(s.L);int d=L.d;double worst=1e9,le=1e9,below=1e9;int cases=0;
   for(int N=1;N<=s.nmax;N++){double e8=1e9,e7=1e9;for(int nd=0;2*nd<=N;nd++){auto B=basis(L.n,N-nd,nd);
      double par[4][3]={{2,1,0},{4,1,0},{10,.3,0},{3,-.5,0}};for(auto&q:par){double J=q[0],g=q[1],K=J*(1+g);double m=E(L,B,1,J,g,false,-d*K/4,K/8-1,J/2);worst=min(worst,m);cases++;}
      e8=min(e8,E(L,B,1,4,1,false,-2.0*d,0,0));e7=min(e7,E(L,B,1,3.8,1,false,-1.9*d,0,0));}
     le=min(le,e8);if(N==1)below=e7;printf("T3 %s N=%d: K=8t: E+2dtN=%.6f; K=7.6t: %.6f\n",s.nm,N,e8,e7);}
   printf("T3 %s min eig(H-D)=%.2e over %d cases\n",s.nm,worst,cases);chk(worst>-1e-8&&le>-1e-8&&below<0,s.nm);}
 // ---- T4: isotropic, at the thresholds of Theorem 2 and 2'
 {for(int l:{6,8}){Lat L({l});double e=spinE(L,(1ull<<l)-1)/l,s=spinE(L,3)-2*e,Jc=1/(.125+s/2);for(double J:{8.0,Jc,3.0}){double mn=1e9,op=1e9;for(int N=1;N<=l;N++)for(int nd=0;2*nd<=N;nd++){auto B=basis(l,N-nd,nd);mn=min(mn,E(L,B,1,J,1,true,J*(e-.25),0,0));op=min(op,E(L,B,1,J,1,true,J*(e-.25),J*(.125+s/2)-1,0));}
      printf("T4 ring%d J=%.4f min_N[E(N)-N e(1)]=%.6f  min eig(H-D')=%.2e\n",l,J,mn,op);chk(op>-1e-8,"T4 op");if(J>=Jc-1e-9)chk(mn>-1e-8,"T4");}}
  Lat L({4,4});double e=spinE(L,65535)/16,s=1e9;{s=min(spinE(L,0xf)/4-e,spinE(L,0xff)/4-2*e);}double Jc=8/(1+2*s);for(double J:{8.0,Jc,4.0,3.3})for(int N=1;N<=4;N++){double mn=1e9,op=1e9;for(int nd=N/2;nd<=N/2;nd++){auto B=basis(16,N-nd,nd);mn=min(mn,E(L,B,1,J,1,true,J*(e-.5),0,0));op=min(op,E(L,B,1,J,1,true,J*(e-.5),J*(.125+s/4)-1,0));}
      printf("T4 4x4 J=%.4f N=%d E(N)-N e(1)=%.6f min eig(H-D')=%.2e\n",J,N,mn,op);chk(op>-1e-8,"T4 4x4 op");if(J>=Jc-1e-9)chk(mn>-1e-8,"T4 4x4");}}
 // ---- T5: Theorem 3 constants on ground states; K=8t on a ring: homogeneous ground state
 {Lat L({4,4});int Pmin[17]={0,4,6,8,8};for(double J:{4.4,6.0,12.0})for(int N=2;N<=4;N++){auto B=basis(16,N-N/2,N/2);V gs;double en=E(L,B,1,J,1,false,0,0,0,&gs),aP=0,ab=0;for(size_t i=0;i<B.size();i++){int P,b;PB(L,B[i],P,b);aP+=gs[i]*gs[i]*P;ab+=gs[i]*gs[i]*b;}double K=2*J;chk(aP<=K/(K-8)*Pmin[N]+1e-7&&ab<=K/(4*J)*Pmin[N]+1e-7,"T5");printf("T5 J=%.1f N=%d E=%.5f <P>=%.4f <= %.4f, <b>=%.5f <= %.4f\n",J,N,en,aP,K/(K-8)*Pmin[N],ab,K/(4*J)*Pmin[N]);}
  Lat R({8});auto B=basis(8,2,2);V gs;double en=E(R,B,1,4,1,false,0,0,0,&gs);double mx=0,mi=1,o=0;int k=0;for(size_t i=0;i<B.size();i++){int P,b;PB(R,B[i],P,b);double p=gs[i]*gs[i];if(p>1e-12){k++;mx=max(mx,p);mi=min(mi,p);}if(b)o+=p;}printf("T5 ring8 N=4 K=8t: E=%.8f (=-2tN), %d configurations with weight, max/min weight %.6f, weight with b>0 %.1e\n",en,k,mx/mi,o);}
 // ---- T6: Theorem 4 in finite volume, ring of 6 and all N, full spectrum
 {Lat L({6});double w=1e9,up=1e9;for(double J:{4.5,6.0,10.0})for(double T:{.2,.5,1.,3.,10.}){double K=2*J,c0=min(K/8-1,J/2),a=exp(-c0/T),q=1+2*a,r=1-a;for(int N=0;N<=6;N++){double Z=0;for(int nd=0;nd<=N;nd++){auto B=basis(6,N-nd,nd);size_t n=B.size();vector<V> M(n,V(n,0.));for(size_t i=0;i<n;i++){u64 u=B[i].first,d=B[i].second;for(auto&e:L.b){int x=e.first,y=e.second;bool ox=(u|d)>>x&1,oy=(u|d)>>y&1;u64 f=(1ull<<x)|(1ull<<y);if(ox&&oy)M[i][i]+=((u>>x&1)==(u>>y&1)?0:-J/2);else if(ox!=oy){S2 s=((u&f)?S2(u^f,d):S2(u,d^f));size_t k=lower_bound(B.begin(),B.end(),s)-B.begin();M[i][k]-=(u&f)?sg(u,x,y):sg(d,x,y);}}}
       for(double ev:jacobi(M))Z+=exp(-(ev+K/4*N)/T);} double bnd=log(pow(q,6)+2*pow(r,6));w=min(w,bnd-log(Z));int P=(N==0||N==6)?0:2;up=min(up,log(Z)+K/8*P/T);}}
  printf("T6 min(log bound - log Z)=%.4f, min(log Z + K P_min/8T)=%.4f\n",w,up);chk(w>-1e-9&&up>-1e-9,"T6");}
 rusage r;getrusage(RUSAGE_SELF,&r);printf("failures %d\n",bad);return bad;}
static Lat open2(int a,int b){Lat L({4});L.n=a*b;L.d=2;L.b.clear();for(int y=0;y<b;y++)for(int x=0;x<a;x++){if(x+1<a)L.b.push_back({y*a+x,y*a+x+1});if(y+1<b)L.b.push_back({y*a+x,y*a+a+x});}return L;}
static int part2(){
 for(auto s:vector<pair<int,int>>{{3,2},{3,3},{4,3},{9,1}}){Lat L=open2(s.first,s.second);printf("Z open %dx%d zero-energy sectors (Nup,Ndn):",s.first,s.second);double gap=1e9;for(int N=0;N<=L.n;N++)for(int nd=0;nd<=N/2;nd++){auto B=basis(L.n,N-nd,nd);if(B.size()>20000)continue;double e=E(L,B,1,0,0,false,0,-1,-1);if(fabs(e)<1e-8)printf(" (%d,%d)",N-nd,nd);else gap=min(gap,e);}printf("  smallest other value %.4f\n",gap);}
 for(double J:{3.0,3.2,3.2179,3.3,4.0}){double v[3];int c=0;for(int l:{12,24,48}){Lat L({l});v[c++]=E(L,basis(l,1,1),1,J,1,true,0,0,0);}printf("PAIR J=%.4f E_2(L=12,24,48)=%.5f %.5f %.5f formula -J-4/J=%.5f, 2e(1)=%.5f\n",J,v[0],v[1],v[2],-J-4/J,-2*J*log(2));}
 rusage r;getrusage(RUSAGE_SELF,&r);(void)r;return 0;}
int main(){int x=part1();x+=part2();printf("RESULT %s\n",x?"False":"True");return x?2:0;}
