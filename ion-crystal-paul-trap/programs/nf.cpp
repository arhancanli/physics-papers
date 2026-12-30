// Floating point exploration: averaged normal form (only rf divisors), formal integral J of degree n, residual norms on H2<=E
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <map>
#include <array>
#include <algorithm>
#include <sys/resource.h>
using namespace std; typedef double R; typedef array<signed char,6> Ex;
int M,W; R be[3];
vector<vector<Ex>> mon; vector<map<Ex,int>> idx;
struct P{int d; vector<R> c; P(int d_=0):d(d_),c(mon[d_].size()*W,0.0){} R*at(int i){return &c[i*W];} const R*at(int i)const{return &c[i*W];}};
void rss(){struct rusage u;getrusage(RUSAGE_SELF,&u); if(u.ru_maxrss>1200L*1024*1024){puts("MEMORY STOP");exit(9);}}
// [A,B]=sum_j dA/deta_j dB/detabar_j - dA/detabar_j dB/deta_j
void rng(const P&A,vector<int>&lo,vector<int>&hi){int n=mon[A.d].size();lo.assign(n,1);hi.assign(n,0);for(int i=0;i<n;i++){const R*a=A.at(i);int l=0,h=W-1;while(l<W&&fabs(a[l])<1e-40)l++;while(h>=l&&fabs(a[h])<1e-40)h--;lo[i]=l;hi[i]=h;}}
void brk(P&C,const P&A,const P&B,R f){ vector<int>la,ha,lb,hb;rng(A,la,ha);rng(B,lb,hb);
 for(size_t i=0;i<mon[A.d].size();i++){ if(la[i]>ha[i])continue; const Ex&a=mon[A.d][i];
  for(size_t k=0;k<mon[B.d].size();k++){ if(lb[k]>hb[k])continue; const Ex&b=mon[B.d][k];
   for(int j=0;j<3;j++){ int w=a[2*j]*b[2*j+1]-a[2*j+1]*b[2*j]; if(!w)continue; Ex e; for(int q=0;q<6;q++)e[q]=a[q]+b[q]; e[2*j]--;e[2*j+1]--; 
    R*c=C.at(idx[C.d][e]); const R*pa=A.at(i),*pb=B.at(k); R ww=f*w;
    for(int u=la[i];u<=ha[i];u++){R x=ww*pa[u]; int v0=max(lb[k],M-u),v1=min(hb[k],W-1+M-u); for(int v=v0;v<=v1;v++) c[u+v-M]+=x*pb[v];}}}}}
void add(P&C,const P&A,R f){for(size_t i=0;i<C.c.size();i++)C.c[i]+=f*A.c[i];}
R kb(const Ex&e){return (e[0]-e[1])*be[0]+(e[2]-e[3])*be[1]+(e[4]-e[5])*be[2];}
// sup of |poly| on sum be|eta|^2<=1, monomial by monomial
vector<vector<R>> wt;
R nrm(const P&A){R s=0;for(size_t i=0;i<mon[A.d].size();i++){R t=0;const R*a=A.at(i);for(int u=0;u<W;u++)t+=fabs(a[u]);s+=t*wt[A.d][i];}return s;}
int main(int c,char**v){ FILE*f=fopen(v[1],"r"); int n=atoi(v[2]); int Mi; fscanf(f,"%d",&Mi); M=atoi(v[3]); W=2*M+1;
 vector<vector<R>> X(3,vector<R>(W,0)); for(int j=0;j<3;j++){fscanf(f,"%lf",&be[j]);for(int m=-Mi;m<=Mi;m++){R x;fscanf(f,"%lf",&x);if(abs(m)<=M)X[j][m+M]=x;}}
 int DM=2*n; vector<vector<R>> hz(DM+1); for(int l=3;l<=40;l++){int q;fscanf(f,"%d",&q);vector<R>h(W,0);for(int m=0;m<=2*Mi;m++){R x;fscanf(f,"%lf",&x);if(m<=M){h[M+m]=x;h[M-m]=x;}} if(l<=DM)hz[l]=h;}
 mon.resize(DM+1);idx.resize(DM+1);wt.resize(DM+1);
 for(int d=0;d<=DM;d++){for(int a=0;a<=d;a+=2)for(int b=0;a+b<=d;b+=2){int g=d-a-b;for(int a1=0;a1<=a;a1++)for(int b1=0;b1<=b;b1++)for(int g1=0;g1<=g;g1++){Ex e={(signed char)a1,(signed char)(a-a1),(signed char)b1,(signed char)(b-b1),(signed char)g1,(signed char)(g-g1)};idx[d][e]=mon[d].size();mon[d].push_back(e);
   R w=0;int s[3]={a,b,g};for(int j=0;j<3;j++)if(s[j])w+=0.5*s[j]*(log((R)s[j]/d)-log(be[j]));wt[d].push_back(exp(w));}}}
 // powers of x_j: pw[j][k][a] Fourier: coefficient of eta^a etabar^(k-a)
 auto conv=[&](const vector<R>&a,const vector<R>&b){vector<R>r(W,0);for(int u=0;u<W;u++)if(a[u]!=0)for(int v=max(0,M-u);v<W&&u+v-M<W;v++)r[u+v-M]+=a[u]*b[v];return r;};
 vector<vector<vector<vector<R>>>> pw(3); for(int j=0;j<3;j++){vector<R>Xb(X[j].rbegin(),X[j].rend());pw[j].resize(n+1);vector<R>one(W,0);one[M]=1;pw[j][0]={one};for(int k=1;k<=n;k++){pw[j][k].assign(k+1,vector<R>(W,0));for(int a=0;a<k;a++){auto r=conv(pw[j][k-1][a],X[j]);auto s=conv(pw[j][k-1][a],Xb);for(int u=0;u<W;u++){pw[j][k][a+1][u]+=r[u];pw[j][k][a][u]+=s[u];}}}}
 int S=n-2; vector<P> V(S+1); for(int s=1;s<=S;s++){int l=s+2;V[s]=P(l);
  for(int k=0;2*k<=l;k++){R ck=(l%2?-1:1)*(k%2?-1:1)*exp(lgamma(l+1)-lgamma(l-2*k+1)-2*lgamma(k+1)-k*log(4.0));
   for(int i=0;i<=k;i++){R bi=ck*exp(lgamma(k+1)-lgamma(i+1)-lgamma(k-i+1)); int A=2*i,B=2*(k-i),G=l-2*k;
    for(int a=0;a<=A;a++)for(int b=0;b<=B;b++){auto r=conv(pw[0][A][a],pw[1][B][b]);for(int g=0;g<=G;g++){auto t=conv(conv(r,pw[2][G][g]),hz[l]);Ex e={(signed char)a,(signed char)(A-a),(signed char)b,(signed char)(B-b),(signed char)g,(signed char)(G-g)};R*q=V[s].at(idx[l][e]);for(int u=0;u<W;u++)q[u]+=bi*t[u];}}}}}
 vector<P> g(S+1),Z(S+1),B(S+1),C(S+1),J(S+1); vector<vector<P>> A(S+1,vector<P>(S+1)); R mind=1e9;Ex me{};int mm=0;
 for(int s=1;s<=S;s++){ for(int l=1;l<s;l++){int r=s-l;A[l][r]=P(s+2);for(int j=1;j<=r;j++)brk(A[l][r],g[j],A[l][r-j],(R)j/r);} P Psi=V[s]; for(int l=1;l<s;l++)add(Psi,A[l][s-l],-1); P T(s+2); for(int j=1;j<s;j++)brk(T,g[j],B[s-j],(R)j/s); add(Psi,T,-1);
  g[s]=P(s+2);Z[s]=P(s+2);C[s]=P(s+2); for(size_t i=0;i<mon[s+2].size();i++){R k=kb(mon[s+2][i]);R*p=Psi.at(i);for(int u=0;u<W;u++){if(u==M)Z[s].at(i)[u]=p[u];else{R dv=2*(u-M)+k; if(fabs(p[u])>1e-30&&fabs(dv)<mind){mind=fabs(dv);me=mon[s+2][i];mm=u-M;} g[s].at(i)[u]=p[u]/dv; C[s].at(i)[u]=k*p[u]/dv;}}}
  B[s]=T; add(B[s],Psi,1);add(B[s],Z[s],-1); for(int j=1;j<s;j++)brk(C[s],g[j],C[s-j],(R)j/s);
  A[s][0]=Z[s];
  J[s]=C[s]; for(int l=1;l<=s;l++)add(J[s],A[l][s-l],1);
  printf("deg %d |V| %.4g |Z| %.4g |g| %.4g |J| %.4g mindiv %.4g\n",s+2,nrm(V[s]),nrm(Z[s]),nrm(g[s]),nrm(J[s]),mind); fflush(stdout); rss();}
 if(getenv("DUMPJ")){FILE*o=fopen(getenv("DUMPJ"),"w");for(int s=1;s<=S;s++)for(size_t i=0;i<mon[s+2].size();i++)for(int u=0;u<W;u++)if(J[s].at(i)[u]!=0){const Ex&e=mon[s+2][i];fprintf(o,"%d %d %d %d %d %d %d %d %.17g\n",s+2,e[0],e[1],e[2],e[3],e[4],e[5],u-M,J[s].at(i)[u]);}fclose(o);}
 // check: DJ_s + {J_s',V} = 0 at low order
 for(int s=1;s<=S;s++){P T(s+2);for(int l=1;l<s;l++)brk(T,J[l],V[s-l],1);for(size_t i=0;i<mon[s+2].size();i++){R k=kb(mon[s+2][i]);for(int u=0;u<W;u++)T.at(i)[u]+=(2*(u-M)+k)*J[s].at(i)[u]-0*k;} 
   // plus {J_0,V_s}: J_0=sum be|eta|^2 : [J0,V]= -k V
   for(size_t i=0;i<mon[s+2].size();i++){R k=kb(mon[s+2][i]);for(int u=0;u<W;u++)T.at(i)[u]+=-k*V[s].at(i)[u];}
   printf("defect deg %d: %.3g\n",s+2,nrm(T));}
 vector<R> r(2*S+3,0); for(int d=S+1;d<=2*S;d++){P T(d+2);for(int l=1;l<=S;l++)if(d-l>=1&&d-l<=S)brk(T,J[l],V[d-l],1); r[d+2]=nrm(T);} 
 // also {J_0,V_l}? J_0 and V_l,l>S: tail, ignored here
 for(int d=n+1;d<=2*S+2;d++)printf("res deg %d: %.4g\n",d,r[d]);
 for(double eps:{0.01,0.02,0.03,0.05,0.07,0.1,0.15}){R E=0.5*be[2]*be[2]*eps*eps,s=0;for(int d=n+1;d<=2*S+2;d++)s+=r[d]*pow(E,d/2.0);R lo=0;for(int q=1;q<=S;q++)lo+=nrm(J[q])*pow(E,q/2.0);printf("eps %.3f E %.3g |J-H2|/H2 <= %.3g rate/E %.4g\n",eps,E,lo,s/E);}
 printf("mindiv %.5g at (%d,%d)(%d,%d)(%d,%d) m=%d\n",mind,me[0],me[1],me[2],me[3],me[4],me[5],mm);
}
