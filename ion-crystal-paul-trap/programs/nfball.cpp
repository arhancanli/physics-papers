// PROGRAM A, part 2 (rigorous): averaged normal form with coefficients = balls in the Wiener algebra of pi-periodic functions.
// Only divisors 2m+k.beta with m!=0 occur. Output: bounds for |J-H2| and |dJ/dt| on {H2<=E}. usage: nfball IN n M E1 E2 ...
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <map>
#include <array>
#include <algorithm>
#include <sys/resource.h>
#include <unistd.h>
#include <string>
#pragma STDC FP_CONTRACT OFF
using namespace std; typedef double R; typedef array<signed char,6> Ex;
const R U=1.2e-16, INF=1+1e-8; int M,W; R be[3],dbe[3],Pe[3],Pn[3];
vector<vector<Ex>> mon; vector<map<Ex,int>> idx; vector<vector<R>> wt;
struct P{int d; vector<R> c,e; P(int d_=0):d(d_),c(mon[d_].size()*W,0.0),e(mon[d_].size(),0.0){} R*at(int i){return &c[(size_t)i*W];} const R*at(int i)const{return &c[(size_t)i*W];}};
void rss(){struct rusage u;getrusage(RUSAGE_SELF,&u); if(u.ru_maxrss>1500L*1024*1024){puts("MEMORY STOP");exit(9);}}
void refuse(){const char*h=getenv("STOPFILE");if(h&&*h&&access(h,F_OK)==0){puts("REFUSED: stop file");exit(75);} double l[1];getloadavg(l,1);if(l[0]>=48){puts("REFUSED: load");exit(75);}}
R l1(const R*a){R s=0;for(int u=0;u<W;u++)s+=fabs(a[u]);return s;}
struct Acc{vector<R> abs; vector<double> cnt; Acc(int n):abs(n,0.0),cnt(n,0.0){}};
// C += sum_i f_i [A_i,B_i]; close() adds the rounding errors
struct Sum{ P C; Acc a; Sum(int d):C(d),a(mon[d].size()){}
 void add(const P&A,R f){for(size_t i=0;i<A.e.size();i++){const R*x=A.at(i);R*c=C.at(i);for(int u=0;u<W;u++)c[u]+=f*x[u];C.e[i]+=fabs(f)*A.e[i];a.abs[i]+=fabs(f)*l1(x);a.cnt[i]+=1;}}
 void brk(const P&A,const P&B,R f){ int na=A.e.size(),nb=B.e.size(); vector<int>lo(na),hi(na),lb(nb),hb(nb); vector<R> sa(na),sb(nb); vector<vector<R>> suf(nb),pre(nb);
  auto rg=[&](const R*x,int&l,int&h){l=0;h=W-1;while(l<W&&x[l]==0)l++;while(h>=l&&x[h]==0)h--;};
  for(int i=0;i<na;i++){rg(A.at(i),lo[i],hi[i]);sa[i]=l1(A.at(i));} for(int k=0;k<nb;k++){const R*x=B.at(k);rg(x,lb[k],hb[k]);sb[k]=l1(x);suf[k].assign(W+1,0);pre[k].assign(W+1,0);for(int u=W-1;u>=0;u--)suf[k][u]=suf[k][u+1]+fabs(x[u]);for(int u=0;u<W;u++)pre[k][u+1]=pre[k][u]+fabs(x[u]);}
  for(int i=0;i<na;i++){const Ex&x=mon[A.d][i];if(sa[i]==0&&A.e[i]==0)continue;const R*pa=A.at(i);
   for(int k=0;k<nb;k++){const Ex&y=mon[B.d][k];if(sb[k]==0&&B.e[k]==0)continue; int w[3],any=0;for(int j=0;j<3;j++){w[j]=x[2*j]*y[2*j+1]-x[2*j+1]*y[2*j];any|=w[j];} if(!any)continue;
    const R*pb=B.at(k); R ov=0; R buf[64]; for(int u=0;u<W;u++)buf[u]=0;
    for(int u=lo[i];u<=hi[i];u++){R z=pa[u]; int v0=max(lb[k],M-u),v1=min(hb[k],W-1+M-u); for(int v=v0;v<=v1;v++)buf[u+v-M]+=z*pb[v]; if(u<M)ov+=fabs(z)*pre[k][M-u]; if(u>M)ov+=fabs(z)*suf[k][W+M-u];}
    R er=ov+sa[i]*B.e[k]+A.e[i]*sb[k]+A.e[i]*B.e[k], ab=sa[i]*sb[k];
    for(int j=0;j<3;j++)if(w[j]){Ex e;for(int q=0;q<6;q++)e[q]=x[q]+y[q];e[2*j]--;e[2*j+1]--;auto it=idx[C.d].find(e);if(it==idx[C.d].end()){puts("INDEX");exit(3);}int t=it->second;R ww=f*w[j];R*c=C.at(t);for(int u=0;u<W;u++)c[u]+=ww*buf[u];C.e[t]+=fabs(ww)*er;a.abs[t]+=fabs(ww)*ab;a.cnt[t]+=1;}}}}
 P close(){for(size_t i=0;i<C.e.size();i++)C.e[i]=(C.e[i]+(a.cnt[i]+W+8)*U*1.05*a.abs[i])*INF;return C;} };
void kb(const Ex&e,R&k,R&dk){int k1=e[0]-e[1],k2=e[2]-e[3],k3=e[4]-e[5];k=k1*be[0]+k2*be[1]+k3*be[2];dk=(abs(k1)*dbe[0]+abs(k2)*dbe[1]+abs(k3)*dbe[2]+(abs(k1)*be[0]+abs(k2)*be[1]+abs(k3)*be[2])*8*U)*INF;}
R nrm(const P&A){R s=0;for(size_t i=0;i<A.e.size();i++)s+=(l1(A.at(i))+A.e[i])*wt[A.d][i];return s*INF;}
R monw(const int*s,int d){R w=0;for(int j=0;j<3;j++)if(s[j])w+=0.5*s[j]*(log((R)s[j]/d)-log(be[j]-dbe[j]));return exp(w)*INF;}
// bound of sum_j |dA/dp_j| <= sum_j |P_j|(|A_eta|+|A_etabar|), homogeneous of degree d-1, on H2<=1
R gradp(const P&A){R s=0;for(size_t i=0;i<A.e.size();i++){const Ex&e=mon[A.d][i];R n=l1(A.at(i))+A.e[i];if(n==0)continue;int q[3]={e[0]+e[1],e[2]+e[3],e[4]+e[5]};for(int j=0;j<3;j++)if(q[j]){int p[3]={q[0],q[1],q[2]};p[j]--;s+=n*q[j]*Pn[j]*monw(p,A.d-1);}}return s*INF;}
int main(int c,char**v){ refuse(); FILE*f=fopen(v[1],"r"); int n=atoi(v[2]); int Mi; R gm,rho,gmax; if(fscanf(f,"%d %lf %lf %lf",&Mi,&gm,&rho,&gmax)!=4)return 2; M=atoi(v[3]); W=2*M+1; if(W>63||n<4||n>17)return 2;
 vector<vector<R>> X(3,vector<R>(W,0)); for(int j=0;j<3;j++){fscanf(f,"%lf%lf%lf%lf",&be[j],&dbe[j],&Pe[j],&Pn[j]);R o=0;for(int m=-Mi;m<=Mi;m++){R x;fscanf(f,"%lf",&x);if(abs(m)<=M)X[j][m+M]=x;else o+=fabs(x);}Pe[j]=(Pe[j]+o)*INF;}
 vector<R> hm(41),he(41); for(int l=3;l<=40;l++){int q;if(fscanf(f,"%d%lf%lf",&q,&hm[l],&he[l])!=3||q!=l)return 2;}
 int S=n-2,DM=2*S+2; mon.resize(DM+1);idx.resize(DM+1);wt.resize(DM+1);
 for(int d=0;d<=DM;d++)for(int a=0;a<=d;a+=2)for(int b=0;a+b<=d;b+=2){int g=d-a-b;int s[3]={a,b,g};R w=monw(s,max(d,1));for(int a1=0;a1<=a;a1++)for(int b1=0;b1<=b;b1++)for(int g1=0;g1<=g;g1++){Ex e={(signed char)a1,(signed char)(a-a1),(signed char)b1,(signed char)(b-b1),(signed char)g1,(signed char)(g-g1)};idx[d][e]=mon[d].size();mon[d].push_back(e);wt[d].push_back(w);}}
 // balls of functions of t
 struct F{vector<R>c;R e;}; auto L1=[&](const F&a){return l1(a.c.data());};
 auto mul=[&](const F&a,const F&b){F r{vector<R>(W,0),0};R ov=0;for(int u=0;u<W;u++)if(a.c[u]!=0)for(int w=0;w<W;w++){int t=u+w-M;R z=a.c[u]*b.c[w];if(t>=0&&t<W)r.c[t]+=z;else ov+=fabs(z);}R A=L1(a),B=L1(b);r.e=(ov+A*b.e+a.e*B+a.e*b.e+(W+4)*U*1.05*A*B)*INF;return r;};
 auto acc=[&](F&r,const F&a,R s){for(int u=0;u<W;u++)r.c[u]+=s*a.c[u];r.e=(r.e+fabs(s)*a.e+4*U*(L1(r)+fabs(s)*L1(a)))*INF;};
 vector<vector<vector<F>>> pw(3);F zero{vector<R>(W,0),0},one=zero;one.c[M]=1; for(int j=0;j<3;j++){F x{X[j],Pe[j]},xb{vector<R>(X[j].rbegin(),X[j].rend()),Pe[j]};pw[j].resize(n+1);pw[j][0]={one};for(int k=1;k<=n;k++){pw[j][k].assign(k+1,zero);for(int a=0;a<k;a++){acc(pw[j][k][a+1],mul(pw[j][k-1][a],x),1);acc(pw[j][k][a],mul(pw[j][k-1][a],xb),1);}}}
 // C(n,k) coefficients of |u|^l P_l: (-1)^k l!/((l-2k)! k!^2 4^k), exact in double for l<=17
 auto fac=[&](int m){R r=1;for(int i=2;i<=m;i++)r*=i;return r;};
 vector<P> V(S+1); for(int s=1;s<=S;s++){int l=s+2;V[s]=P(l); for(int k=0;2*k<=l;k++){R ck=(l%2?-1:1)*(k%2?-1:1)*fac(l)/(fac(l-2*k)*fac(k)*fac(k)*pow(4.0,k));
   for(int i=0;i<=k;i++){R bi=ck*fac(k)/(fac(i)*fac(k-i)); int A=2*i,B=2*(k-i),G=l-2*k; for(int a=0;a<=A;a++)for(int b=0;b<=B;b++){F r=mul(pw[0][A][a],pw[1][B][b]);for(int g=0;g<=G;g++){F t=mul(r,pw[2][G][g]);Ex e={(signed char)a,(signed char)(A-a),(signed char)b,(signed char)(B-b),(signed char)g,(signed char)(G-g)};int q=idx[l][e];
     // each monomial is hit exactly once
     R*z=V[s].at(q);R tt=L1(t);for(int u=0;u<W;u++)z[u]=bi*hm[l]*t.c[u];V[s].e[q]=(fabs(bi)*(hm[l]*t.e+he[l]*(tt+t.e))+30*U*fabs(bi)*hm[l]*tt)*INF;}}}}}
 vector<P> g(S+1),Z(S+1),B(S+1),C(S+1),J(S+1); vector<vector<P>> A(S+1,vector<P>(S+1)); R mind=1e9;
 for(int s=1;s<=S;s++){ for(int l=1;l<s;l++){int r=s-l;Sum T(s+2);for(int j=1;j<=r;j++)T.brk(g[j],A[l][r-j],(R)j/r);A[l][r]=T.close();}
  Sum TT(s+2);for(int j=1;j<s;j++)TT.brk(g[j],B[s-j],(R)j/s);P T=TT.close(); Sum Q(s+2);Q.add(V[s],1);for(int l=1;l<s;l++)Q.add(A[l][s-l],-1);Q.add(T,-1);P Psi=Q.close();
  g[s]=P(s+2);Z[s]=P(s+2);P C0(s+2); for(size_t i=0;i<Psi.e.size();i++){R k,dk;kb(mon[s+2][i],k,dk);R*p=Psi.at(i);
    R md=1e9;for(int m=-20;m<=20;m++)if(m)md=min(md,fabs(2*m+k)-dk*(1+1e-12)-1e-14); if(md<=0){printf("SMALL DIVISOR deg %d: %g dk %g RESULT FAIL\n",s+2,md,dk);return 1;} mind=min(mind,md);
    R eg=Psi.e[i]/md,ec=Psi.e[i]*(fabs(k)+dk)/md; for(int u=0;u<W;u++){int m=u-M;if(m==0){Z[s].at(i)[u]=p[u];continue;}if(p[u]==0)continue;R dv=2*m+k,ad=fabs(dv);g[s].at(i)[u]=p[u]/dv;C0.at(i)[u]=k*p[u]/dv;R w=fabs(p[u]);eg+=w*dk/(ad*(ad-dk))+4*U*w/ad;ec+=w*fabs(2.0*m)*dk/(ad*(ad-dk))+8*U*w*(fabs(k)+dk)/ad;}
    Z[s].e[i]=Psi.e[i];g[s].e[i]=eg*INF;C0.e[i]=ec*INF;}
  Sum b(s+2);b.add(T,1);b.add(Psi,1);b.add(Z[s],-1);B[s]=b.close(); Sum cc(s+2);cc.add(C0,1);for(int j=1;j<s;j++)cc.brk(g[j],C[s-j],(R)j/s);C[s]=cc.close(); A[s][0]=Z[s];
  Sum jj(s+2);jj.add(C[s],1);for(int l=1;l<=s;l++)jj.add(A[l][s-l],1);J[s]=jj.close();
  R er=0;for(size_t i=0;i<J[s].e.size();i++)er+=J[s].e[i]*wt[s+2][i]; printf("deg %d |V| %.4g |J| %.4g (ball part %.3g) mindiv %.4g\n",s+2,nrm(V[s]),nrm(J[s]),er,mind);fflush(stdout);rss();}
 vector<R> r(2*S+3,0); for(int d=S+1;d<=2*S;d++){Sum T(d+2);for(int l=1;l<=S;l++)if(d-l>=1&&d-l<=S)T.brk(J[l],V[d-l],1);P X2=T.close();r[d+2]=nrm(X2);R er=0;for(size_t i=0;i<X2.e.size();i++)er+=X2.e[i]*wt[d+2][i];printf("res deg %d: %.4g (ball part %.3g)\n",d+2,r[d+2],er);fflush(stdout);rss();}
 vector<R> nJ(S+1),gJ(S+1);for(int s=1;s<=S;s++){nJ[s]=nrm(J[s]);gJ[s]=gradp(J[s]);}
 R mxu=0,g0=0;for(int j=0;j<3;j++){mxu=max(mxu,Pn[j]/sqrt(be[j]-dbe[j]));g0=max(g0,Pn[j]*sqrt(be[j]+dbe[j]));}
 for(int q=4;q<c;q++){R E=atof(v[q]),s=0,lo=0,gp=2*g0*sqrt(E);for(int d=n+1;d<=2*S+2;d++)s+=r[d]*pow(E,d/2.0);for(int k=1;k<=S;k++){lo+=nJ[k]*pow(E,(k+2)/2.0);gp+=gJ[k]*pow(E,(k+1)/2.0);}
  R ru=2*mxu*sqrt(E)*INF,x=ru/(1-rho);if(x>0.5){printf("E %g radius too large\n",E);continue;} int N=n+1;R tail=gmax/((1-rho)*(1-rho))*pow(x,N-1)*((N+1)/(1-x)+x/((1-x)*(1-x)));
  R rate=(s+gp*tail)*INF; printf("E %.4g : |u|<= %.5g  kappa=|J-H2| <= %.5g*E  |dJ/dt| <= %.5g (poly %.3g, tail %.3g) = %.4g*E\n",E,ru,lo/E*INF,rate,s,gp*tail,rate/E);}
 printf("mindiv %.5g RESULT nfball n=%d OK\n",mind,n);
}
