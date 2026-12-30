// PROGRAM B, part 2 (rigorous, written separately): successive canonical transformations exp(L_g3) exp(L_g4)... (not the triangle of program A),
// every Fourier coefficient has its own radius, plus one l1 number for the modes beyond MM. usage: b_normal IN n MM mode E1 E2 ...
// mode 0: only rf divisors (energy theorem). mode 1: n=4, all nonresonant cubic terms removed too: prints the twist matrix with radii and the divisors up to order 4.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <unordered_map>
#include <cstdint>
#include <unistd.h>
#include <sys/resource.h>
#include <string>
using namespace std; typedef uint32_t Key; const double u0=1.2e-16, G=1+1e-9; int MM,L; double b[3],rb[3]; bool scaled=false; double sg[3]={1,1,1},rsg[3]={0,0,0}; // mode 1: eta'=s eta, P with c_0=1, bracket_j times s_j^2 = 1/(2S_j) = sg_j +- rsg_j

struct V{double c,r;}; // midpoint, radius
static inline V mulV(V a,V d){double p=a.c*d.c;return {p,(fabs(a.c)*d.r+a.r*fabs(d.c)+a.r*d.r+2*u0*fabs(p))*(1+1e-14)};}
Key key(const int*e){Key k=0;for(int i=0;i<6;i++)k|=(Key)e[i]<<(5*i);return k;} void un(Key k,int*e){for(int i=0;i<6;i++)e[i]=(k>>(5*i))&31;}
struct T{vector<double> c,r;double t; T():c(L,0.0),r(L,0.0),t(0){}}; // trigonometric sum with modes -MM..MM plus an arbitrary rest function of l1 norm <= t (any mode, also m=0)
double na(const T&x){double s=0;for(int i=0;i<L;i++)s+=fabs(x.c[i])+x.r[i];return s*G;}
T prod(const T&x,const T&y){T z;double o=0;for(int i=0;i<L;i++){double a=x.c[i],ra=x.r[i];if(a==0&&ra==0)continue;for(int j=0;j<L;j++){double d=y.c[j],rd=y.r[j];if(d==0&&rd==0)continue;int k=i+j-MM;double p=a*d,q=fabs(a)*rd+ra*fabs(d)+ra*rd;if(k>=0&&k<L){z.c[k]+=p;z.r[k]+=q+(L+4)*u0*fabs(p);}else o+=fabs(p)+q;}}z.t=(o+na(x)*y.t+x.t*na(y)+x.t*y.t)*G;for(int k=0;k<L;k++)z.r[k]*=G;return z;}
struct Poly{unordered_map<Key,T> m;};
void axpy(Poly&A,const Poly&B,double f){for(auto&kv:B.m){T&t=A.m[kv.first];for(int i=0;i<L;i++){double p=f*kv.second.c[i];t.c[i]+=p;t.r[i]=(t.r[i]+fabs(f)*kv.second.r[i]+3*u0*(fabs(p)+fabs(t.c[i])))*(1+1e-14);}t.t=(t.t+fabs(f)*kv.second.t)*G;}} // f=k/(k+1), 1/(k+1): its own rounding (relative u0) is in the 2 u0 |p|
// A += f*[X,Y], [X,Y]=sum_j X_{eta_j}Y_{etabar_j}-X_{etabar_j}Y_{eta_j}
void bracket(Poly&A,const Poly&X,const Poly&Y,double f){unordered_map<Key,vector<double>> cnt;for(auto&p:X.m){int e[6];un(p.first,e);for(auto&q:Y.m){int d[6];un(q.first,d);int w[3];bool ok=false;for(int j=0;j<3;j++){w[j]=e[2*j]*d[2*j+1]-e[2*j+1]*d[2*j];ok|=w[j]!=0;}if(!ok)continue;T z=prod(p.second,q.second);
  for(int j=0;j<3;j++)if(w[j]){int g[6];for(int i=0;i<6;i++)g[i]=e[i]+d[i];g[2*j]--;g[2*j+1]--;T&t=A.m[key(g)];double s=f*w[j],as=fabs(s),rs=0;if(scaled){rs=as*rsg[j]*G;s*=sg[j];as=fabs(s)*G;}for(int i=0;i<L;i++){double v=s*z.c[i];t.c[i]+=v;t.r[i]+=as*z.r[i]+rs*(fabs(z.c[i])+z.r[i])+3*u0*(fabs(v)+fabs(t.c[i]));}t.t+=(as+rs)*z.t;}}}
 for(auto&kv:A.m){for(int i=0;i<L;i++)kv.second.r[i]*=G;kv.second.t*=G;}}
double sup(Key k,double shift=0){int e[6];un(k,e);int d=0;for(int i=0;i<6;i++)d+=e[i];double w=1;for(int j=0;j<3;j++){int s=e[2*j]+e[2*j+1];if(s)w*=pow((double)s/d/(b[j]-rb[j]),s/2.0);}return w*G;}
double norm(const Poly&A){double s=0;for(auto&kv:A.m)s+=(na(kv.second)+kv.second.t)*sup(kv.first);return s*G;}
void guard(){struct rusage r;getrusage(RUSAGE_SELF,&r);if(r.ru_maxrss>2500L*1024*1024){puts("MEMORY STOP");exit(9);}}
int main(int ac,char**av){const char*h=getenv("STOPFILE");if(h&&*h&&access(h,F_OK)==0){puts("REFUSED: stop file");return 75;}double l[1];getloadavg(l,1);if(l[0]>=48){puts("REFUSED: load");return 75;}
 FILE*f=fopen(av[1],"r");int n=atoi(av[2]);MM=atoi(av[3]);L=2*MM+1;int mode=atoi(av[4]);double d0,x0,am,ar;int M;if(fscanf(f,"%lf%lf%lf%lf%d",&d0,&x0,&am,&ar,&M)!=5||M>MM||n>17)return 2;d0+=x0;
 T P[3],Pb[3];double Pn[3];for(int j=0;j<3;j++){double t;if(fscanf(f,"%lf%lf%lf",&b[j],&rb[j],&t)!=3)return 2;P[j].t=Pb[j].t=t;for(int m=-M;m<=M;m++){double c,r;if(fscanf(f,"%lf%lf",&c,&r)!=2)return 2;P[j].c[MM+m]=c;P[j].r[MM+m]=r;Pb[j].c[MM-m]=c;Pb[j].r[MM-m]=r;}Pn[j]=(na(P[j])+t)*G;}
 if(mode==1){scaled=true;}
 vector<T> zp(41);for(int k=3;k<=40;k++){double c,r,c1,r1,t;if(fscanf(f,"%lf%lf%lf%lf%lf",&c,&r,&c1,&r1,&t)!=5)return 2;zp[k].c[MM]=c;zp[k].r[MM]=r;zp[k].c[MM+1]=zp[k].c[MM-1]=c1;zp[k].r[MM+1]=zp[k].r[MM-1]=r1;zp[k].t=t;}
 if(mode==1)for(int j=0;j<3;j++)if(fscanf(f,"%lf%lf",&sg[j],&rsg[j])!=2||!(sg[j]>rsg[j]))return 2;
 int S=n-2; // V_l: solid harmonics R_l=|u|^l P_l by the integer recursion S_l=l! R_l, S_{l+1}=(2l+1) z S_l - l^2 r^2 S_{l-1} (exact, 128 bit)
 typedef unordered_map<Key,__int128> Real; auto mk=[](int a,int c,int g){int e[6]={a,c,g,0,0,0};return key(e);}; vector<Real> Rl(n+2);Rl[0][mk(0,0,0)]=1;Rl[1][mk(0,0,1)]=1;
 for(int k=1;k<=n;k++){Real z;for(auto&p:Rl[k]){int e[6];un(p.first,e);z[mk(e[0],e[1],e[2]+1)]+=(2*k+1)*p.second;}for(auto&p:Rl[k-1]){int e[6];un(p.first,e);__int128 v=-(__int128)(k*k)*p.second;z[mk(e[0]+2,e[1],e[2])]+=v;z[mk(e[0],e[1]+2,e[2])]+=v;z[mk(e[0],e[1],e[2]+2)]+=v;}Rl[k+1]=z;}
 // powers (P eta+Pbar etabar)^k
 vector<vector<T>> pw[3];for(int j=0;j<3;j++){pw[j].resize(n+1);T one;one.c[MM]=1;pw[j][0]={one};for(int k=1;k<=n;k++){pw[j][k].resize(k+1);double bin=1;for(int a=0;a<=k;a++){T t=one;for(int i=0;i<a;i++)t=prod(t,P[j]);for(int i=0;i<k-a;i++)t=prod(t,Pb[j]);for(int i=0;i<L;i++){t.c[i]*=bin;t.r[i]=(t.r[i]*bin+2*u0*fabs(t.c[i]))*G;}t.t*=bin*G;pw[j][k][a]=t;bin=bin*(k-a)/(a+1);}}}
 vector<Poly> H(S+1),Vv(S+1);for(int s=1;s<=S;s++){int q=s+2;for(auto&p:Rl[q]){if(p.second==0)continue;int e[6];un(p.first,e);double fq=1;for(int i=2;i<=q;i++)fq*=i;double co=(q%2?-1:1)*((double)p.second/fq);for(int a=0;a<=e[0];a++)for(int c=0;c<=e[1];c++){T t=prod(pw[0][e[0]][a],pw[1][e[1]][c]);for(int g=0;g<=e[2];g++){T w=prod(prod(t,pw[2][e[2]][g]),zp[q]);int k[6]={a,e[0]-a,c,e[1]-c,g,e[2]-g};T&o=Vv[s].m[key(k)];for(int i=0;i<L;i++){o.c[i]+=co*w.c[i];o.r[i]=(o.r[i]+fabs(co)*w.r[i]+60*u0*fabs(co*w.c[i]))*G;}o.t=(o.t+fabs(co)*w.t)*G;}}}}
 H=Vv; vector<Poly> g(S+1);double mind=1e9; // Hamiltonian = h0+E+sum H[s]
 // step r: {chi_r,h0+E}=D chi_r with D=i(2m+k.b). H' = exp(L)H, L f={f,chi}; choose chi with {h0+E,chi}=-D chi= -(removed part). chi=-i G, G=removed/(2m+k.b), {f,chi}=i[f,-iG]=[f,G]
 auto kb=[&](Key k,double&c,double&r){int e[6];un(k,e);c=0;r=0;for(int j=0;j<3;j++){int d=e[2*j]-e[2*j+1];c+=d*b[j];r+=abs(d)*(rb[j]+4*u0*b[j]);}r=r*G+1e-300;};
 for(int r=1;r<=S;r++){ Poly keep; for(auto&kv:H[r].m){double c,rr;kb(kv.first,c,rr);int e[6];un(kv.first,e);bool diag=e[0]==e[1]&&e[2]==e[3]&&e[4]==e[5];bool slow=mode==1&&r==1;const T&t=kv.second;T a,z;double md=1e9;
   for(int m=-12;m<=12;m++){if(m==0&&(!slow||diag))continue;double v=fabs(2.0*m+c)-rr;if(v<md)md=v;}if(md<=0){printf("RESULT b_normal FAIL divisor degree %d\n",r+2);return 1;}if(md<mind)mind=md;
   for(int i=0;i<L;i++){int m=i-MM;if(m==0&&(!slow||diag)){z.c[i]=t.c[i];z.r[i]=t.r[i];continue;}double v=2.0*m+c,av=fabs(v)-rr;a.c[i]=t.c[i]/v;a.r[i]=((fabs(t.c[i])*rr/fabs(v)+t.r[i])/av+4*u0*fabs(a.c[i]))*G;}
   // the rest function f, |f|<=t.t: its mean stays (radius of the kept mode 0), f minus mean is removed with the smallest divisor md; slow case: everything is removed
   a.t=t.t/md*G; if(!slow||diag)z.r[MM]=(z.r[MM]+t.t)*G; g[r].m[kv.first]=a;keep.m[kv.first]=z;}
  // exp(L_chi)(h0+E+sum H): graded: contributions of h0+E: sum_{k>=1} L^{k-1} D/k!, of H[s]: sum L^k H[s]/k!
  vector<Poly> N(S+1);for(int s=1;s<=S;s++){ if(s==r)N[s]=keep; else N[s]=H[s]; }
  // the removed part of H[r] and h0+E together: sum_k L^k H[r]/k! + sum_k L^k (keep-H[r])/(k+1)! = keep + sum_{k>=1} L^k (k H[r] + keep)/(k+1)!   (exact; avoids adding radii twice)
  for(int s=1;s<=S;s++){Poly cur=H[s];int o=s;for(int k=1;o+r<=S;k++){Poly nx;bracket(nx,cur,g[r],1.0/k);o+=r;axpy(N[o],nx,s==r?(double)k/(k+1):1);cur=nx;}}
  {Poly cur=keep;int o=r;for(int k=1;o+r<=S;k++){Poly nx;bracket(nx,cur,g[r],1.0/k);o+=r;axpy(N[o],nx,1.0/(k+1));cur=nx;}}
  H=N;guard();}
 if(mode==1){double Tm[3][3]={},Tr[3][3]={};for(auto&kv:H[2].m){int e[6];un(kv.first,e);if(e[0]!=e[1]||e[2]!=e[3]||e[4]!=e[5])continue;int id[2],q=0;for(int j=0;j<3;j++)for(int i=0;i<e[2*j];i++)id[q++]=j;double c=kv.second.c[MM],r=kv.second.r[MM];if(id[0]==id[1]){Tm[id[0]][id[0]]=2*c;Tr[id[0]][id[0]]=2*r;}else{Tm[id[0]][id[1]]=Tm[id[1]][id[0]]=c;Tr[id[0]][id[1]]=Tr[id[1]][id[0]]=r;}}
  for(int i=0;i<3;i++)printf("T' row %d: %.6f+-%.2g  %.6f+-%.2g  %.6f+-%.2g\n",i+1,Tm[i][0],Tr[i][0],Tm[i][1],Tr[i][1],Tm[i][2],Tr[i][2]);
  // sign of the determinant: with a=T11,b=T22,c=T33>0: -det = a(T23^2-bc)+b T13^2+c T12^2-2 T12 T13 T23 >= a_lo(|T23|_lo^2-b_hi c_hi)+b_lo|T13|_lo^2-2|T12|_hi|T13|_hi|T23|_hi
  auto lo=[&](int i,int j){return fabs(Tm[i][j])-Tr[i][j]*G;};auto hi=[&](int i,int j){return fabs(Tm[i][j])+Tr[i][j]*G;};bool pos=true;for(int i=0;i<3;i++)pos=pos&&Tm[i][i]>0&&lo(i,i)>0;
  double g1=lo(1,2)*lo(1,2)-hi(1,1)*hi(2,2),nd=-1;if(pos&&lo(1,2)>0&&lo(0,2)>0&&g1>0)nd=(lo(0,0)*g1+lo(1,1)*lo(0,2)*lo(0,2))*(1-1e-12)-2*hi(0,1)*hi(0,2)*hi(1,2)*(1+1e-12);printf("-det T' >= %.6g  (det T = (s1 s2 s3)^4 det T')\n",nd);
  double w=1e9;for(int k1=-4;k1<=4;k1+=2)for(int k2=-4;k2<=4;k2+=2)for(int k3=-4;k3<=4;k3++){int o=abs(k1)+abs(k2)+abs(k3);if(o==0||o>4)continue;for(int m=-3;m<=3;m++){if(m==0&&k3==0&&k1==-k2)continue;double c=k1*b[0]+k2*b[1]+k3*b[2]+2*m,r=abs(k1)*rb[0]+abs(k2)*rb[1]+abs(k3)*rb[2];w=fmin(w,fabs(c)-r*G-1e-14);}}printf("smallest |k.beta+2m|, order<=4, k_x,k_y even, without 2(beta_x-beta_y): %.5f\nRESULT b_normal twist %s\n",w,(w>0&&nd>0)?"OK":"FAIL");return 0;}
 // J=exp(-L_g1)...exp(-L_gS) K, K=h0+sum H[s] (without E). L_r h0={h0,chi_r}=[h0,G_r], [eta^a etabar^c-monomial]: [h0,G]=-(k.b)G
 vector<Poly> J=H;Poly J0;for(int j=0;j<3;j++){int e[6]={0,0,0,0,0,0};e[2*j]=e[2*j+1]=1;T t;t.c[MM]=b[j];t.r[MM]=rb[j];J0.m[key(e)]=t;}
 for(int r=S;r>=1;r--){vector<Poly> N=J;for(int s=1;s<=S;s++){Poly cur=J[s];int o=s;for(int k=1;o+r<=S;k++){Poly nx;bracket(nx,cur,g[r],-1.0/k);o+=r;axpy(N[o],nx,1);cur=nx;}}
  Poly cur;for(auto&kv:g[r].m){double c,rr;kb(kv.first,c,rr);T t=kv.second;double mc=fabs(c)+rr;for(int i=0;i<L;i++){double p=t.c[i];t.c[i]=c*p;t.r[i]=(mc*t.r[i]+rr*fabs(p)+2*u0*fabs(c*p))*G;}t.t*=mc*G;cur.m[kv.first]=t;} // -[h0,G]=+(k.b)G
  axpy(N[r],cur,1);int o=r;for(int k=2;o+r<=S;k++){Poly nx;bracket(nx,cur,g[r],-1.0/k);o+=r;axpy(N[o],nx,1);cur=nx;}J=N;guard();}
 // residual of degree d+2, d=S+1..2S; low orders must contain zero (test, not used in the proof)
 double worst=0;for(int s=1;s<=min(S,4);s++){Poly R;for(int k=1;k<s;k++)bracket(R,J[k],Vv[s-k],1);for(auto&kv:J[s].m){double c,rr;kb(kv.first,c,rr);T&t=R.m[kv.first];for(int i=0;i<L;i++){t.c[i]+=(2.0*(i-MM)+c)*kv.second.c[i];t.r[i]+=(fabs(2.0*(i-MM)+c)+rr)*(kv.second.r[i]+kv.second.t)+rr*fabs(kv.second.c[i]);}}for(auto&kv:Vv[s].m){double c,rr;kb(kv.first,c,rr);T&t=R.m[kv.first];for(int i=0;i<L;i++){t.c[i]-=c*kv.second.c[i];t.r[i]+=(fabs(c)+rr)*(kv.second.r[i]+kv.second.t)+rr*fabs(kv.second.c[i]);}}for(auto&kv:R.m)for(int i=0;i<L;i++)worst=fmax(worst,fabs(kv.second.c[i])/(kv.second.r[i]+kv.second.t+1e-9));}
 printf("test: low orders cancel, |mid|/radius <= %.3g\n",worst);if(worst>1){puts("RESULT b_normal FAIL cancellation");return 1;}
 vector<double> nr(2*S+1,0),nJ(S+1),gp(S+1);for(int d=S+1;d<=2*S;d++){Poly R;for(int k=d-S;k<=S;k++)bracket(R,J[k],Vv[d-k],1);nr[d]=norm(R);guard();}
 for(int s=1;s<=S;s++){nJ[s]=norm(J[s]);double q=0;for(int j=0;j<3;j++)for(auto&kv:J[s].m){int e[6];un(kv.first,e);double x=(na(kv.second)+kv.second.t);for(int i=0;i<2;i++)if(e[2*j+i]){int d[6];for(int z=0;z<6;z++)d[z]=e[z];d[2*j+i]--;q+=x*e[2*j+i]*Pn[j]*sup(key(d));}}gp[s]=q*G;}
 for(int a=5;a<ac;a++){double E=atof(av[a]),r2=0,v2=0;for(int j=0;j<3;j++){r2=fmax(r2,4*Pn[j]*Pn[j]/(b[j]-rb[j]));v2=fmax(v2,4*Pn[j]*Pn[j]*(b[j]+rb[j]));}double r=sqrt(r2*E)*G,v=sqrt(v2*E),k=0,s=0;for(int i=1;i<=S;i++){v+=gp[i]*pow(E,(i+1)/2.0);k+=nJ[i]*pow(E,i/2.0);}for(int d=S+1;d<=2*S;d++)s+=nr[d]*pow(E,(d+2)/2.0);
  double x=r/(1-d0),t=0,pw_=pow(x,n);if(x>0.5)continue;for(int q=n+1;q<n+400;q++){t+=sqrt(q*(q+1.0))*pw_;pw_*=x;}t+=1e-30*pow(x,n);t*=(am+ar)/((1-d0)*(1-d0))*v;double rt=(s+t)*G;printf("E %.4g : |u|<= %.5g  kappa <= %.5g  |dJ/dt| <= %.5g (tail %.3g) = %.4g*E\n",E,r,k*G,rt,t,rt/E);}
 printf("mindiv %.5g RESULT b_normal n=%d OK\n",mind,n);}
