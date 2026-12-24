// Program A (interval arithmetic): the line is the global minimum at a=a_c(N).   usage: covA N r0 C [options]
// options: f (witnesses from BFGS, much faster; without f: also from a fixed point iteration), frontier=FILE,D (write the open boxes at depth D, deeper near the line; a box that contains the line is split on; at most 20000 boxes), boxes=FILE,P,I (treat the boxes number I mod P of FILE),
// controls that must FAIL: acut=x (use a=(1-x)a_c), badsplit (halves without the allowance for rounding of the centres)
// Every inequality used in the proof is evaluated with outward rounding. Dual weights come from the fixed point rho <- L_w rho / a.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
#include <ctime>
#include <cstring>
using std::vector; typedef double D;
struct I{D l,u;I(D x=0):l(x),u(x){}I(D a,D b):l(a),u(b){}};
// |x|2^-52 is at least one unit in the last place of x, so the rounded results lie at or beyond the neighbouring numbers of x (2^-1022: underflow)
static inline D dn(D x){return x-(std::fabs(x)*0x1p-52+0x1p-1022);} static inline D up(D x){return x+(std::fabs(x)*0x1p-52+0x1p-1022);}
I operator+(I a,I b){return I(dn(a.l+b.l),up(a.u+b.u));} I operator-(I a,I b){return I(dn(a.l-b.u),up(a.u-b.l));} I operator-(I a){return I(-a.u,-a.l);}
I operator*(I a,I b){D p=a.l*b.l,q=a.l*b.u,r=a.u*b.l,s=a.u*b.u;return I(dn(std::min(std::min(p,q),std::min(r,s))),up(std::max(std::max(p,q),std::max(r,s))));}
I operator/(I a,I b){if(b.l<=0&&b.u>=0)return I(-INFINITY,INFINITY);return a*I(dn(1/b.u),up(1/b.l));}
I sqr(I a){if(a.l>=0)return I(dn(a.l*a.l),up(a.u*a.u));if(a.u<=0)return I(dn(a.u*a.u),up(a.l*a.l));return I(0,up(std::max(a.l*a.l,a.u*a.u)));}
I isqrt(I a){return I(std::max(0.,dn(std::sqrt(std::max(a.l,0.)))),up(std::sqrt(a.u)));}
typedef vector<vector<I>> MI;
bool psd(MI A){int n=A.size();for(int k=0;k<n;k++){int b=k;for(int i=k;i<n;i++)if(A[i][i].l>A[b][b].l)b=i;if(b!=k){for(int j=0;j<n;j++)std::swap(A[k][j],A[b][j]);for(int j=0;j<n;j++)std::swap(A[j][k],A[j][b]);}if(!(A[k][k].l>0))return false;for(int i=k+1;i<n;i++){I f=A[i][k]/A[k][k];for(int j=k+1;j<=i;j++){A[i][j]=A[i][j]-f*A[j][k];A[j][i]=A[i][j];}}}return true;} // strictly positive definite
int N;
// numerical witness generator only (floating point BFGS in the transverse coordinates); its output is verified below in interval arithmetic
namespace wit{const int M=20,KM=3;double ac;int K=3; /* number of transverse coordinates in use */ using std::max;using std::swap;
void jacobi(int n,double A[M][M],double ev[M]){
  for(int sw=0;sw<30;sw++){double off=0,di=0;for(int i=0;i<n;i++){di+=A[i][i]*A[i][i];for(int j=i+1;j<n;j++)off+=A[i][j]*A[i][j];}if(off<1e-26*di)break;
   for(int p=0;p<n;p++)for(int q=p+1;q<n;q++){ if(fabs(A[p][q])<1e-300)continue; double th=(A[q][q]-A[p][p])/(2*A[p][q]); double t=(th>=0?1:-1)/(fabs(th)+sqrt(th*th+1)),c=1/sqrt(t*t+1),s=t*c;
     for(int k=0;k<n;k++){double a=A[k][p],b=A[k][q];A[k][p]=c*a-s*b;A[k][q]=s*a+c*b;}
     for(int k=0;k<n;k++){double a=A[p][k],b=A[q][k];A[p][k]=c*a-s*b;A[q][k]=s*a+c*b;}
     }}
  for(int i=0;i<n;i++)ev[i]=A[i][i]; }
double lam(const std::vector<double>&w){double A[M][M],ev[M];for(int i=0;i<N;i++){double s=0;for(int j=0;j<N;j++)if(j!=i){s+=w[i*N+j];A[i][j]=-w[i*N+j];}A[i][i]=s;}jacobi(N,A,ev);double b=ev[0];for(int i=1;i<N;i++)b=max(b,ev[i]);return b;}
// floating point test lambda_max(L_w)>t by a Cholesky factorisation (search only)
bool above(const std::vector<double>&w,double t){double A[M][M];for(int i=0;i<N;i++){double s=t;for(int j=0;j<N;j++)if(j!=i)s-=w[i*N+j];A[i][i]=s;for(int j=0;j<i;j++)A[i][j]=w[i*N+j];}
  for(int j=0;j<N;j++){double s=A[j][j];for(int k=0;k<j;k++)s-=A[j][k]*A[j][k];if(!(s>1e-14*t))return true;double d=sqrt(s);A[j][j]=d;for(int i=j+1;i<N;i++){double q=A[i][j];for(int k=0;k<j;k++)q-=A[i][k]*A[j][k];A[i][j]=q/d;}}return false;}
double top(const std::vector<double>&w,double a){for(double e:{-1e-9,1e-10,1e-9,1e-8,1e-7})if(!above(w,a*(1+e)))return a*(1+e);return lam(w);}
double Ey(const double*x,double Y[M][KM],double G[M][KM]){double e=0;for(int i=0;i<N;i++)for(int c=0;c<K;c++){e+=ac*Y[i][c]*Y[i][c]/2;G[i][c]=ac*Y[i][c];}
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){double d=x[j]-x[i],r2=d*d;for(int c=0;c<K;c++){double q=Y[i][c]-Y[j][c];r2+=q*q;}r2=max(r2,1e-12);double r=sqrt(r2);e+=1/r;double f=1/(r2*r);for(int c=0;c<K;c++){double q=(Y[i][c]-Y[j][c])*f;G[i][c]-=q;G[j][c]+=q;}}return e;}
void miny(const double*x,double Y[M][KM],int iters){int n=N*K;static thread_local double H[M*KM][M*KM];for(int i=0;i<n;i++)for(int j=0;j<n;j++)H[i][j]=(i==j)/(ac);
  double G[M][KM];double e=Ey(x,Y,G);
  for(int it=0;it<iters;it++){double p[M*KM],gg=0,sl=0;double g0[M*KM];int id=0;for(int i=0;i<N;i++)for(int c=0;c<K;c++)g0[id++]=G[i][c];
    for(int i=0;i<n;i++){p[i]=0;for(int j=0;j<n;j++)p[i]-=H[i][j]*g0[j];gg+=g0[i]*g0[i];}for(int i=0;i<n;i++)sl+=p[i]*g0[i];if(gg<1e-14)break;
    if(sl>=0){for(int i=0;i<n;i++)for(int j=0;j<n;j++)H[i][j]=(i==j)/ac;for(int i=0;i<n;i++)p[i]=-g0[i]/ac;sl=-gg/ac;}
    double t=1;double Z[M][KM]={},G2[M][KM]={},e2;int tr=0;for(;;){id=0;for(int i=0;i<N;i++)for(int c=0;c<K;c++)Z[i][c]=Y[i][c]+t*p[id++];e2=Ey(x,Z,G2);if(e2<=e+1e-4*t*sl||++tr>25)break;t/=2;}
    if(tr>25)break;double s[M*KM],y[M*KM],sy=0;id=0;for(int i=0;i<N;i++)for(int c=0;c<K;c++){s[id]=t*p[id];y[id]=G2[i][c]-g0[id];sy+=s[id]*y[id];id++;}
    memcpy(Y,Z,sizeof Z);memcpy(G,G2,sizeof G2);e=e2;
    if(sy>1e-18){double Hy[M*KM],yHy=0;for(int i=0;i<n;i++){Hy[i]=0;for(int j=0;j<n;j++)Hy[i]+=H[i][j]*y[j];yHy+=y[i]*Hy[i];}
      for(int i=0;i<n;i++)for(int j=0;j<n;j++)H[i][j]+=(1+yHy/sy)*s[i]*s[j]/sy-(Hy[i]*s[j]+s[i]*Hy[j])/sy;}}}
}
D topev(const vector<D>&w,vector<D>&v,int it){ // power iteration on L_w, w indexed i*N+j
  D l=0;for(int t=0;t<it;t++){vector<D>u(N,0.);for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j)u[i]+=w[i*N+j]*(v[i]-v[j]);D s=0;for(D x:u)s+=x*x;s=sqrt(s);l=s;for(int i=0;i<N;i++)v[i]=u[i]/s;}return l;}
int main(int ac,char**av){N=atoi(av[1]);D r0=atof(av[2]),Cc=atof(av[3]),acut=0;bool fast=false,bad=false;long PP=1,PI=0,listed=0,mine=0,front=0;D DEP=0;FILE*fo=0,*fi=0;char nm[400];for(int k=4;k<ac;k++){if(!strcmp(av[k],"f"))fast=true;else if(sscanf(av[k],"frontier=%399[^,],%lf",nm,&DEP)==2){fo=fopen(nm,"w");if(!fo)return 2;}else if(sscanf(av[k],"boxes=%399[^,],%ld,%ld",nm,&PP,&PI)==3){fi=fopen(nm,"r");if(!fi)return 2;}else if(!strncmp(av[k],"acut=",5))acut=atof(av[k]+5);else if(!strcmp(av[k],"badsplit"))bad=true;else return 2;}clock_t T0=clock();int n=N-1;
  // approximate equilibrium by damped fixed step Newton (Gauss-Seidel sweeps on the convex function)
  vector<D>x(N);for(int i=0;i<N;i++)x[i]=(i-(N-1)/2.)*.9;
  for(int s=0;s<20000;s++){D m=0;for(int i=0;i<N;i++){D g=x[i],h=1;for(int j=0;j<N;j++)if(j!=i){D d=x[i]-x[j],a=fabs(d);g-=d/(a*a*a);h+=2/(a*a*a);}D st=-g/h;D lo=i?(x[i]-x[i-1])*.5:1e9,hi=i<n?(x[i+1]-x[i])*.5:1e9;st=std::max(-lo,std::min(hi,st));x[i]+=st;m=std::max(m,fabs(st));}if(m<1e-16)break;}
  I g2(0);I Es(0);for(int i=0;i<N;i++){I g(x[i]);Es=Es+sqr(I(x[i]))*I(.5);for(int j=0;j<N;j++)if(j!=i){I d=I(x[i])-I(x[j]);I q=I(1)/sqr(d);g=j<i?g-q:g+q;if(j>i)Es=Es+I(1)/(-d);}g2=g2+sqr(g);}
  D rad=up(sqrt(g2.u))*1.0000001; // |x*-x|<=|grad A(x)| because Hess A >= 1
  auto DD=[&](int i,int j){I d=I(x[std::max(i,j)])-I(x[std::min(i,j)]);return I(dn(d.l-2*rad),up(d.u+2*rad));};
  vector<D>w(N*N,0.),v(N);for(int i=0;i<N;i++){v[i]=(i%2?-1:1)*(1+.01*i);for(int j=0;j<N;j++)if(i!=j)w[i*N+j]=pow(fabs(x[i]-x[j]),-3);}D al=topev(w,v,4000);
  I num(0),den(0);for(int i=0;i<N;i++){den=den+sqr(I(v[i]));for(int j=i+1;j<N;j++){I d=DD(i,j);num=num+sqr(I(v[i])-I(v[j]))/(d*sqr(d));}}
  D alow=dn((num/den).l);   // a_c >= alow (Rayleigh quotient)
  D aup=al*(1+1e-11);MI Lx(N,vector<I>(N));for(int i=0;i<N;i++){I s(0);for(int j=0;j<N;j++)if(j!=i){I d=DD(i,j);I q=I(1)/(d*sqr(d));Lx[i][j]=-q;s=s+q;}Lx[i][i]=s;}
  {MI A=Lx;for(int i=0;i<N;i++)for(int j=0;j<N;j++){A[i][j]=-A[i][j];if(i==j)A[i][j]=A[i][j]+I(aup);}if(!psd(A)){printf("FAIL aup\n");return 1;}}
  printf("N=%d E*<=%.13f |x*-x|<=%.1e a_c in [%.12f,%.12f]\n",N,Es.u,rad,alow,aup);
  // second eigenvalue: lam2*1 - L + a v v^T > 0 => lambda_2(L*)<=lam2
  D lam2=0;{D lo=0,hi=aup;for(int t=0;t<40;t++){D mi=(lo+hi)/2;MI A=Lx;for(int i=0;i<N;i++)for(int j=0;j<N;j++){A[i][j]=I(aup)*I(v[i])*I(v[j])-A[i][j];if(i==j)A[i][j]=A[i][j]+I(mi);}if(psd(A))hi=mi;else lo=mi;}lam2=hi;}
  D gam=dn(alow-lam2);
  // enclosure of the exact unit top eigenvector: |v-v~|<=2|res|/gam
  I rs(0);{vector<I>r(N);for(int i=0;i<N;i++){I s(0);for(int j=0;j<N;j++)s=s+Lx[i][j]*I(v[j]);s=s-I(alow,aup)*I(v[i]);rs=rs+sqr(s);}}D ve=2*up(sqrt(rs.u))/gam*1.0001+1e-14;
  bool locOK=false;{vector<I>V(N);for(int i=0;i<N;i++)V[i]=I(v[i]-ve,v[i]+ve);
    I K4(0),K4p(0),Cp(0),fn(0);vector<I>f(n,I(0)),Pv(N,I(0)),dg(N,I(0));MI H(n,vector<I>(n,I(0)));I R(r0);
    struct PP{int i,j;I d,vv,dh;};vector<PP>P;for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){PP p;p.i=i;p.j=j;p.d=DD(i,j);p.vv=sqr(V[i]-V[j]);p.dh=isqrt(I(j-i))*R/p.d;P.push_back(p);I d4=sqr(sqr(p.d));K4=K4+sqr(p.vv)/(d4*p.d);I dd=p.d*(I(1)-I(p.dh.u));K4p=K4p+sqr(p.vv)/(sqr(sqr(dd))*dd);for(int k=i;k<j;k++)f[k]=f[k]+p.vv/d4;}
    for(int k=0;k<n;k++)fn=fn+sqr(f[k]);I fa=isqrt(fn);I tau=I(2)/K4*fa*R+I(Cc)*R*R;bool good=true;
    for(auto&p:P){I d2=sqr(p.d),d3=d2*p.d;I y=I(2)*p.dh+sqr(p.dh)+tau*p.vv/d2;if(y.u>.6)good=false;I o=I(1)-I(y.u);I o7=o*sqr(o)*isqrt(o);I cu=I(15)/I(8)/o7;Cp=Cp+p.vv/d3*cu*sqr(y);
      I dw=(I(1.5)*y+cu*sqr(y))/d3;I av=isqrt(p.vv);Pv[p.i]=Pv[p.i]+dw*av;Pv[p.j]=Pv[p.j]+dw*av;dg[p.i]=dg[p.i]+dw;dg[p.j]=dg[p.j]+dw;I h=I(2)/(d3*(I(1)+p.dh));for(int a=p.i;a<p.j;a++)for(int b=p.i;b<p.j;b++)H[a][b]=H[a][b]+h;}
    I pv2(0);D dm=0;for(int i=0;i<N;i++){pv2=pv2+sqr(Pv[i]);dm=std::max(dm,dg[i].u);}I PN=I(2)*I(dm);if(PN.u>=gam*.95)good=false;
    I need=(Cp/sqr(R)+pv2/sqr(R)/(I(gam)-PN))/(I(1.5)*K4);if(!(need.u<=Cc))good=false;
    // axial part |x-x*|^2 (centre of mass removed) in gap coordinates: sum_{i<j} delta_ij^2/N
    for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int a=i;a<j;a++)for(int b=i;b<j;b++)H[a][b]=H[a][b]+I(1)/I(N);
    I cub=I(.375)*K4p*(I(4)*fa*I(Cc)/K4*R+sqr(I(Cc))*sqr(R));MI A(n,vector<I>(n));for(int a=0;a<n;a++)for(int b=0;b<n;b++){A[a][b]=I(.5)*H[a][b]-I(1.5)*K4p/sqr(K4)*f[a]*f[b];if(a==b)A[a][b]=A[a][b]-I(cub.u);}
    for(int a=0;a<n;a++)for(int b=0;b<a;b++)A[a][b]=A[b][a];if(good&&psd(A))locOK=true;printf("local ball r0=%g: C needed %.4f given %.4f gap %.4f |v err|<=%.1e %s\n",r0,need.u,Cc,gam,ve,locOK?"OK":"FAIL");}
  fflush(stdout);if(!locOK){printf("RESULT covA N=%d local ball FAIL\n",N);return 1;}
  // covering
  D dmax=sqrt(2*Es.u*N/(N-1.))*1.001;vector<D>gap(n);for(int k=0;k<n;k++)gap[k]=x[k+1]-x[k];struct B{vector<float>c,h,y;int dep=0;bool flat=false;};long sliver=0;if(acut>0){alow*=1-acut;printf("CONTROL a=(1-%g)a_c: this run must FAIL\n",acut);}if(bad)printf("CONTROL without rounding allowance: this run must FAIL\n");wit::ac=alow;vector<B>st;B b;b.c.assign(n,(float)(dmax*.5));b.h.assign(n,(float)(dmax*.5000001));b.y.assign(3*N,0.f);for(int i=0;i<N;i++){b.y[3*i]=(i%2?-.3f:.3f)*gap[0];b.y[3*i+1]=.03f*((i*7+5)%3-1);b.y[3*i+2]=.03f*((i*7+10)%3-1);}if(!fi)st.push_back(b);else{char line[4000];while(fgets(line,sizeof line,fi)){if(listed++%PP!=PI)continue;char*q=line;for(int k=0;k<n;k++){b.c[k]=strtof(q,&q);b.h[k]=strtof(q,&q);}for(int k=0;k<3*N;k++)b.y[k]=strtof(q,&q);st.push_back(b);mine++;}fclose(fi);printf("boxes %ld of %ld from the list\n",mine,listed);}long nodes=0,cert=0,loc=0,out=0,sym=0;bool fail=false;
  vector<D>Y(N*N);
  while(!st.empty()&&!fail){b=st.back();st.pop_back();nodes++;D q=0;for(int k=0;k<n;k++){D z=fabs(b.c[k]-gap[k])+b.h[k]+3*rad;q+=z*z;}if(q<=r0*r0*.999999){loc++;continue;}
    if(up((D)b.c[n-1]+b.h[n-1])<dn((D)b.c[0]-b.h[0])){sym++;continue;}  // mirror image is covered
    I m2(0);for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){I s(0);for(int k=i;k<j;k++)s=s+I(std::max(0.,dn((D)b.c[k]-(D)b.h[k])));m2=m2+sqr(s)/I(N);}if((m2*I(.5)).l>Es.u){out++;continue;}
    vector<D>X(N,0.);for(int k=0;k<n;k++)X[k+1]=X[k]+(D)b.c[k];
    // dual weights: fixed point
    bool done=false,feas=false;vector<I>G(n,I(0));I val(0),sec(0);
    for(int cand=-1;cand<(fast?0:2)&&!done;cand++){
    if(cand==-1){for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j)w[i*N+j]=pow(std::max(fabs(X[i]-X[j]),1e-9),-3);if(wit::above(w,alow*(1-1e-9))){double XX[wit::M],YY[wit::M][wit::KM];D ny=0;for(int i=0;i<N;i++){XX[i]=X[i];for(int k=0;k<3;k++){YY[i][k]=b.y[3*i+k];ny+=YY[i][k]*YY[i][k];}}if(ny<1e-6)for(int i=0;i<N;i++)YY[i][0]+=.05*v[i];auto weights=[&]{for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j){D d=X[i]-X[j],r2=d*d;for(int k=0;k<3;k++){D z=YY[i][k]-YY[j][k];r2+=z*z;}w[i*N+j]=1/(r2*sqrt(r2)+1e-30);}};
      bool full=!b.flat;if(b.flat){wit::K=1;wit::miny(XX,YY,40);weights();if(wit::above(w,alow*(1+1e-8))){full=true;for(int i=0;i<N;i++)YY[i][1]+=.05*v[i];}}
      if(full){wit::K=3;wit::miny(XX,YY,40);weights(); // if the displacements lie on one axis, the children use one coordinate (faster)
        D u[3]={1,.3,.1};for(int t=0;t<30;t++){D z[3]={0,0,0},s=0;for(int i=0;i<N;i++){D q=0;for(int k=0;k<3;k++)q+=YY[i][k]*u[k];for(int k=0;k<3;k++)z[k]+=q*YY[i][k];}for(int k=0;k<3;k++)s+=z[k]*z[k];s=sqrt(s)+1e-300;for(int k=0;k<3;k++)u[k]=z[k]/s;}
        D tot=0,on=0,pr[wit::M];for(int i=0;i<N;i++){D q=0;for(int k=0;k<3;k++){q+=YY[i][k]*u[k];tot+=YY[i][k]*YY[i][k];}pr[i]=q;on+=q*q;}b.flat=tot-on<1e-9*tot;if(b.flat)for(int i=0;i<N;i++){YY[i][0]=pr[i];YY[i][1]=YY[i][2]=0;}}
      for(int i=0;i<N;i++){for(int k=0;k<3;k++)b.y[3*i+k]=YY[i][k];}}
    }else
    if(cand==0){ // one-component ansatz w=(d^2+tau (e_i-e_j)^2)^(-3/2), e = top eigenvector, tau from lambda_max=a
      vector<D>e(N);for(int i=0;i<N;i++)e[i]=v[i];auto setw=[&](D tau){for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j){D d=X[i]-X[j],z=e[i]-e[j],r2=d*d+tau*z*z;w[i*N+j]=1/(r2*sqrt(r2)+1e-30);}};
      for(int rep=0;rep<6;rep++){D lo=0,hi=1;vector<D>u=e;setw(0);if(topev(w,u,200)<=alow*(1-1e-10)){hi=0;break;}
        for(int g=0;g<40;g++){u=e;setw(hi);if(topev(w,u,60)<=alow)break;hi*=2;}for(int t=0;t<45;t++){D mi=(lo+hi)/2;u=e;setw(mi);if(topev(w,u,150)<=alow*(1-1e-10))hi=mi;else lo=mi;}setw(hi);u=e;topev(w,u,200);if(rep<5)e=u;}
    }else{
    for(int i=0;i<N;i++)for(int c=0;c<N;c++)Y[i*N+c]=gap[0]*((i==c)*.25+(c==0)*(i%2?-.2:.2));
    for(int t=0;t<600;t++){for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j){D d=X[i]-X[j],r2=d*d;for(int c=0;c<N;c++){D z=Y[i*N+c]-Y[j*N+c];r2+=z*z;}w[i*N+j]=1/(r2*sqrt(r2)+1e-30);}
      vector<D>Z(N*N,0.);D nn=0,df=0;for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j)for(int c=0;c<N;c++)Z[i*N+c]+=w[i*N+j]*(Y[i*N+c]-Y[j*N+c])/alow;
      D om=.45;for(int k=0;k<N*N;k++){D z=Y[k]+om*(Z[k]-Y[k]);nn+=z*z;df+=(z-Y[k])*(z-Y[k]);Y[k]=z;}if(df<1e-20*(1+nn)||nn<1e-18)break;}
    for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j){D d=X[i]-X[j],r2=d*d;for(int c=0;c<N;c++){D z=Y[i*N+c]-Y[j*N+c];r2+=z*z;}w[i*N+j]=1/(r2*sqrt(r2)+1e-30);}
    
    }
    vector<D>u(N);for(int i=0;i<N;i++)u[i]=(i%2?-1:1)*(1+.03*i);D lt=cand==-1?wit::top(w,alow):topev(w,u,200);D sc=1;if(lt>alow*(1-1e-10))sc=alow*(1-1e-10)/lt;
    feas=false;vector<D>Rr(N*N);vector<I>W(N*N);for(int t=0;t<12&&!feas;t++){MI A(N,vector<I>(N,I(0)));for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){D R=1/cbrt(w[i*N+j]*sc);Rr[i*N+j]=R;I ww=I(1)/(I(R)*sqr(I(R)));W[i*N+j]=ww;A[i][j]=A[j][i]=ww;A[i][i]=A[i][i]-ww;A[j][j]=A[j][j]-ww;}for(int i=0;i<N;i++)A[i][i]=A[i][i]+I(alow);feas=psd(A);if(!feas)sc*=1-1e-10*pow(8.,t);}
    val=I(0);sec=I(0);G.assign(n,I(0));if(feas){
      for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){I d=I(0),hh(0);for(int k=i;k<j;k++){d=d+I(b.c[k]);hh=hh+I(b.h[k]);}I ww=W[i*N+j];D R=Rr[i*N+j];I dp;
        if(d.u<R){val=val+I(1.5)/I(R)-ww*sqr(d)*I(.5);dp=-(ww*d);}else if(d.l>R){val=val+I(1)/d;dp=-(I(1)/sqr(d));}else{I a1=I(1.5)/I(R)-ww*sqr(d)*I(.5),a2=I(1)/d;val=val+I(std::min(a1.l,a2.l),std::max(a1.u,a2.u));I p1=-(ww*d),p2=-(I(1)/sqr(d));dp=I(std::min(p1.l,p2.l),std::max(p1.u,p2.u));}
        val=val+sqr(d)/I(2*N);dp=dp+d/I(N);for(int k=i;k<j;k++)G[k]=G[k]+dp;sec=sec+ww*sqr(hh)*I(.5);}
      I low=val-sec-I(Es.u);for(int k=0;k<n;k++)low=low-I(std::max(fabs(G[k].l),fabs(G[k].u)))*I(b.h[k]);if(low.l>0)done=true;}
    }
    if(done){cert++;continue;}
    if(nodes%5000000==0){printf("nodes %ld certified %ld stack %zu time %.0f\n",nodes,cert,st.size(),(D)(clock()-T0)/CLOCKS_PER_SEC);fflush(stdout);}
    int bk=0;D bv=-1;for(int k=0;k<n;k++){D z=b.h[k]*(feas?std::max(fabs(G[k].l),fabs(G[k].u))+2*alow*b.h[k]:1);if(z>bv){bv=z;bk=k;}}
    if(b.h[bk]<1e-6f){printf("FAIL tiny box");for(int k=0;k<n;k++)printf(" %.6f",b.c[k]);printf(" low %.3e feas %d\n",(val-sec).l-Es.u,feas);fail=true;break;}
    bool on=true;for(int k=0;k<n;k++)on&=fabs(b.c[k]-gap[k])<=b.h[k];if(fo&&!on&&b.dep>=DEP+n*std::max(0.,std::log2(dmax/std::sqrt(q)))){if(++front>20000){printf("FAIL list too long\n");fail=true;break;}for(int k=0;k<n;k++)fprintf(fo,"%a %a ",b.c[k],b.h[k]);for(int k=0;k<3*N;k++)fprintf(fo,"%.6g ",b.y[k]);fprintf(fo,"\n");continue;}
    B e=b;e.dep=b.dep+1;float hn=b.h[bk]*.5f;e.h[bk]=std::nextafterf(hn,1e9f)*1.000001f+(bad?0.f:1.2e-7f*(b.c[bk]+b.h[bk]));B e2=e;e.c[bk]=b.c[bk]-hn;e2.c[bk]=b.c[bk]+hn;
    // exact check of every split: the two halves cover the parent interval
    {D pl=dn((D)b.c[bk]-b.h[bk]),pu=up((D)b.c[bk]+b.h[bk]),l1=up((D)e.c[bk]-e.h[bk]),u1=dn((D)e.c[bk]+e.h[bk]),l2=up((D)e2.c[bk]-e2.h[bk]),u2=dn((D)e2.c[bk]+e2.h[bk]);if(!(l1<=std::max(0.,pl)&&l2<=u1&&u2>=pu))sliver++;}
    st.push_back(e);st.push_back(e2);}
  if(fo)fclose(fo);printf("RESULT covA N=%d nodes=%ld certified=%ld localball=%ld outside=%ld mirror=%ld uncovered_slivers=%ld frontier=%ld time=%.0fs %s\n",N,nodes,cert,loc,out,sym,sliver,front,(D)(clock()-T0)/CLOCKS_PER_SEC,(!fail&&!sliver&&locOK&&st.empty())?"PASS":"FAIL");return 0;}
