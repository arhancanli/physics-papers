// Shared by program B (covB.cpp, winB.cpp): midpoint-radius arithmetic, a verified test for positive definiteness, and a numerical minimiser.
// Every number that enters a proof is a Ball: |true value - m| <= r. The rounding error of one operation is at most U|result|;
// the factor GR covers the rounding of the radius computation itself (at most 8 operations of relative error 2^-53).
#pragma once
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <ctime>
#include <vector>
#include <algorithm>
static const double U=0x1.0000000000001p-53, GR=1+0x1p-49;
struct Ball{double m,r;Ball(double m_=0,double r_=0):m(m_),r(r_){}};
static inline Ball operator+(Ball a,Ball b){double m=a.m+b.m;return Ball(m,(a.r+b.r+fabs(m)*U)*GR);}
static inline Ball operator-(Ball a,Ball b){double m=a.m-b.m;return Ball(m,(a.r+b.r+fabs(m)*U)*GR);}
static inline Ball operator*(Ball a,Ball b){double m=a.m*b.m;return Ball(m,(fabs(a.m)*b.r+fabs(b.m)*a.r+a.r*b.r+fabs(m)*U+1e-290)*GR);}
static inline Ball inv(Ball b){double q=fabs(b.m)-b.r;if(!(q>0))return Ball(0,INFINITY);double m=1/b.m;return Ball(m,(b.r/(fabs(b.m)*q)+fabs(m)*U+1e-290)*GR);}
static inline Ball operator/(Ball a,Ball b){return a*inv(b);}
static inline double lower(Ball a){double z=a.m-a.r;return z-fabs(z)*U*2-1e-290;}   // rigorous lower end
static inline double upper(Ball a){double z=a.m+a.r;return z+fabs(z)*U*2+1e-290;}   // rigorous upper end
static inline double mag(Ball a){return (fabs(a.m)+a.r)*GR;}
static inline Ball between(double l,double u){double m=.5*(l+u);return Ball(m,(std::max(u-m,m-l)+fabs(m)*U)*GR);} // contains [l,u]
static inline Ball join(Ball a,Ball b){return between(std::min(lower(a),lower(b)),std::max(upper(a),upper(b)));}
static inline Ball dec(const char*s){double v=strtod(s,0);return Ball(v,fabs(v)*U);}                       // a decimal number read from a file
// Positive definite? A: entries m, radii r. Theorem (Demmel, Rump): if the floating point Cholesky factorisation of a symmetric matrix B of order n
// runs to the end, then lambda_min(B) >= -g/(1-g) trace(B), g=(n+1)2^-53/(1-(n+1)2^-53). We factorise B = fl(A.m - c I) with
// c > max row sum of the radii + that bound + the rounding of the subtraction.
template<int MX> bool posdef(int n,const Ball A[MX][MX]){
  double L[MX][MX],eps=0,tr=0;
  for(int i=0;i<n;i++){double s=0;for(int j=0;j<n;j++)s+=A[i][j].r;eps=std::max(eps,s);tr+=fabs(A[i][i].m);}
  double c=1.001*eps+4*(n+4)*U*tr;if(!(c<1e300))return false;
  for(int j=0;j<n;j++){double s=A[j][j].m-c;for(int k=0;k<j;k++)s-=L[j][k]*L[j][k];if(!(s>0))return false;double d=std::sqrt(s);L[j][j]=d;
    for(int i=j+1;i<n;i++){double t=A[i][j].m;for(int k=0;k<j;k++)t-=L[i][k]*L[j][k];L[i][j]=t/d;}}
  return true;}
// ---------- numerical part (no proof depends on it): minimise  sum_c Y_c.Q Y_c + sum_{i<j} phi_ij(|Y_i-Y_j|^2)  by a damped Newton method
template<int MX,int KM> struct Opt{
  int n;double Q[MX][MX];
  virtual void phi(int i,int j,double s,double&f,double&f1,double&f2)const=0;
  virtual ~Opt(){}
  double value(const double Y[MX][KM],int K)const{double e=0;for(int c=0;c<K;c++)for(int i=0;i<n;i++){double z=0;for(int j=0;j<n;j++)z+=Q[i][j]*Y[j][c];e+=z*Y[i][c];}
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){double s=0;for(int c=0;c<K;c++){double z=Y[i][c]-Y[j][c];s+=z*z;}double f,a,b;phi(i,j,s,f,a,b);e+=f;}return e;}
  int newton(double Y[MX][KM],int K,int iters,double tol)const{const int NN=MX*KM;static thread_local double H[MX*KM][MX*KM],L[MX*KM][MX*KM];int nn=n*K;double g[NN],p[NN];double e=value(Y,K),lam=0;int it=0;
    for(;it<iters;it++){for(int i=0;i<nn;i++){g[i]=0;for(int j=0;j<nn;j++)H[i][j]=0;}
      for(int c=0;c<K;c++)for(int i=0;i<n;i++)for(int j=0;j<n;j++){H[i*K+c][j*K+c]=2*Q[i][j];g[i*K+c]+=2*Q[i][j]*Y[j][c];}
      for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){double z[KM],s=0;for(int c=0;c<K;c++){z[c]=Y[i][c]-Y[j][c];s+=z[c]*z[c];}double f,a,b;phi(i,j,s,f,a,b);
        for(int c=0;c<K;c++){g[i*K+c]+=2*a*z[c];g[j*K+c]-=2*a*z[c];for(int d=0;d<K;d++){double h=(c==d?2*a:0)+4*b*z[c]*z[d];H[i*K+c][i*K+d]+=h;H[j*K+c][j*K+d]+=h;H[i*K+c][j*K+d]-=h;H[j*K+c][i*K+d]-=h;}}}
      double gg=0,yy=0;for(int i=0;i<nn;i++)gg+=g[i]*g[i];for(int i=0;i<n;i++)for(int c=0;c<K;c++)yy+=Y[i][c]*Y[i][c];if(gg<=tol*tol*yy)break;
      double sh=lam;bool ok=false;double tr=0;for(int i=0;i<nn;i++)tr=std::max(tr,fabs(H[i][i]));if(K>1)sh=std::max(sh,1e-9*tr);
      for(int t=0;t<40&&!ok;t++){ok=true;for(int j=0;j<nn&&ok;j++){double s=H[j][j]+sh;for(int k=0;k<j;k++)s-=L[j][k]*L[j][k];if(!(s>1e-12*tr)){ok=false;break;}double d=std::sqrt(s);L[j][j]=d;for(int i=j+1;i<nn;i++){double q=H[i][j];for(int k=0;k<j;k++)q-=L[i][k]*L[j][k];L[i][j]=q/d;}}if(!ok)sh=std::max(2*sh,1e-3*tr);}
      if(!ok)break;for(int i=0;i<nn;i++){double q=-g[i];for(int k=0;k<i;k++)q-=L[i][k]*p[k];p[i]=q/L[i][i];}for(int i=nn-1;i>=0;i--){double q=p[i];for(int k=i+1;k<nn;k++)q-=L[k][i]*p[k];p[i]=q/L[i][i];}
      double sl=0;for(int i=0;i<nn;i++)sl+=p[i]*g[i];if(!(sl<0))break;double t=1,Z[MX][KM],e2=e;int tr2=0;for(;;){for(int i=0;i<n;i++)for(int c=0;c<K;c++)Z[i][c]=Y[i][c]+t*p[i*K+c];e2=value(Z,K);if(e2<=e+1e-4*t*sl+1e-14*fabs(e)||++tr2>30)break;t/=2;}
      if(tr2>30)break;for(int i=0;i<n;i++)for(int c=0;c<K;c++)Y[i][c]=Z[i][c];e=e2;lam=t<1?std::max(lam*2,1e-3*tr):(sh>1e-9*tr?sh*.1:0);if(lam<1e-9*tr)lam=0;}
    return it;}
};
template<int MX> void jacobi(int n,const double A0[MX][MX],double ev[MX],double V[MX][MX]){double A[MX][MX];for(int i=0;i<n;i++)for(int j=0;j<n;j++){A[i][j]=A0[i][j];V[i][j]=i==j;}
  for(int sw=0;sw<40;sw++){double off=0,di=0;for(int i=0;i<n;i++){di+=A[i][i]*A[i][i];for(int j=i+1;j<n;j++)off+=A[i][j]*A[i][j];}if(off<=1e-30*di)break;
    for(int p=0;p<n;p++)for(int q=p+1;q<n;q++){if(A[p][q]==0)continue;double th=(A[q][q]-A[p][p])/(2*A[p][q]),t=(th>=0?1:-1)/(fabs(th)+std::sqrt(th*th+1)),c=1/std::sqrt(t*t+1),s=t*c;
      for(int k=0;k<n;k++){double a=A[k][p],b=A[k][q];A[k][p]=c*a-s*b;A[k][q]=s*a+c*b;}for(int k=0;k<n;k++){double a=A[p][k],b=A[q][k];A[p][k]=c*a-s*b;A[q][k]=s*a+c*b;}
      for(int k=0;k<n;k++){double a=V[k][p],b=V[k][q];V[k][p]=c*a-s*b;V[k][q]=s*a+c*b;}}}
  for(int i=0;i<n;i++)ev[i]=A[i][i];}
