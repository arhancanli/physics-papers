// Program A, one-electron levels (Section 4 of the paper). Certified counts: at most j levels of (1-eps0)T - sum_K 1/r_K (protons -a,0,b on a line, angular momentum m) below nu.
// stdin: lines  a b eps0 nu m j M ; stdout: "OK"/"NO" per line with the smallest pivot
#include "ball.h"
#include "gausstab.h"
#include <vector>
#include <algorithm>
using namespace std;typedef vector<B> V;
static B fac(int n){B r(1);for(int i=2;i<=n;i++)r=r*B(i);return r;}
// values at one point of chi_{nl}/exp(-k r) without rho^m, with normalisation; r, z balls
static void vals(int M,int m,B k,B r,B z,vector<B>&o){o.clear();B x=dbl(k*r),r2=r*r;static vector<vector<B>>nr;static int cM=-1,cm=-1;static vector<B>*dummy=nullptr;(void)dummy;
 if(cM!=M||cm!=m){nr.assign(M+1,vector<B>(M+1));for(int n=m+1;n<=M;n++)for(int l=m;l<n;l++)nr[n][l]=bsqrt(B(4)*fac(n-l-1)*inv(B(n)*fac(n+l))*B((2*l+1)*.5)*fac(l-m)*inv(fac(l+m)));cM=M;cm=m;} // times sqrt(k)
 vector<B>S(M+1);B s(1);for(int i=1;i<=m;i++)s=s*B(2*i-1);S[m]=s;if(m+1<=M)S[m+1]=B(2*m+1)*z*s;for(int l=m+1;l<M;l++)S[l+1]=(B(2*l+1)*z*S[l]-B(l+m)*r2*S[l-1])*inv(B(l-m+1));
 B sk=bsqrt(k),t=dbl(k);B tl(1);for(int i=0;i<m;i++)tl=tl*t; // (2k)^l r^l P_l^m = (2k)^l S_l rho^m
 vector<vector<B>>La(M+1);for(int l=m;l<M;l++){int q=M-l;La[l].resize(q);int al=2*l+1;La[l][0]=B(1);if(q>1)La[l][1]=B(1+al)-x;for(int i=1;i+1<q;i++)La[l][i+1]=((B(2*i+1+al)-x)*La[l][i]-B(i+al)*La[l][i-1])*inv(B(i+1));}
 vector<B>pw(M+1);pw[m]=tl;for(int l=m+1;l<=M;l++)pw[l]=pw[l-1]*t;
 for(int n=m+1;n<=M;n++)for(int l=m;l<n;l++)o.push_back(sk*nr[n][l]*pw[l]*S[l]*La[l][n-l-1]);}
static void block(double R,B k,int M,int m,vector<V>&O){const GN*la=M==8?LA8:M==12?LA12:LA16,*le=M==8?LE8:M==12?LE12:LE16;int d=0;for(int n=m+1;n<=M;n++)d+=n-m;O.assign(d,V(d));B a=half(B(R)),q=dbl(k*a),iq=inv(q),pre=bexp(-q)*iq;vector<B>u,v;
 vector<int>nn;for(int n=m+1;n<=M;n++)for(int l=m;l<n;l++)nn.push_back(n);
 for(int i=0;i<M;i++)for(int j=0;j<M;j++){B xi=B(1)+B(la[i].x,la[i].xr)*iq,et(le[j].x,le[j].xr),w=B(la[i].w,la[i].wr)*B(le[j].w,le[j].wr);B rA=a*(xi+et),rB=a*(xi-et),zA=a*(xi*et+B(1)),zB=a*(xi*et-B(1));
  B rh=sqr(a)*(sqr(xi)-B(1))*(B(1)-sqr(et)),c=pre*w*sqr(a)*(xi+et)*k;for(int s=0;s<m;s++)c=c*rh; // a^3(xi^2-eta^2)/r_B = a^2 (xi+eta)
  vals(M,m,k,rA,zA,u);vals(M,m,k,rB,zB,v);for(int p=0;p<d;p++){B t=c*u[p];for(int r=0;r<d;r++)O[p][r]=O[p][r]+t*v[r]*B(nn[r]);}}}
int main(){double a,b,eps0,nu;int m,j,M,bad_=0,cnt=0;while(scanf("%lf%lf%lf%lf%d%d%d",&a,&b,&eps0,&nu,&m,&j,&M)==7){if(M!=8&&M!=12&&M!=16)bad("M must be 8, 12 or 16");B k=bsqrt(-dbl(B(nu)*inv(B(1)-B(eps0))));B ik=inv(k);int d=0;vector<int>nn;for(int n=m+1;n<=M;n++)for(int l=m;l<n;l++){nn.push_back(n);d++;}
  int N=3*d;vector<V>A(N,V(N));vector<B>q(d);for(int i=0;i<d;i++)q[i]=nn[i]==M+1?B():bsqrt(ik*(inv(B(nn[i]))-inv(B(M+1))));
  vector<V>O[3];block(a,k,M,m,O[0]);block(b,k,M,m,O[1]);{double s=a+b;if(s-a!=b||s-b!=a)bad("a+b not exact");block(s,k,M,m,O[2]);}
  for(int i=0;i<d;i++)for(int r=0;r<d;r++){B f=q[i]*q[r];A[i][d+r]=O[0][i][r]*f;A[d+i][2*d+r]=O[1][i][r]*f;A[i][2*d+r]=O[2][i][r]*f;}
  for(int c=0;c<3;c++)for(int i=0;i<d;i++)A[c*d+i][c*d+i]=q[i]*q[i];
  B t=B(1)-B(eps0)-B(3)*ik*inv(B(M+1));
  // floating subspace iteration for j+2 leading vectors (guess only)
  int s=j+3;vector<vector<double>>Y(s,vector<double>(N));for(int i=0;i<s;i++)for(int r=0;r<N;r++)Y[i][r]=cos(1.+i*3.7*r+r*r*.013+(r%d==i));
  if(j>0)for(int it=0;it<400;it++){for(int i=0;i<s;i++){vector<double>w(N);for(int r=0;r<N;r++){double x=A[r][r].m*Y[i][r];for(int e=r+1;e<N;e++){x+=A[r][e].m*Y[i][e];w[e]+=A[r][e].m*Y[i][r];}w[r]+=x;}Y[i]=w;}
   for(int i=0;i<s;i++){for(int e=0;e<i;e++){double x=0;for(int r=0;r<N;r++)x+=Y[i][r]*Y[e][r];for(int r=0;r<N;r++)Y[i][r]-=x*Y[e][r];}double x=0;for(double y:Y[i])x+=y*y;x=1/sqrt(x);for(double&y:Y[i])y*=x;}}
  // t-A+4 sum_{i<j} y y^T positive definite => at most j eigenvalues of A are >= t
  vector<V>C(N,V(N));for(int r=0;r<N;r++)for(int e=0;e<=r;e++){B x=-A[e][r];if(e==r)x=x+t;for(int i=0;i<j;i++)x=x+B(4)*B(Y[i][r])*B(Y[i][e]);C[r][e]=x;}
  bool ok=true;double mp=1e9;for(int r=0;r<N&&ok;r++){for(int e=0;e<=r;e++){B x=C[r][e];for(int i=0;i<e;i++)x=x-C[r][i]*C[e][i];if(e<r)C[r][e]=x*inv(C[e][e]);else{mp=min(mp,x.lo());if(!(x.lo()>0)){ok=false;break;}C[r][r]=bsqrt(x);}}}
  printf("%s a %.17g b %.17g eps0 %.17g nu %.17g m %d j %d M %d pivot %.3g\n",ok?"OK":"NO",a,b,eps0,nu,m,j,M,mp);cnt++;bad_+=!ok;}
 printf("RESULT %s counts %d not %d\n",bad_?"NOT ALL":"ALL OK",cnt,bad_);}
