// Second internal check: worm Monte Carlo for the rotor H = r sum n^2 - sum_b cos(th_x-th_y) (J=1, r=E_C/E_J=U/2J), T=1/beta, zero offset.
// Currents on L^d x M: time bonds exp(-e r n^2), space bonds I_j(e), e=beta/M (Strang splitting, error O(e^2)). < 20 MB.
// usage: worm d L M beta r moves seed     prints <W^2> per direction (stiffness*L^(d-2)*beta/J), <N^2>, S = chi/e with errors from 20 blocks
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static uint64_t s[4]; static inline uint64_t rl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t nx(void){uint64_t r=rl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rl(s[3],45);return r;}
static inline double u(void){return (nx()>>11)*0x1p-53;}
static double bes(int n,double x){double t=1,a=0;for(int i=1;i<=n;i++)t*=x/2/i;for(int k=1;k<60;k++){a+=t;t*=x*x/4/k/(k+n);}return a;}
int main(int c,char**v){int d=atoi(v[1]),L=atoi(v[2]),M=atoi(v[3]);double b=atof(v[4]),r=atof(v[5]);long mv=atol(v[6]);uint64_t z=atol(v[7]);
 for(int i=0;i<4;i++){z+=0x9e3779b97f4a7c15ULL;uint64_t q=z;q=(q^(q>>30))*0xbf58476d1ce4e5b9ULL;q=(q^(q>>27))*0x94d049bb133111ebULL;s[i]=q^(q>>31);}
 int V=1;for(int i=0;i<d;i++)V*=L;int N=V*M,D=d+1;double e=b/M;
 int*nb=malloc(sizeof(int)*N*2*D);int16_t*cu=calloc(N*D,sizeof(int16_t));signed char*wr=calloc(N*2*D,1);
 for(int a=0;a<N;a++){int st=1;for(int m=0;m<D;m++){int l=m<d?L:M,x=(a/st)%l;nb[a*2*D+2*m]=a+((x+1)%l-x)*st;nb[a*2*D+2*m+1]=a+((x+l-1)%l-x)*st;wr[a*2*D+2*m]=x==l-1;wr[a*2*D+2*m+1]=x==0?-1:0;st*=l;}}
 enum{K=24};double up[2][2*K+1];// ratio w(j+1)/w(j), index j+K
 for(int j=-K;j<=K;j++){up[0][j+K]=bes(abs(j+1),e)/bes(abs(j),e);up[1][j+K]=exp(-e*r*(2*j+1));}
 long W[4]={0};int I=0,Q=0;double res[20][3];long th=mv/5,bl=mv/20;
 for(int k=-1;k<20;k++){long n=k<0?th:bl,zc=0;double w2=0,n2=0;
  for(long t=0;t<n;t++){
   if(I==Q){zc++;for(int m=0;m<d;m++)w2+=(double)W[m]*W[m];n2+=(double)W[d]*W[d];I=Q=(int)(((nx()>>32)*(uint64_t)N)>>32);}
   int g=(int)(((nx()>>32)*(uint64_t)(2*D))>>32),m=g>>1,ty=m==d;double R;int o;
   if(!(g&1)){o=Q*D+m;int j=cu[o];if(abs(j)>=K-1)exit(2);R=up[ty][j+K];if(R>=1||u()<R){cu[o]++;W[m]+=wr[Q*2*D+g];Q=nb[Q*2*D+g];}}
   else{int q=nb[Q*2*D+g];o=q*D+m;int j=cu[o];if(abs(j)>=K-1)exit(2);R=1/up[ty][j-1+K];if(R>=1||u()<R){cu[o]--;W[m]+=wr[Q*2*D+g];Q=q;}}
  }
  if(k>=0){res[k][0]=w2/d/zc;res[k][1]=n2/zc;res[k][2]=(double)n/zc;}}
 printf("d %d L %d M %d beta %g r %.4f",d,L,M,b,r);
 for(int q=0;q<3;q++){double a=0,y=0;for(int k=0;k<20;k++)a+=res[k][q]/20;for(int k=0;k<20;k++)y+=(res[k][q]-a)*(res[k][q]-a);printf("  %s %.5f %.5f",q==0?"W2":q==1?"N2":"S",a,sqrt(y/380));}
 printf("\n");return 0;}
