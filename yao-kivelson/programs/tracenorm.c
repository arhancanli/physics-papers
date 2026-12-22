/* Vacuum energies -Tr|A|/4 of many gauge fields: A real antisymmetric, G=A^T A built from the bond list (three entries per row), eigenvalues of G by LAPACK dsyev.
   Compile: cc -O3 -shared -fPIC -o tracenorm.so tracenorm.c -framework Accelerate   (macOS)   or   ... -llapack -lm   (Linux) */
#include <math.h>
#include <string.h>
extern void dsyev_(const char*,const char*,const int*,double*,const int*,double*,double*,const int*,int*);
/* n sites; nt triangle bonds (triangle, j, k) with A[j][k]=2 chi; no outer bonds (j,k) with A[j][k]=2 x s */
int vacuum_energies(long N,int n,int nt,const int*tri,int no,const int*out,int ntri,const signed char*chi,const signed char*s,double x,double*E){
  double A[128][3],G[128*128],w[128],work[128*40]; int col[128][3],fill[128],lw=128*40,info;
  for(long q=0;q<N;q++){ const signed char*c=chi+q*ntri,*u=s+q*no; memset(fill,0,sizeof fill);
    for(int b=0;b<nt;b++){int j=tri[3*b+1],k=tri[3*b+2]; double v=2.*c[tri[3*b]]; col[j][fill[j]]=k;A[j][fill[j]++]=v; col[k][fill[k]]=j;A[k][fill[k]++]=-v;}
    for(int b=0;b<no;b++){int j=out[2*b],k=out[2*b+1]; double v=2.*x*u[b]; col[j][fill[j]]=k;A[j][fill[j]++]=v; col[k][fill[k]]=j;A[k][fill[k]++]=-v;}
    memset(G,0,sizeof(double)*n*n);
    for(int r=0;r<n;r++) for(int a=0;a<fill[r];a++) for(int b=0;b<fill[r];b++) G[col[r][a]*n+col[r][b]]+=A[r][a]*A[r][b];
    dsyev_("N","U",&n,G,&n,w,work,&lw,&info); if(info) return 1;
    double t=0; for(int i=0;i<n;i++) t+=sqrt(w[i]>0?w[i]:0); E[q]=-t/4; }
  return 0; }
