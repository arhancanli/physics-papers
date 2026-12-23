/* Kernels of program 1.  Conventional algorithms written out as loops, IEEE 754 double precision, no library calls except sqrt.
   Compile without -ffast-math:   cc -O3 -ffp-contract=off -shared -fPIC -o p1_kernels.so p1_kernels.c -lm
   mul : every entry of C is the sum of its k products, added in the order of the index l, so |fl(C)-AB| <= gamma_k |A||B|  (Higham, 3.13).
   chol: every entry a_ij (i>=j) is reduced by the products l_il l_jl one after the other, then divided or its root taken; if it returns 1,
         L L^T = A + E with |E| <= gamma_{n+1} |L||L^T|  (Higham, Theorem 10.3).                                                          */
#include <math.h>
#include <stdlib.h>
void mul(long n, long k, long m, const double *restrict A, const double *restrict B, double *restrict C){
  const long KB=48;
  for(long i=0;i<n*m;i++) C[i]=0.0;
  for(long l0=0;l0<k;l0+=KB){ long l1=l0+KB<k?l0+KB:k;
    for(long i=0;i<n;i++){ double *restrict c=C+i*m;
      for(long l=l0;l<l1;l++){ const double a=A[i*k+l]; const double *restrict b=B+l*m; if(a!=0.0) for(long j=0;j<m;j++) c[j]+=a*b[j]; } } }
}
int chol(long n, double *A){                    /* lower triangle of the row-major array A, overwritten by L; 1 = all pivots positive */
  const long NB=48; double *W=malloc(sizeof(double)*NB*(size_t)n); if(!W) return 0;
  for(long k0=0;k0<n;k0+=NB){ long k1=k0+NB<n?k0+NB:n;
    for(long i=k0;i<n;i++){ double *r=A+i*n;
      for(long j=k0;j<k1&&j<=i;j++){ const double *q=A+j*n; double s=r[j]; for(long l=k0;l<j;l++) s-=r[l]*q[l];
        if(i==j){ if(!(s>0.0)){ free(W); return 0; } r[j]=sqrt(s); } else r[j]=s/q[j]; } }
    for(long l=k0;l<k1;l++) for(long i=k1;i<n;i++) W[(l-k0)*n+i]=A[i*n+l];
    for(long i=k1;i<n;i++){ double *restrict r=A+i*n;
      for(long l=k0;l<k1;l++){ const double a=r[l]; const double *restrict w=W+(l-k0)*n; for(long j=k1;j<=i;j++) r[j]-=a*w[j]; } } }
  free(W); return 1;
}
