/* Program 2 for Lemma 9: UPPER bound for kappa(alpha), alpha = 1/0.78, by another method: outer polygons for the set of all vectors y(l)
   reachable from (0,1); mean value of p in cells.  Double precision; every new number is enlarged by the factor UP = 1+1e-13, which exceeds
   the rounding errors of the few operations before it; the intersections of neighbouring lines are enlarged by 1+1e-11.
   usage: kappa_polygon [alpha] ; prints a RESULT line for the default alpha */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define UP (1+1e-13)
int main(int c,char**v){
  double al = c>1 ? atof(v[1]) : 1/0.78; int N=800,M=130,J=3000; double d=1.0/N, pi=acos(-1.0);
  double ch=2*sinh(al*d/2)*sinh(al*d/2)*UP, sh=sinh(al*d)*UP;
  double *A=malloc(J*8),*B=malloc(J*8),*zc=malloc((M+1)*8),*zs=malloc((M+1)*8),*h=malloc((M+1)*8),*px=malloc((M+2)*8),*py=malloc((M+2)*8);
  for(int j=0;j<J;j++){ double a=sin(pi*j/(2.0*J)),b=sin(pi*(j+1)/(2.0*J)); double ql=a*a*(1-1e-15), qr=(j==J-1)?1:b*b*(1+1e-15);
    A[j]=pow(1-ql,d)*UP; B[j]=pow(qr,d)*UP; }                       /* cell [ql,qr]: (1-q)^d <= A, q^d <= B */
  for(int i=0;i<=M;i++){ zc[i]=(i==M)?0:cos(pi*i/(2.0*M)); zs[i]=(i==0)?0:sin(pi*i/(2.0*M)); }
  int n=1; px[0]=0; py[0]=1;
  for(int s=0;s<N;s++){
    for(int i=0;i<=M;i++) h[i]=0;
    for(int q=0;q<n;q++) for(int j=0;j<J;j++){
      double x=(A[j]+ch)*px[q]+sh*py[q], y=(B[j]+ch)*py[q]+sh*px[q];
      for(int i=0;i<=M;i++){ double w=zc[i]*x+zs[i]*y; if(w>h[i]) h[i]=w; } }
    for(int i=0;i<=M;i++) h[i]=h[i]*UP+1e-300;                       /* outer polygon {z_i.y <= h_i} */
    n=0; for(int i=0;i<M;i++){ double det=zc[i]*zs[i+1]-zs[i]*zc[i+1], x=(h[i]*zs[i+1]-h[i+1]*zs[i])/det, y=(zc[i]*h[i+1]-zc[i+1]*h[i])/det;
      if(x<0)x=0; if(y<0)y=0; px[n]=x*(1+1e-11)+1e-15; py[n]=y*(1+1e-11)+1e-15; n++; } }
  double k=h[0]*(1+1e-11);
  if(c>1) printf("alpha %.7f kappa <= %.6f\n",al,k); else printf("RESULT kappa_polygon: %s kappa(1/0.78) <= %.6f\n", k<1?"PASSED":"FAILED",k);
  return k<1?0:1; }
