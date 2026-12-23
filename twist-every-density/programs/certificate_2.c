/* Second program for Proposition 10.2, written from the statement alone: J(eta) by upper sums on another mesh, and the certificate
   in interval arithmetic with outward rounding on 20000 cells of rho per row.
   usage: certificate_2 [control]      control: s = 1/20 in the place of 1/25; must be refused */
#include <stdio.h>
#include <math.h>
#include <fenv.h>
#pragma STDC FENV_ACCESS ON
typedef struct{double l,h;}I;
static double SD=25; /* s = 1/SD */
static double dn(double x){return nextafter(nextafter(x,-INFINITY),-INFINITY);} static double up(double x){return nextafter(nextafter(x,INFINITY),INFINITY);}
static I mk(double a,double b){I r={a,b};return r;} static I add(I a,I b){return mk(dn(a.l+b.l),up(a.h+b.h));} static I sub(I a,I b){return mk(dn(a.l-b.h),up(a.h-b.l));}
static I mul(I a,I b){double p[4]={a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h},l=p[0],h=p[0];for(int i=1;i<4;i++){if(p[i]<l)l=p[i];if(p[i]>h)h=p[i];}return mk(dn(l),up(h));}
static I q(double a,double b){double x=a/b;return mk(dn(x),up(x));}
static double J(double eta,int n){ /* cells [i,i+1]x[j,j+1]x[k,k+1]*pi/n, all ordered triples; library functions: relative safety 1e-13 */
  double h=M_PI/n,e=1e-13,s=0; static double om[2000],s2[2000];
  for(int i=0;i<n;i++){double c=2*sin(i*h/2)*sin(i*h/2);om[i]=c*(1-e);double a=sin(i*h),b=sin((i+1)*h);s2[i]=(i+1==n)?0:fmin(a*a,b*b)*(1-e);}
  double Q=4*h; /* cubes of side Q at the zeros */
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){double o=om[i]+om[j]; if(o/3>=eta)break; double t=0;
    for(int k=0;k<n;k++){double A=eta-(o+om[k])/3; if(A<=0)break; A=up(A)*(1+e);
      if((i<4||i>=n-4)&&(j<4||j>=n-4)&&(k<4||k>=n-4))continue;
      t+=A*sqrt(A)/sqrt(s2[i]+s2[j]+s2[k]);} s+=t;}
  s=s/((double)n*n*n)*(1+1e-10);
  double cub=Q/sin(Q)*(3*M_PI/4)*Q*Q/(M_PI*M_PI*M_PI), b[4]={1,3,3,1};
  for(int c=0;c<4;c++){double A=eta-c*(1+cos(Q))/3; if(A>0)s+=b[c]*A*sqrt(A)*cub*(1+1e-10);}
  return s;}
/* rows: 0<=k<6; returns lower bound of [eta rho-rho+G-GM/(4chi^2)-(2chi/3)J-s0 eta rho(1-rho)]/rho (or /rho^2 in row 0), G=rho*g, g in {1-rho,1} */
static I val(int k,I r,int high){ static const double E[6][2]={{0,1},{2,3},{2,3},{2,3},{4,5},{9,10}},C[6][2]={{17,5},{14,5},{3,1},{33,10},{13,5},{23,10}},JJ[6]={309,309,309,309,567,823};
  I one=mk(1,1),chi=q(C[k][0],C[k][1]),i4,g=high?one:sub(one,r),zb=sub(one,add(r,r)),s0=q(1,SD),j=q(JJ[k],10000),M,x;
  x=mul(mk(4,4),mul(chi,chi)); i4=mk(dn(1/x.h),up(1/x.l)); I tc=mul(q(2,3),chi),f=mul(mk(6,6),mul(zb,g)),G=mul(r,g),z=sub(one,mul(mk(4,4),r));
  if(k==0){ /* eta=5rho/2; M=rho*(12g+24-12... ) : M/rho = 12g +6(1-zb g... ) handled exactly: M=12G-6(1-eta)(1-4rho)+6 zb g, with g=1-rho or 1 */
    /* 6 zb g-6(1-5r/2)(1-4r) = r*(m1): g=1: -12+39-60r ; g=1-r: -12-6+39+(12-60)r */
    I m1=high?sub(mk(27,27),mul(mk(60,60),r)):sub(mk(21,21),mul(mk(48,48),r)); I Mr=add(mul(mk(12,12),g),m1);
    I lead=high?q(5,2):q(3,2); /* (eta rho-rho+G)/rho^2 = 5/2-1/rho+g/rho: g=1-> 5/2, g=1-rho -> 3/2 */
    I u2=mul(q(15,4),r); double a=u2.l>0?sqrt(u2.l):0,b=sqrt(u2.h); I u=mk(a>0?dn(a):0,up(b)); /* J<=J(2/3)u^5, u^5/rho^2=(15/4)^2 u */
    x=sub(lead,mul(i4,mul(g,Mr))); x=sub(x,mul(mul(tc,j),mul(q(225,16),u))); return sub(x,mul(mul(s0,q(5,2)),sub(one,r)));}
  I eta=q(E[k][0],E[k][1]);
  if(k==1)M=add(sub(mul(mk(12,12),G),mul(mk(6,6),mul(sub(one,eta),z))),f); else if(k==2)M=add(sub(mul(mk(12,12),G),mul(mk(6,6),z)),f); else M=add(sub(mk(8,8),mul(mk(12,12),G)),f);
  x=add(sub(eta,one),g); x=sub(x,mul(i4,mul(g,M))); I jr=mul(tc,j); jr=mk(dn(jr.l/r.h),up(jr.h/r.l)); x=sub(x,jr); return sub(x,mul(mul(s0,eta),sub(one,r)));}
int main(int argc,char**argv){ (void)argv; int control=argc>1; if(control)SD=20; double c[3]={.0309,.0567,.0823},e[3]={up(2./3),up(.8),.9*(1+1e-15)};int ok=1;
  for(int i=0;i<3;i++){double v=J(e[i],320);printf("J(%.4f) <= %.6f, claimed %.4f %s\n",e[i],v,c[i],v<=c[i]?"ok":"FAIL");ok&=v<=c[i];}
  double R[7]={0,.24,.25,.34,.39,.43,.5};
  for(int k=0;k<6;k++)for(int h=0;h<(k<3?2:1);h++){int N=20000;double lo=1e9;for(int i=0;i<N;i++){double a=R[k]+(R[k+1]-R[k])*i/N,b=R[k]+(R[k+1]-R[k])*(i+1)/N;I v=val(k,mk(k==0&&i==0?0:dn(dn(a)),up(up(b))),h);if(v.l<lo)lo=v.l;}
    printf("row %d G end %s: lower bound of F/rho%s = %.6f %s\n",k+1,h?"rho":"rho(1-rho)",k?"":"^2",lo,lo>0?"ok":"FAIL");ok&=lo>0;}
  if(control){printf(ok?"RESULT FAIL\n":"RESULT CONTROLS REFUSED\n");return ok;}
  printf(ok?"RESULT PASS\n":"RESULT FAIL\n");return !ok;}
