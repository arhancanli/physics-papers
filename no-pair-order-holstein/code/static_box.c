/* Inequality (S) of Section 11, third program: ordinary double precision (NOT rigorous about rounding; margin 1e-9 kept).
   Boxes in the variables (alpha, e, mu) with G = H(alpha,e) = sqrt((alpha-e)^2+T) - e; recursion, corner values. Units kappa = 1, T = 4 tau^2 = 2/d.
   Checks: alpha in [0,g], e in [0,inf), mu in [-1,1]: gain <= -marg; |mu| >= 1 separately. Build: cc -O2 -o static_box static_box.c -lm */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
static double U,T,g,marg; static long n; static int maxd;
static double H(double x,double e){ double d=x-e; return sqrt(d*d+T)-e; }
static double E(double z){ return 1.0/z-1.0; }         /* e = 1/z-1, z in (0,1] covers [0,inf) */
static int rec(double a1,double a2,double z1,double z2,double m1,double m2,int dep){
  double e1=E(z2), e2=(z1<=0)?1e6:E(z1);              /* e in [e1,e2] */
  n++; if(dep>maxd) maxd=dep;
  double Gmax=fmax(H(a1,e1),H(a2,e1));                 /* H decreasing in e, convex in alpha */
  if(H(a1,e1)-a1<0) return 1;                          /* G-alpha<0 in the whole box (decreasing in both): impossible */
  double qmin=H(a2,e2)-a2, ymin=H(a1,e2)+a1, et=1e6;
  if(qmin>1e-7){ et=0.5*(T/qmin-ymin); if(et<0) et=0; if(et>1e6) et=1e6; }
  double best=1e9;
  for(int i=0;i<=36;i++){ double r=g+(1.7*U-g)*i/36.0, c,v;
    v=fmax(H(r,e2),r); /* level +r: (r-a)(r+a+2mu)/2U, bilinear pieces, sup over the box */
    c=-1e9; for(int k=0;k<2;k++){ double m=k?m2:m1; double as=-m; if(as<a1)as=a1; if(as>a2)as=a2; double w=((r+m)*(r+m)-(as+m)*(as+m))/(2*U); if(w>c)c=w; }
    if(Gmax+c-v<best) best=Gmax+c-v;
    v=fmax(H(r,et),r);
    c=-1e9; for(int k=0;k<2;k++){ double m=k?m2:m1; double as=-m; if(as<a1)as=a1; if(as>a2)as=a2; double w=((m-r)*(m-r)-(as+m)*(as+m))/(2*U); if(w>c)c=w; }
    if(Gmax+c-v<best) best=Gmax+c-v; }
  if(best<=-marg-1e-9) return 1;
  if(dep>45){ printf("OPEN box a[%g,%g] e[%g,%g] mu[%g,%g] %g\n",a1,a2,e1,e2,m1,m2,best); return 0; }
  double wa=a2-a1, wz=(z2-z1)*2, wm=m2-m1, h;
  if(wa>=wz&&wa>=wm){ h=.5*(a1+a2); return rec(a1,h,z1,z2,m1,m2,dep+1)&&rec(h,a2,z1,z2,m1,m2,dep+1);}
  if(wz>=wm){ h=.5*(z1+z2); return rec(a1,a2,z1,h,m1,m2,dep+1)&&rec(a1,a2,h,z2,m1,m2,dep+1);}
  h=.5*(m1+m2); return rec(a1,a2,z1,z2,m1,h,dep+1)&&rec(a1,a2,z1,z2,h,m2,dep+1);
}
static int one(int d,double U_,double g_,double marg_){ U=U_; g=g_; marg=marg_; T=2.0/d; n=0; maxd=0;
  /* mu>=1, level -U (and mirror image): decreasing in mu, so mu=1; step 1e-4, Lipschitz constant 3 */
  double w=-9; for(int i=-10000;i<=10000;i++){ double a=g*i/10000.; double x=(U*U-a*a-2*(U+a))/(2*U)+sqrt(a*a+T)-U; if(x>w)w=x; }
  w+=3e-4; int ok=rec(0,g,0,1,-1,1,0)&&w<-0.12;
  printf("d=%d U=%g kappa g=%g delta=%g: %s | boxes %ld, depth %d | mu >= 1: at most %.4f\n",d,U,g,marg,ok?"passed":"NOT PASSED",n,maxd,w); return ok; }
int main(void){ int a=one(2,1.75,1.002,0.002), b=one(3,1.5,1.001,0.0004);
  printf("RESULT static_box_c: %s\n",a&&b?"PASSED (double precision, not rigorous)":"FAILED"); return !(a&&b); }
