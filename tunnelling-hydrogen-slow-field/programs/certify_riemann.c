// Certificate, program 2 of 2, written separately from program 1. No closed forms, no derivatives: every integral is enclosed by one-sided Riemann sums of
// monotone integrands in IEEE double arithmetic with directed rounding. Compile with -O1 -frounding-math. Notation of Section 9 of the paper.
// gamma in [2/5,19/10], alpha(g)=1/(2/g^2+27/10-g/2) (increasing), b(g)=1-g^2/25 (decreasing).
// l(p)=1/sqrt(1+g^2(1-p)^2)-int_0^{1-p}da/sqrt(1+g^2a^2) (increasing in p).
// (C1) l(alpha)>0;  (C2) S-W_c=int_0^alpha p l dp>0;
// (C3) N(p)=Dtau(p)+int_p^alpha(q-p)l(q)dq-(alpha-p)^2(2alpha+p)/(6b)>0, Dtau(p)=int_0^{1-p}(1-(p+a)^2)/2[1/sqrt(b^2+g^2a^2)-1/sqrt(1+g^2a^2)]da;
// (C4) 2S+2alpha^3/(3b)<2/3, 2S=int_0^1(1-a^2)/sqrt(1+g^2a^2)da;  (A) (1/8-1/50)/c-z_+/(x+1/5)>0 and z(G,1)<0 for G in [0,2.3], x in [0,1].
// With the argument "control" the slope alpha is halved. This pair is not admissible, and the program must end with FAIL.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <fenv.h>
#pragma STDC FENV_ACCESS ON
typedef volatile double V;
static void dn(void){fesetround(FE_DOWNWARD);} static void up(void){fesetround(FE_UPWARD);}
static double csU(double g,double a){V r;dn();r=1+(g*a)*(g*a);r=sqrt(r);up();r=1/r;return r;}   // upper bound of 1/sqrt(1+g^2a^2) (g,a lower)
static double csL(double g,double a){V r;up();r=1+(g*a)*(g*a);r=sqrt(r);dn();r=1/r;return r;}   // lower bound (g,a upper)
static double bsL(double b,double g,double a){V r;up();r=b*b+(g*a)*(g*a);r=sqrt(r);dn();r=1/r;return r;}
#define NP 400
static double ll[NP+1],pl[NP+1],pu[NP+1];
int main(int argc,char**argv){int control=argc>1;(void)argv; double mC1=9,mC2=9,mC3=9,mx4=0,gap[4]={0,0,0,0};
 int nb=7500,n0=4000;
 for(int i=0;i<nb;i++){ V gl,gu,al,au,bl,bu,t; dn();gl=0.39999999999999997+1.5*i/nb;up();gu=0.4000000000000001+1.5*(i+1)/nb; if(i==nb-1&&gu<1.9)gu=1.9000000000000001;
  dn();t=gl*gl;up();t=2/t;t=t+2.7000000000000002;t=t-gl/2;dn();al=1/t;up();t=gu*gu;dn();t=2/t;t=t+2.6999999999999997;V hh;up();hh=gu/2;dn();t=t-hh;up();au=1/t; if(control){al=al/2;au=au/2;}
  up();t=gu*gu/25;dn();bl=1-t;t=gl*gl/25;up();bu=1-t;
  // p grid on [0,al]: p_k=al*k/NP ; upper bound of v(1-p_k) with g=gl, left endpoints
  double x0h; for(int k=0;k<=NP;k++){dn();pl[k]=(double)al*k/NP;up();pu[k]=(double)al*k/NP;}
  up();V xt=1-pl[NP];x0h=xt; V s=0; for(int j=0;j<n0;j++){V a;dn();a=x0h*j/n0;double c=csU(gl,a);up();V w=x0h/n0;s=s+w*c;}
  for(int k=NP;k>=0;k--){ V xu,xl;up();xu=1-pl[k]; if(k<NP){dn();xl=1-pu[k+1];double c=csU(gl,xl);up();V w=pu[k+1]-pl[k];s=s+w*c;} double c=csL(gu,xu);dn();ll[k]=c-s;}
  if(!(ll[NP]>0)){printf("FAIL C1 %g %g\n",(double)gl,ll[NP]);puts("RESULT FAIL");return 1;} if(ll[NP]<mC1)mC1=ll[NP];
  V L=0;for(int k=0;k<NP;k++){V w;dn();w=pl[k+1]-pu[k];if(w<0)w=0;if(ll[k]>=0)L=L+(w*pl[k])*ll[k];else{V m=-ll[k],q;up();w=pu[k+1]-pl[k];q=(w*pu[k+1])*m;dn();L=L-q;}}
  // remaining part alpha>al has l>0
  if(!(L>0)){printf("FAIL C2 %g %g\n",(double)gl,(double)L);puts("RESULT FAIL");return 1;} {double r=L/(au*au*au);if(r<mC2)mC2=r;}
  // C4
  V S2=0;for(int j=0;j<n0;j++){V a;dn();a=(double)j/n0;double c=csU(gl,a);dn();V aa=a*a;up();S2=S2+((1-aa)*c)/n0;}
  V e;up();e=au*au*au;e=2*e;V de;dn();de=3*bl;up();e=e/de;V cl=S2+e; if(!(cl<0.6666666666666666)){printf("FAIL C4 %g %g\n",(double)gl,(double)cl);puts("RESULT FAIL");return 1;} if(cl>mx4)mx4=cl;
  // lower bound of 2S for gap
  V Sl=0;for(int j=0;j<n0;j++){V a;up();a=(double)(j+1)/n0;double c=csL(gu,a);up();V aa=a*a;dn();V o=1-aa;if(o<0)o=0;Sl=Sl+(o*c)/n0;}
  up();V gp=cl/Sl;gp=gp-1; double G[4]={.5,1,1.5,1.9};for(int q=0;q<4;q++)if(gl<G[q]-1e-9&&gp>gap[q])gap[q]=gp;
  // C3 every 5th box width: use same box, p boxes: k0..k0+ST
  if(i%5==0){ V g2u; up();g2u=0.4000000000000001+1.5*(i+5)/nb; if(g2u>1.9)g2u=1.9000000000000001; V al2=al,au2,bl2,bu2=bu; up();t=g2u*g2u;dn();t=2/t;t=t+2.6999999999999997;up();hh=g2u/2;dn();t=t-hh;up();au2=1/t; if(control)au2=au2/2;t=g2u*g2u/25;dn();bl2=1-t;
   // recompute l lower bounds with gu=g2u on the grid
   static double l2[NP+1]; for(int k=0;k<=NP;k++){V xu;up();xu=1-pl[k];double c=csL(gu,xu),c2=csL(g2u,xu);V dlt;up();dlt=c-c2;up();V vU=c-ll[k];(void)vU;dn();l2[k]=ll[k]-dlt; V tiny;up();tiny=1e-15;dn();l2[k]=l2[k]-tiny;}
   int ST=10,na=1000; for(int k0=0;k0<=NP;k0+=ST){ // p in [pl[k0],pu[k0+ST]] ; last one: p in [al, au2]
     double pa=pl[k0],pb=k0<NP?pu[k0+ST]:au2; V T=0,X;dn();X=1-pb;
     for(int j=0;j<na;j++){V a1,a2;up();a1=X*(j+1)/na;V sq=(pb+a1);sq=sq*sq;dn();V o=(1-sq)/2;if(o<0)o=0; double A=bsL(bu2,g2u,a1); // 1/sqrt(b^2+..) - 1/sqrt(1+..) at (bu,g2u); D decreasing in a too
        dn();a2=X*(j+1)/na;double B=csU(g2u,a2);dn();V D=A-B;if(D<0)D=0;T=T+(o*D)*(X/na);}
     // int_p^alpha (q-p) l(q) dq, cells
     V M=0;for(int k=k0;k<NP;k++){V wl,wu,lo,hi;dn();wl=pl[k+1]-pu[k];if(wl<0)wl=0;up();wu=pu[k+1]-pl[k];dn();lo=pl[k]-pb;if(lo<0)lo=0;up();hi=pu[k+1]-pa;
        if(l2[k]>=0){dn();M=M+(wl*lo)*l2[k];}else{V m=-l2[k],q;up();q=(wu*hi)*m;dn();M=M-q;}}
     V u1;up();u1=au2-pa;V u2=2*au2+pb;V R=(u1*u1)*u2;V d6;dn();d6=6*bl2;up();R=R/d6;dn();V Nn=T+M;Nn=Nn-R;
     if(!(Nn>0)){printf("FAIL C3 g=%g p=%g T=%g M=%g R=%g\n",(double)gl,pa,(double)T,(double)M,(double)R);puts("RESULT FAIL");return 1;} double r=Nn/(g2u*g2u);if(r<mC3)mC3=r; }
  }}
 fesetround(FE_TONEAREST);
 printf("C1 min l(alpha)>=%.5f C2 min (S-W_c)/alpha^3>=%.6f C3 min N/g^2>=%.6f C4 max closed<=%.6f\n",mC1,mC2,mC3,mx4);
 printf("relative gap closed/(2S)-1 at most, gamma up to .5,1,1.5,1.9: %.5f %.5f %.5f %.5f\n",gap[0],gap[1],gap[2],gap[3]);
 // (A)
 double w=9,zm=-9;int NG=460,NX=200,SUB=20;for(int i=0;i<NG;i++){V Gl,Gu;dn();Gl=2.3*i/NG;if(i==0)Gl=0;up();Gu=2.3000000000000003*(i+1)/NG;V z0=0,z2=0,xl,xu;
  for(int j=0;j<NX;j++){double zz2=z2; for(int q=0;q<SUB;q++){int m=j*SUB+q,TT=NX*SUB;V a,b;dn();a=(double)m/TT;up();b=(double)(m+1)/TT;double c=csU(Gl,a);up();z0=z0+c/TT;double c2=csL(Gu,b);dn();z2=z2+((a*a)*c2)/TT;}
   up();V z=z0/8;V h=zz2/2;z=z-h;if(z<0)z=0;dn();xl=(double)j/NX;up();xu=(double)(j+1)/NX;V rr;dn();V den=xl+0.19999999999999998;up();rr=z/den;double c=csL(Gu,xu);dn();V v=0.10499999999999998*c;v=v-rr;if(v<w)w=v;}
  up();V ze=z0/8;V h=z2/2;ze=ze-h;if(ze>zm)zm=ze;}
 fesetround(FE_TONEAREST);printf("A margin>=%.6f z(G,1)<=%.6f\n",w,zm);if(!(w>=0.0140&&zm<=-0.0007)){puts("FAIL A");puts("RESULT FAIL");return 1;} puts("RESULT certify_riemann PASSED");return 0;}
