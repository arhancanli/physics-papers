/* Numbers of Table 2, program 2: largest E with (c-k t-a T)E <= t f(2E)+T h(E/6), by a downward scan in log E.  cc -O2 -o numbers_lr_2 numbers_lr_2.c -lm */
#include <stdio.h>
#include <math.h>
static void one(double d,double c,int m,double t,double T,int g){
 double s=m+2,lR=1/sqrt(2*(4*(m+1)+32./3)),ku=s*s+16*s/3-1,l=1/sqrt(ku*11/3.);
 double k=6+lR*(4*(m+1)+32./3)+0.5*(1/lR-1)+l*ku+3./11*(1/l-1);
 double D=6.*(m+1)*(m+1)+8*(m+1)-1,a=0;while(log(4*exp(-a)+exp(-4*a))+D*log(D/(D-1))+log(D-1)>0)a+=1e-6; a+=log(g)/6.;
 double X=c-k*t-a*T;if(X<=0){printf("d/a=%g no bound\n",d);return;}
 double E;for(E=(3*t+T)/X+1;E>1e-290;E*=1-1e-6){double y=2*E,f=y<=3?sqrt(12*y)-y:3,P=E/6,h=P*(D-1)*M_E<=1?-P*log((D-1)*P):1/((D-1)*M_E);if(X*E<=t*f+T*h)break;}
 printf("RESULT d/a=%g t/V=1/%.0f T/V=%.5f g=%d: kappa %.4f alpha %.4f eps %.4f\n",d,1/t,T,g,k,a,0.375*E*(1+2e-6));}
int main(void){double d[6]={1,1.5,2,3,4,5},c[6]={.07862,.05728,.04875,.04155,.03822,.03616};int m[6]={3,6,9,15,21,27},q[6][2]={{283,400},{472,700},{647,1000},{964,1500},{1261,2000},{1551,2500}},h[6][2]={{500,500},{1000,1000},{1500,1000},{2000,1500},{3000,2000},{3000,2000}};
 for(int i=0;i<6;i++){for(int j=0;j<2;j++)one(d[i],c[i],m[i],1./q[i][j],0,2);one(d[i],c[i],m[i],1./h[i][0],1./h[i][1],2);}one(1,.07862,3,1/1000.,1/200.,2);return 0;}
