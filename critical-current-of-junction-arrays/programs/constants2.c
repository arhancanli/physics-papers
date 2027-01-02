/* Constants and tables, second program, written separately from constants_check.py: subdivision with a derivative bound, Simpson integrals, another search. */
#include <stdio.h>
#include <math.h>
typedef long double L;
static L p(L z,L A){L g=(1-z)*(1-z)*(1+2*z);return (1+2*z)*(A*z*z*z*z+2*g*g)-(1+z+z*z)*(1+z+z*z);} /* >=0 <=> g'^2/(4g)<=A+2g^2 */
static L simp(L(*f)(L),L a,L b,int n){L h=(b-a)/n,s=f(a)+f(b);for(int i=1;i<n;i++)s+=f(a+i*h)*(i&1?4:2);return s*h/3;}
static L c2(L y){return powl(1-y,4)*expl(4*y);} static L f1(L y){return y*y*(1-y)*(1-y)*expl(4*y);} static L f2(L y){return y>=1?0:(1/((1-y)*(1-y))-1-2*y)*c2(y);}
static L Q; static L V(L x){return cosl(Q)-cosl(x)-(x-Q)*sinl(Q);}
static L S(L q){Q=q;L e=2*3.141592653589793238462643L; if(q>0){L a=3.141592653589793238462643L-q,b=2*3.141592653589793238462643L+q;for(int i=0;i<200;i++){L m=(a+b)/2;if(V(m)>0)a=m;else b=m;}e=a;}
  /* substitution x=q+(e-q)*t^2(3-2t) */ int n=40000;L s=0;for(int i=0;i<n;i++){L t=(i+.5L)/n,x=q+(e-q)*t*t*(3-2*t),v=V(x);if(v>0)s+=sqrtl(2*v)*(e-q)*6*t*(1-t)/n;}return 2*s;}
static L lifeA(L R,L q,L d){L s2=.5L/sqrtl(R*sinl(2*d));if(3.141592653589793238462643L/2-4*d-q<sqrtl(3*s2))return -1e9;L a=3.141592653589793238462643L/2-2*d-q,K=fmaxl(d*d*d/6,4/(R*d*d));return a*a/(4*s2)+logl(.01L/(3*K*1000));}
static L lifeB(L R,L q,L d){L s2=2/3.141592653589793238462643L/sqrtl(R*sinl(2*d));if(3.141592653589793238462643L/2-4*d-q<sqrtl(3*s2))return -1e9;L a=3.141592653589793238462643L/2-2*d-q,K=fmaxl(d*d*d/6,16/(R*d*d)),X=a*a/(4*s2);
  L t=0; for(int i=0;i<400;i++){L r=X+logl(.01L/(24*3*17.4L*K)); /* t+3 log(4e11 e^t+3)=r */ L e=4*expl(1)*11; L g=t+3*(t>50?logl(e)+t:logl(e*expl(t)+3))-r; t-=g/4;} return t;}
int main(void){int N=1<<22;L lo=1e9;for(int i=0;i<=N;i++){L v=p((L)i/N,21);if(v<lo)lo=v;}
  /* |dp/dz|<=: crude 400 on [0,1] */ printf("claim 1, A=21: grid minimum %.6Lf, minus 400*h/2=%.6Lf -> %s\n",lo,lo-200.0L/N,lo-200.0L/N>0?"PROVED":"FAIL");
  lo=1e9;for(int i=0;i<=N;i++){L v=p((L)i/N,19);if(v<lo)lo=v;}printf("control A=19: minimum %.4Lf (must be negative)\n",lo);
  L a=simp(f1,0,1,20000),b=simp(f2,0,1-1e-9L,20000),eb=2*expl(-1.5L)*(a/2+b);printf("I1=%.5Lf I2=%.5Lf e_b/K<=%.4Lf\n",a,b,eb);
  L x=3;for(int i=0;i<200;i++)x=(21/8.0L+eb*sqrtl(x))/.75L;printf("X/P<=%.4Lf norm factor %.4Lf\n",x,sqrtl(2*x));
  printf("S/sqrt(J/U): %.3Lf %.3Lf %.3Lf; eta=.05: %.3Lf\n",S(0),S(.3L),S(1),S(3.141592653589793238462643L/2-.05L)/powl(.05L,2.5L));
  L qs[2]={.3L,1};L xs[6]={1e4,3e4,1e5,3e5,1e6,1e7},ys[5]={1e5,1e6,3e6,1e7,1e8};L w=2*3.141592653589793238462643L*20e9L;
  for(int j=0;j<2;j++)for(int i=0;i<6;i++){L R=xs[i]/8,m=-1e9;for(L d=1e-4L;d<.4L;d+=3e-5L){L v=lifeA(R,qs[j],d);if(v>m)m=v;}if(m<-1e8)printf("T1 q=%.1Lf %.0Le none\n",qs[j],xs[i]);else printf("T1 q=%.1Lf %.0Le log10(t/s)=%.1Lf\n",qs[j],xs[i],floorl(10*((m-logl(w*sqrtl(R)))/logl(10)))/10);}
  for(int j=0;j<2;j++)for(int i=0;i<5;i++){L R=ys[i]/8,m=-1e9;for(L d=1e-4L;d<.4L;d+=1e-4L){L v=lifeB(R,qs[j],d);if(v>m)m=v;}if(m<-1e8)printf("T2 q=%.1Lf %.0Le none\n",qs[j],ys[i]);else printf("T2 q=%.1Lf %.0Le log10(t/s)=%.1Lf\n",qs[j],ys[i],floorl(10*((m-logl(w*sqrtl(R)))/logl(10)))/10);}
  return 0;}
