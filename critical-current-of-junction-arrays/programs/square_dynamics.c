// True dynamics of a periodic 3 x 3 array of rotors (d = 2) in the charge basis: |n_x| <= C, total charge 0, random static offset charges,
// a static phase q on every bond of direction 1 (a flux 3q). Start: a Gaussian around the twist q (not the state of the theorem).
// Arguments: C U/J q T(JU)^(1/2) steps keep|lose. keep: the current at the end is at least 0.9 of its start; lose: below 0.3 of it.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
#include <string.h>
#include <sys/resource.h>
typedef double complex cd; static int C,B; static long *off; static int *pos,*sumL,*sumR; static long nst; static int nL,nR,pw[9]; static double *dia; static int (*lab)[2]; static double U,J,q;
static signed char *dl,*dr;
static long rk(int a,int b){return off[a]+pos[b];}
static void build(double*nu){B=2*C+1;nL=1;for(int i=0;i<5;i++){pw[i]=nL;nL*=B;}nR=1;for(int i=5;i<9;i++){pw[i]=nR;nR*=B;}
 sumL=malloc(nL*4);sumR=malloc(nR*4);pos=malloc(nR*4);off=malloc(nL*8);long cnt[200]={0};
 for(int b=0;b<nR;b++){int s=0,t=b;for(int i=0;i<4;i++){s+=t%B-C;t/=B;}sumR[b]=s;pos[b]=cnt[s+100]++;}
 dl=malloc(5*nL);dr=malloc(4*nR);for(int a=0;a<nL;a++)for(int i=0;i<5;i++)dl[5*a+i]=(a/pw[i])%B;for(int b=0;b<nR;b++)for(int i=5;i<9;i++)dr[4*b+i-5]=(b/pw[i])%B;
 nst=0;for(int a=0;a<nL;a++){int s=0,t=a;for(int i=0;i<5;i++){s+=t%B-C;t/=B;}sumL[a]=s;off[a]=nst;nst+=cnt[-s+100];}
 dia=malloc(nst*8);lab=malloc(nst*8);
 for(int a=0;a<nL;a++)for(int b=0;b<nR;b++)if(sumL[a]+sumR[b]==0){long r=rk(a,b);lab[r][0]=a;lab[r][1]=b;double e=0;int t=a;for(int i=0;i<9;i++){if(i==5)t=b;double n=t%B-C-nu[i];t/=B;e+=U/2*n*n;}dia[r]=e+18*J;}}
static inline int dig(int a,int b,int i){return i<5?dl[5*a+i]:dr[4*b+i-5];}
static int bi[18],bj[18];static double bq[18];
// e^{i(theta_j-theta_i+q)} raises n_j, lowers n_i
static void hop(const cd*f,cd*o,int b,cd up,cd dn){int i=bi[b],j=bj[b];for(long r=0;r<nst;r++){int a=lab[r][0],c=lab[r][1];int di=dig(a,c,i),dj=dig(a,c,j);
  if(dj>0&&di<B-1){int a2=a,c2=c;if(j<5)a2-=pw[j];else c2-=pw[j];if(i<5)a2+=pw[i];else c2+=pw[i];o[r]+=up*f[rk(a2,c2)];}
  if(di>0&&dj<B-1){int a2=a,c2=c;if(j<5)a2+=pw[j];else c2+=pw[j];if(i<5)a2-=pw[i];else c2-=pw[i];o[r]+=dn*f[rk(a2,c2)];}}}
static void H(const cd*f,cd*o){for(long r=0;r<nst;r++)o[r]=dia[r]*f[r];for(int b=0;b<18;b++){cd p=cexp(I*bq[b]);hop(f,o,b,-J/2*p,-J/2*conj(p));}}
static double sn(const cd*f,cd*w,int b){memset(w,0,nst*sizeof(cd));cd p=cexp(I*bq[b]);hop(f,w,b,p/(2*I),-conj(p)/(2*I));cd s=0;for(long r=0;r<nst;r++)s+=conj(f[r])*w[r];return creal(s);}
int main(int c,char**v){C=atoi(v[1]);U=atof(v[2]);J=1;q=atof(v[3]);double T=atof(v[4]);int ns=atoi(v[5]);double nu[9]={.31,-.42,.17,.08,-.25,.44,-.13,.36,-.05};double sh=0;for(int i=0;i<9;i++)sh+=nu[i];
 build(nu);int m=0;for(int a=0;a<3;a++)for(int b=0;b<3;b++){bi[m]=3*a+b;bj[m]=3*((a+1)%3)+b;bq[m++]=q;bi[m]=3*a+b;bj[m]=3*a+(b+1)%3;bq[m++]=0;}
 // start: Gaussian in the phases around v=0, stiffness J cos q (at least .3), written in the charges, gauge factor e^{i(nu+w)v}
 double S[9][9];double Jc=fmax(cos(q),.3);for(int x=0;x<9;x++)for(int y=0;y<9;y++){S[x][y]=0;for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a||b){double k=2*M_PI/3;double e1=2-2*cos(k*a),e2=2-2*cos(k*b);S[x][y]+=sqrt(U/(Jc*e1+J*e2))*cos(k*(a*(x/3-y/3)+b*(x%3-y%3)))/9;}}
 cd*f=malloc(nst*sizeof(cd)),*g=malloc(nst*sizeof(cd)),*h=malloc(nst*sizeof(cd));double nn=0;
 for(long r=0;r<nst;r++){double z[9];for(int i=0;i<9;i++)z[i]=dig(lab[r][0],lab[r][1],i)-C-nu[i]+sh/9;double e=0;for(int x=0;x<9;x++)for(int y=0;y<9;y++)e+=z[x]*S[x][y]*z[y];f[r]=exp(-e/2);nn+=creal(f[r])*creal(f[r]);}
 for(long r=0;r<nst;r++)f[r]/=sqrt(nn);
 double edge=0;for(long r=0;r<nst;r++){int d=dig(lab[r][0],lab[r][1],0);if(d==0||d==B-1)edge+=creal(f[r])*creal(f[r]);}
 printf("C=%d states %ld U/J=%g q=%.2f sin q=%.3f, weight of |n_1|=C %.1e\n",C,nst,U,q,sin(q),edge);
 double a1=0,a2=0;for(int b=0;b<18;b++){double s=sn(f,h,b);if(b%2)a2+=s/9;else a1+=s/9;}double a0=a1;printf(" t(JU)^.5=%5.1f  mean sin in direction 1 %+.4f, in direction 2 %+.4f\n",0.,a1,a2);
 double top=0;for(long r=0;r<nst;r++)if(dia[r]>top)top=dia[r];top+=18*J;double A=top/2*1.01,Bm=top/2,dt=T/sqrt(U*J)/ns;int nt=(int)(A*dt+20+8*cbrt(A*dt));cd*o=malloc(nst*sizeof(cd));
 for(int s=1;s<=ns;s++){ // Chebyshev series; g,h = two last polynomials, o = the sum
  for(long r=0;r<nst;r++)g[r]=f[r];H(g,h);for(long r=0;r<nst;r++){h[r]=(h[r]-Bm*g[r])/A;o[r]=jn(0,A*dt)*g[r]-2*I*jn(1,A*dt)*h[r];}
  cd ph=-I;for(int k=2;k<=nt;k++){ph*=-I;H(h,f);double w=jn(k,A*dt);for(long r=0;r<nst;r++){cd z=2*(f[r]-Bm*h[r])/A-g[r];g[r]=h[r];h[r]=z;o[r]+=2*ph*w*z;}}
  cd e=cexp(-I*Bm*dt);for(long r=0;r<nst;r++)f[r]=e*o[r];
  nn=0;for(long r=0;r<nst;r++)nn+=creal(f[r]*conj(f[r]));a1=a2=0;double lo=9,hi=-9;for(int b=0;b<18;b++){double x=sn(f,h,b);if(b%2)a2+=x/9;else{a1+=x/9;if(x<lo)lo=x;if(x>hi)hi=x;}}
  printf(" t(JU)^.5=%5.1f  mean sin in direction 1 %+.4f (bonds %+.4f to %+.4f), in direction 2 %+.4f; norm-1 %.0e\n",T*s/ns,a1,lo,hi,a2,nn-1);fflush(stdout);}
 int lose=c>6&&!strcmp(v[6],"lose"),ok=fabs(nn-1)<1e-9&&fabs(a2)<.01&&(lose?a1<.3*a0:a1>.9*a0);
 struct rusage u;getrusage(RUSAGE_SELF,&u);printf("%s: %s; peak memory %.0f MB, %ld s\n",lose?"control, must be lost":"kept",ok?"ALL OK":"FAIL",u.ru_maxrss/
#ifdef __APPLE__
 1e6
#else
 1e3
#endif
 ,(long)u.ru_utime.tv_sec);return !ok;}
