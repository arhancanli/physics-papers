/* Program 3 (floating point): the m = 2 mode of the cut-out Mestel disc by another method.
   Collocation in t = ln R; at each radius the disturbance of the distribution function is integrated over the velocities (u,w); f1 is the integral
   over the past orbit; the orbit is followed by a Taylor series in the time dtau = ds/rho; the infinite past is summed as a geometric series.
   No angle-action variables, no sum over epicyclic harmonics, no logarithmic spirals in the discretisation.
   usage: velocity OUT N q Delta tmin tmax Nu umax Nw wmax om_re om_im [om_re om_im ...]   (writes 1-M as raw complex doubles) */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
#include <string.h>
#include <sys/resource.h>
typedef double complex cd;
#define ORD 26
#define NG 14
static double lg_re(double x,double y){ /* Re log Gamma(x+iy), shift + Stirling */
  double s=0; cd z=x+I*y; while(creal(z)<14){ s-=log(cabs(z)); z+=1; }
  cd zi=1/z, z2=zi*zi; cd r=(z-.5)*clog(z)-z+.5*log(2*M_PI)+zi*(1./12-z2*(1./360-z2*(1./1260-z2*(1./1680-z2*(1./1188-z2*691./360360)))));
  return s+creal(r); }
static double Kg(double a){ return .5*exp(2*(lg_re(1.25,.5*a)-lg_re(1.75,.5*a))); }
static void gl(int n,double*x,double*w){ for(int i=0;i<n;i++){ double z=cos(M_PI*(i+.75)/(n+.5)),pp=0; for(int it=0;it<100;it++){ double p1=1,p2=0; for(int j=0;j<n;j++){ double p3=p2;p2=p1;p1=((2*j+1)*z*p2-j*p3)/(j+1);} pp=n*(z*p1-p2)/(z*z-1); double d=p1/pp; z-=d; if(fabs(d)<1e-16)break;} x[i]=-z; w[i]=2/((1-z*z)*pp*pp);} }
#define TH 1e-3
static double *Tab; static int nT;
static inline double Kt(double x){ x=fabs(x)/TH; int i=(int)x; if(i<2){ i=2; } double s=x-i; /* 6-point Lagrange on i-2..i+3 */
  const double*f=Tab+i; double a=s+2,b=s+1,c=s,d=s-1,e=s-2,g=s-3;
  return -b*c*d*e*g/120*f[-2]+a*c*d*e*g/24*f[-1]-a*b*d*e*g/12*f[0]+a*b*c*e*g/12*f[1]-a*b*c*d*g/24*f[2]+a*b*c*d*e/120*f[3]; }
int main(int argc,char**argv){
  const char*out=argv[1]; double Nc=atof(argv[2]),q=atof(argv[3]),g=q+1,D=atof(argv[4]),t0=atof(argv[5]),t1=atof(argv[6]); int Nu=atoi(argv[7]); double um=atof(argv[8]); int Nw=atoi(argv[9]); double wm=atof(argv[10]);
  int nom=(argc-11)/2; cd om[8]; for(int k=0;k<nom;k++) om[k]=atof(argv[11+2*k])+I*atof(argv[12+2*k]);
  int n=(int)floor((t1-t0)/D+.5)+1; double am=M_PI/D; double tmaxT=(t1-t0)+14; nT=(int)(tmaxT/TH)+8; Tab=malloc(nT*sizeof(double));
  { int na=3000; double*xa=malloc(na*8),*wa=malloc(na*8),*ka=malloc(na*8); gl(na,xa,wa); for(int i=0;i<na;i++){ double a=.5*am*(xa[i]+1); ka[i]=D*2*.5*am*wa[i]*Kg(a); xa[i]=a; }
    double*ck=malloc(na*8),*c1=malloc(na*8),*c0=malloc(na*8); for(int i=0;i<na;i++){ck[i]=2*cos(xa[i]*TH);c0[i]=1;c1[i]=cos(xa[i]*TH);}
    for(int j=0;j<nT;j++){ if(j%512==0) for(int i=0;i<na;i++){c0[i]=cos(xa[i]*TH*j);c1[i]=cos(xa[i]*TH*(j+1));} double s=0; for(int i=0;i<na;i++){ s+=ka[i]*c0[i]; double c2=ck[i]*c1[i]-c0[i]; c0[i]=c1[i]; c1[i]=c2; } Tab[j]=s; }
    free(xa);free(wa);free(ka);free(ck);free(c1);free(c0); }
  double xg[NG],wg[NG]; gl(NG,xg,wg); double*xw=malloc(Nw*8),*ww=malloc(Nw*8); gl(Nw,xw,ww);
  double*Rr=malloc(n*8); for(int i=0;i<n;i++) Rr[i]=exp(t0+D*i);
  cd*M=calloc((size_t)n*n*nom,sizeof(cd)); double norm=0,maxE=0; long totn=0; int MX=12000;
  double*yk=malloc(MX*8),*sk=malloc(MX*8),*thk=malloc(MX*8),*wk=malloc(MX*8); int nd=2*n-1; double*B=malloc((size_t)MX*nd*8); double*cr=malloc(MX*8),*ci=malloc(MX*8); double*rr=malloc(nd*8),*ri=malloc(nd*8);
  double hu=2*um/Nu; double*Pd=calloc(n,sizeof(double)); double loc=0; cd*diag=calloc(n,sizeof(cd));
  for(int iw=0;iw<Nw;iw++){ double w=.5*wm*(xw[iw]+1),Ww=.5*wm*ww[iw];
   for(int iu=0;iu<=Nu;iu++){ double u=-um+hu*iu; double wt=Ww*hu*pow(w,q)*exp(-.5*g*(u*u+w*w)); norm+=wt; if(wt<1e-15) { for(int i=0;i<n;i++){ double L=pow(Rr[i]*w,Nc); Pd[i]+=wt*L/(1+L);} continue; }
    for(int i=0;i<n;i++){ double L=pow(Rr[i]*w,Nc); Pd[i]+=wt*L/(1+L); }
    /* period in tau and sigma, theta: from the section y=ln w */
    double yc=log(w),U2=u*u+w*w-1-2*yc; if(U2<1e-14) U2=1e-14; 
    double T=0; int nk=0; double Sg=0,Th=0;
    for(int pass=0;pass<2;pass++){
      double y,p,s=0,th=0,tau=0; if(pass==0){ y=yc;p=sqrt(U2);} else { y=0;p=-u; }   /* pass 1: backward orbit = forward orbit from (-u,w) */
      int cross=0; double E0=p*p+2*y+w*w*exp(-2*y);
      for(int st=0;st<100000;st++){
        double Y[ORD+2],P[ORD+2],E2[ORD+2],Em[ORD+2],Ep[ORD+2],Tt[ORD+2],Ss[ORD+2]; Y[0]=y;P[0]=p;Tt[0]=th;Ss[0]=s; E2[0]=exp(-2*y);Em[0]=exp(-y);Ep[0]=exp(y);
        for(int k=0;k<=ORD;k++){ if(k){ double a=0,b=0,c=0; for(int j=1;j<=k;j++){ double v=j*Y[j]; a+=v*E2[k-j]; b+=v*Em[k-j]; c+=v*Ep[k-j]; } E2[k]=-2*a/k; Em[k]=-b/k; Ep[k]=c/k; }
          Y[k+1]=P[k]/(k+1); P[k+1]=(w*w*E2[k]-(k==0))/(k+1); Tt[k+1]=w*Em[k]/(k+1); Ss[k+1]=Ep[k]/(k+1); }
        double big=fmax(fmax(fabs(P[ORD]),fabs(P[ORD-1])),fmax(fabs(Tt[ORD]),fabs(Ss[ORD]))); double h=.3*pow(big+1e-300,-1./ORD); if(h>.6)h=.6;
        if(pass==1){ double pm=fabs(p)+.3; double fr=am*pm+2*w*Em[0]+fmin(30*Ep[0],60); if(h*fr>14) h=14/fr; if(tau+h>=T) h=T-tau; else if(tau+1.6*h>T) h=.5*(T-tau); }
        #define EV(A,x) ({ double r_=A[ORD+1]; for(int k_=ORD;k_>=0;k_--) r_=r_*(x)+A[k_]; r_; })
        if(pass==0){ double yn=EV(Y,h); int c=(cross==0)?(yn<yc&&st>0):(yn>yc); if(c){ double x=h*.5,lo=0,hi=h; double sg=cross==0?-1:1; for(int it=0;it<60;it++){ double f=EV(Y,x)-yc,fp=EV(P,x); if(sg*f>0)hi=x; else lo=x; double xn=x-f/fp; if(!(xn>lo&&xn<hi)) xn=.5*(lo+hi); if(fabs(xn-x)<1e-16){x=xn;break;} x=xn; }
              if(cross==1){ T=tau+x; Sg=EV(Ss,x); Th=EV(Tt,x); break; } cross=1; y=EV(Y,h);p=EV(P,h);th=EV(Tt,h);s=EV(Ss,h);tau+=h; if(y>yc) {fprintf(stderr,"cross\n");exit(1);} continue; }
          y=yn;p=EV(P,h);th=EV(Tt,h);s=EV(Ss,h);tau+=h; }
        else { for(int k=0;k<NG;k++){ double x=.5*h*(xg[k]+1); if(nk>=MX){fprintf(stderr,"MX\n");exit(1);} yk[nk]=EV(Y,x); sk[nk]=EV(Ss,x); thk[nk]=EV(Tt,x); wk[nk]=.5*h*wg[k]*exp(.5*yk[nk]); nk++; }
          double yn=EV(Y,h),pn=EV(P,h); th=EV(Tt,h); s=EV(Ss,h); y=yn;p=pn; tau+=h; double e=fabs(p*p+2*y+w*w*exp(-2*y)-E0); if(e>maxE)maxE=e; if(tau>=T-1e-14){ double cl=fabs(y)+fabs(p+u)+fabs(s-Sg)+fabs(th-Th); if(cl>maxE) maxE=cl; break; } }
      } }
    totn+=nk;
    /* P(t_i+y_k) = - sum_j S_j Kt(t_i-t_j+y_k) */
    for(int k=0;k<nk;k++) for(int d=0;d<nd;d++) B[(size_t)k*nd+d]=Kt((d-(n-1))*D+yk[k]);
    for(int o=0;o<nom;o++) for(int i=0;i<n;i++){ double R=Rr[i],L=pow(R*w,Nc),H=L/(1+L); if(wt*H<1e-17) continue; cd z=I*om[o]*R; cd geo=1/(1-cexp(-2*I*Th+z*Sg));
      cd pre=I*(-g*om[o]*R+(2*q+2*Nc/(1+L))/w)*geo*wt*H; int lo=(n-1)+i-(n-1), hi=lo+n; /* d = i-j+(n-1) */
      memset(rr,0,nd*8); memset(ri,0,nd*8);
      for(int k=0;k<nk;k++){ double ex=creal(z)*sk[k]; if(ex<-40) continue; double e=exp(ex)*wk[k],f=cimag(z)*sk[k]-2*thk[k]; double a=e*cos(f),b=e*sin(f); const double*bb=B+(size_t)k*nd; for(int d=lo;d<hi;d++){ rr[d]+=a*bb[d]; ri[d]+=b*bb[d]; } }
      cd*row=M+(size_t)o*n*n+(size_t)i*n; for(int j=0;j<n;j++){ int d=i-j+n-1; row[j]+=pre*(rr[d]+I*ri[d]); } }
  } }
  /* f0 normalisation: C*norm = 1/(2 pi), G=1 ; exact norm for the printout */
  double ex=sqrt(2*M_PI/g)*.5*pow(2/g,(q+1)/2)*tgamma((q+1)/2); double C=1/(2*M_PI*ex);
  FILE*fo=fopen(out,"wb"); double hd[4]={n,D,t0,nom}; fwrite(hd,8,4,fo); for(int o=0;o<nom;o++){ double r[2]={creal(om[o]),cimag(om[o])}; fwrite(r,8,2,fo);
    for(int i=0;i<n;i++){ cd*row=M+(size_t)o*n*n+(size_t)i*n; for(int j=0;j<n;j++){ cd v=C*(row[j]-g*Pd[i]*Kt((i-j)*D)); v=(i==j)+v; /* 1-M, P=-sum: M=-C(..) */ row[j]=v; } } fwrite(M+(size_t)o*n*n,sizeof(cd),(size_t)n*n,fo); }
  fclose(fo); struct rusage ru; getrusage(RUSAGE_SELF,&ru);
  printf("RESULT n=%d D=%g t=[%g,%g] Nu=%d um=%g Nw=%d wm=%g norm/exact-1=%.2e orbit closure/energy err %.1e nodes/orbit %.0f cpu %.0fs rss %.0fMB\n",n,D,t0,t1,Nu,um,Nw,wm,norm/ex-1,maxE,(double)totn/((Nu+1.)*Nw),ru.ru_utime.tv_sec+ru.ru_utime.tv_usec*1e-6,ru.ru_maxrss/1e6);
  return 0; }
