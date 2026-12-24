/* The certificate in double precision (Section 10 of the paper), written separately from the Python program; the formulas for the errors are the same.
   Cells in omega = 1-C and w: natural enclosures (positive and negative coefficients apart) and mean value forms, adaptive bisection.
   Every cell value is lowered by 1e-8. Integrals: sums over a torus with N = 320 points in each direction, with a bound for the aliasing.
   build: cc -O2 -ffp-contract=off -o cert_c cert_c.c -lm    usage: cert_c designs_ROW.txt [factor on lambda*sigma] [added to eta] */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#define MB 80
static const double PI=3.14159265358979323846,SL=1e-11;
static int nk,nb;static double ks[MB],kb[MB],tb[MB],al[MB],be[MB];
static double a,sl,n1,Df,K1,nstar,mumax;
static const double m0=.3,thc=.02,thz=.003,th4=.0005,tau=80.,ff=.2,st=.1,the=.1;static const int IM=69,rh=130;
static double e,eps,th,cs,kap,e1,vv,DD,lam,H0,E8b,errE,errGp,errz;
static double eta,L,a0max,zmax,eta2,cE,T6,P1,h1m,Hn,crude,g1c,g2c,sup4,eP;
static double momB[MB];static int ng;static double gk[400],gc[400],momG[400],nG;
static double fmx(double x,double y){return x>y?x:y;}static double fmn(double x,double y){return x<y?x:y;}
/* absolute kernel of (alpha+m0)^p (1-x)^p , x<=xm: sum, second and fourth moment */
static void ser(double p,int I,double*s,double*m2,double*m4){double A=a0max+m0,x=a0max/A,b=1,s0=1,u=0,v=0;for(int i=1;i<=I;i++){b*=(i-1-p)/i;double t=fabs(b)*pow(x,i);s0+=t;u+=t*i*(double)i;v+=t*pow(i,4);}*s=s0*pow(A,p);*m2=u/s0;*m4=v/s0;}
static double q4(double k,double t,double b2,double b4){ /* fourth moment of independent sum: walk k, exp(-t w), unit step, extra (b2,b4) */
  double A2=k/2,A4=k/2+(k>1?k*(k-1)*5/12:0),B2=6*t,B4=60*t*t+24*t;double s2=A2+B2,s4=A4+B4+6*A2*B2;s4+=1+6*s2;s2+=1;s4+=b4+6*s2*b2;return pow(s4,.25);}
static void setrow(void){th=PI/(2*a);vv=pow(Df/2,3);DD=Df+2+2*rh;double mp=2.1*a+2*n1+3;eps=sqrt(27*mp*mp*sl/(4*.05)/ff);e=sqrt(3.)*th/2*(1+1/a)+eps/2;kap=nstar/2*(1-nstar/2)*(1-1e-9);
  e1=1/K1+11/K1/K1+45/pow(K1,3)+th4+1e-5;cs=.5*PI*PI/Df/Df;errE=55/a+.5*eps*eps;errGp=.29*eps+th*th/4;errz=3*th*th;double y=.05,r=.5;lam=sqrt(sl*(1-y)*.449)/(y*r);H0=lam*.98*r*y;double nt=2.1*a+DD+2;E8b=27*pow(2*nt+1,3)/(4*a*a*a)*pow(DD,3)*1.03*K1*sl;}
static void setdes(void){eta2=1.10*eta;cE=fmx(eta-2./3+.014,0)/4*1.15;T6=fmn(1.32e4/L,1.2e5);P1=pow(m0,-.25);h1m=0;for(int i=0;i<nk;i++)h1m+=al[i];Hn=h1m*P1;
  double nq,b2,b4,nh,c2,c4,np,d2,d4;ser(.25,6000,&nq,&b2,&b4);ser(.5,6000,&nh,&c2,&c4);ser(-.25,IM,&np,&d2,&d4);nG=nh;
  double A=a0max+m0,x=a0max/A,b=1,t=0;for(int i=1;i<6000;i++){b*=(i-.75)/i;if(i>IM)t+=b*pow(x,i);}eP=fmx(t*pow(2.,.25),1e-9);
  double rH=sqrt(ks[nk-1]/2)+sqrt(d2);crude=4.5*cs*(rH+1)*(rH+1)*Hn;g1c=.5/sqrt(m0);g2c=2.25/m0;sup4=pow(2*a0max+m0,.25);double pD=PI/Df;
  for(int i=0;i<nb;i++){double r=q4(kb[i],tb[i],b2,b4);momB[i]=nq*((pow(pD*r,3)+.9*pow(pD,3)*r)/(3*PI)+pow(pD*r,4)/6);}
  ng=0;for(int i=0;i<nk;i++)for(int j=0;j<nk;j++){double k=ks[i]+ks[j];int f=-1;for(int l=0;l<ng;l++)if(gk[l]==k)f=l;if(f<0){f=ng++;gk[f]=k;gc[f]=0;}gc[f]+=al[i]*al[j];}
  for(int l=0;l<ng;l++){double r=q4(gk[l],0,c2,c4);momG[l]=nh*((pow(pD*r,3)+.9*pow(pD,3)*r)/(3*PI)+pow(pD*r,4)/6);}}
static double KJ;
/* lower bound of F - (D-hat)/Lambda on the cell om in [o1,o2], w in [w1,w2] */
static double low(double o1,double o2,double w1,double w2){
  double qa=1-o2/2,qb=1-o1/2,la=log(fmx(qa,1e-300)),lb=log(fmx(qb,1e-300)),iq=1/fmx(qb,1e-300),sw=sqrt(w2);double hl=0,hh=0;
  for(int i=0;i<nk;i++){hl+=al[i]*(ks[i]>0?exp(ks[i]*la):1);hh+=al[i]*(ks[i]>0?exp(ks[i]*lb):1);}
  double ell=acos(fmx(1-o1,-1)),Lq[3],Tl[3];static const double fr[3]={.15,.25,.4};
  for(int j=0;j<3;j++){double kp=fr[j]*ell;Lq[j]=log(1-(1-cos(ell-kp))/6);Tl[j]=(kp*Df>20*PI)?fmn(1.,3*(10.1/pow(Df*kp,3)+57/pow(Df,3))):1.;}
  double Bl=0,Bh=0,dq=0,dw=0,dQ=0,dqL=0,dwL=0,qqL=0,qqH=0,qwL=0,qwH=0,wwL=0,wwH=0,R=0;
  for(int i=0;i<nb;i++){double k=kb[i],t=tb[i],b=be[i];double gl=(k>0?exp(k*la):1)*exp(-t*w2),gh=(k>0?exp(k*lb):1)*exp(-t*w1);double A=b>0?b*gl:b*gh,Z=b>0?b*gh:b*gl;Bl+=A;Bh+=Z;
    /* derivatives of q^k e^{-tw}: k q^{k-1}, -t ; enclosures by the same splitting, 1/q <= iq, 1/q >= iq (cells are narrow, factor corrected below) */
    dqL+=A*k;dQ+=Z*k;dwL+=A*t;dw+=Z*t;qqL+=A*k*(k-1);qqH+=Z*k*(k-1);qwL+=A*k*t;qwH+=Z*k*t;wwL+=A*t*t;wwH+=Z*t*t;
    double lt=k*k*w2/36*iq*iq+k*t*w2*2/3*iq+4*t*t*w2+k*.5*iq+6*t,gr=k*iq/6+2*t,nr=1e9;for(int j=0;j<3;j++)nr=fmn(nr,(k>0?exp(k*Lq[j]):1)+Tl[j]);
    double dir=sup4*(nr+gh)+cs*sup4*3*gh*(lt+2*gr*sw*g1c+g2c+1+2*gr*sw);R+=fabs(b)*fmn(momB[i],dir);}
  double rr=qb/fmx(qa,1e-300);rr=fmn(rr,1.2);
  double B=fmx(fabs(Bl),fabs(Bh)),Bq=fmx(fabs(dqL),fabs(dQ))*iq*rr,Bw=fmx(fabs(dwL),fabs(dw)),Bqq=fmx(fabs(qqL),fabs(qqH))*iq*iq*rr*rr,Bqw=fmx(fabs(qwL),fabs(qwH))*iq*rr,Bww=fmx(fabs(wwL),fabs(wwH));
  double gB=Bq*sw/6+2*Bw*sw,lB=Bqq*w2/36+2*Bqw*w2/3+4*Bww*w2+.5*Bq+6*Bw,gP=gB+B*g1c,lP=lB+2*gB*g1c+B*g2c;
  double hp=hh*P1,z=zmax;
  double ea=2*hh*cs*(w2*lP+w2*B+2*sw*gP)+2*hp*sqrt(3*w2)*R+z*hp*crude,eb=(e1*z+thz)*hh*hh*P1*P1*w2+z*hp*crude+3*(1+1/thz)*e*e*hp*Hn;
  double G=hh*hh,Gq=0,Gqq=0,RG=0,j1=1/sqrt(m0),j2=4/m0,s2=sqrt(2*a0max+m0);
  for(int l=0;l<ng;l++){double k=gk[l],q=(k>0?exp(k*lb):1),c=gc[l]*q;Gq+=c*k*iq;Gqq+=c*k*(k-1)*iq*iq;double nr=1e9;for(int j=0;j<3;j++)nr=fmn(nr,(k>0?exp(k*Lq[j]):1)+Tl[j]);RG+=gc[l]*fmn(momG[l],s2*(nr+q)+cs*s2*3*q*(k*k*w2/36*iq*iq+k*.5*iq+2*k*iq/6*sw*(j1+1)+j2+1.5));}
  double dG=Gq*sw/6,lG=Gqq*w2/36+.5*Gq,ec=(1+thc)*.25*hh*hh*(cs*(w2*(lG+2*dG*j1+G*j2)+2*sw*(dG+G*j1)+1.5*G)+4.5*RG*P1*P1),ed=.375*(1+1/thc)*36*e*e*hp*hp*Hn*Hn;
  double K=1.0001*(2*hh*(sw*(B+cs*(lP+B))+2*cs*gP)+4*hp*R+z*hp*hp*sw+z*hp*crude),ef=K*K/(2*T6);if(K>KJ)KJ=K;
  /* main part f0 = 2 h w B - (1+thc)/4 h^4 w - (eta-om-eta2 q^{2n1}-cE E e^{-tau w})/L : value at the centre minus an enclosure of the gradient times the half widths */
  double om=(o1+o2)/2,wm=(w1+w2)/2,lm=log(fmx(1-om/2,1e-300)),hc=0,Bc=0,hd=0,pc=exp(2*n1*lm),ph=exp(2*n1*lb),pl=exp(2*n1*la);
  for(int i=0;i<nk;i++){hc+=al[i]*(ks[i]>0?exp(ks[i]*lm):1);hd+=al[i]*ks[i]*(ks[i]>0?exp(ks[i]*lb):0);}hd*=iq*rr;
  for(int i=0;i<nb;i++)Bc+=be[i]*exp(kb[i]*lm-tb[i]*wm);
  double f0=2*hc*wm*Bc-(1+thc)*.25*pow(hc,4)*wm-(eta-om-eta2*pc-cE*6*om*exp(-tau*wm))/L;
  /* d/dq (dq = -d om/2): 2w(h'B+hB') - (1+thc) h^3 h' w - (2 - eta2 2n1 q^{2n1-1} + 12 cE e^{-tau w})/L */
  double hdl=0;for(int i=0;i<nk;i++)hdl+=al[i]*ks[i]*(ks[i]>0?exp(ks[i]*la):0);
  double iv[2]={1,rr},bq1=1e99,bq2=-1e99,x;for(int i=0;i<2;i++){x=dqL*iq*iv[i];bq1=fmn(bq1,x);bq2=fmx(bq2,x);x=dQ*iq*iv[i];bq1=fmn(bq1,x);bq2=fmx(bq2,x);}
  double hB1=Bl>=0?hdl*iq*Bl:hd*Bl,hB2=Bh>=0?hd*Bh:hdl*iq*Bh,bB1=bq1>=0?hl*bq1:hh*bq1,bB2=bq2>=0?hh*bq2:hl*bq2;
  double A1=hB1+bB1,A2=hB2+bB2,g1=2*(A1>=0?w1*A1:w2*A1)-(1+thc)*pow(hh,3)*hd*w2-(2+12*cE*exp(-tau*w1))/L+eta2*2*n1*pl*iq/L,g2=2*(A2>=0?w2*A2:w1*A2)-(1+thc)*pow(hl,3)*hdl*iq*w1-(2+12*cE*exp(-tau*w2))/L+eta2*2*n1*ph*iq*rr/L;
  /* d/dw: 2h(B+wB_w) - (1+thc)/4 h^4 - cE E tau e^{-tau w}/L , B_w = -(dwL..dw) */
  double wb1=dw>=0?-w2*dw:-w1*dw,wb2=dwL>=0?-w1*dwL:-w2*dwL,V1=Bl+wb1,V2=Bh+wb2;
  double k1=2*(V1>=0?hl*V1:hh*V1)-(1+thc)*.25*pow(hh,4)-cE*6*o2*tau*exp(-tau*w1)/L,k2=2*(V2>=0?hh*V2:hl*V2)-(1+thc)*.25*pow(hl,4)-cE*6*o1*tau*exp(-tau*w2)/L;
  double cen=f0-fmx(fabs(g1),fabs(g2))*(o2-o1)/4-fmx(fabs(k1),fabs(k2))*(w2-w1)/2-2*hh*w2*B*eP;
  double D=eta-o1-eta2*pl-cE*6*o1*exp(-tau*w2);
  double nat=(Bl>=0?2*hl*w1*Bl*(1-eP):2*hh*w2*Bl*(1+eP))-(1+thc)*.25*pow(hh,4)*w2-D/L;
  return fmx(cen,nat)-ea-eb-ec-ed-ef-SL*1e3;}
static double wmin(double o){double S=3*(1-o);if(S>=1)return 1-(S-2)*(S-2);if(S>=-1)return 1-S*S;return 1-(S+2)*(S+2);}
static double wmax(double o){return 3*o*(2-o);}
static double ixm=0,alm=0,rmax=0;static long cnt;static double worst;static int bad;
static void rec(double o1,double o2,double w1,double w2,int dep){
  if(bad)return;double lo=fmn(wmin(o1),wmin(o2)),hi=(o1<=1&&o2>=1)?3:fmx(wmax(o1),wmax(o2));if((o1<2./3&&o2>2./3)||(o1<4./3&&o2>4./3))lo=0;if(w1>hi||w2<lo)return;
  cnt++;double v=low(o1,o2,fmx(w1,0),w2);if(v>0){if(v<worst)worst=v;return;}
  if(dep>46||cnt>40000000){bad=1;worst=v;fprintf(stderr,"stuck at omega %.9g..%.9g w %.9g..%.9g value %.4g\n",o1,o2,w1,w2,v);return;}
  double ro=(o2-o1)/(o1+3e-5),rw=(w2-w1)/(w1+.003);
  if(ro*7>rw){double m=o1<1e-7?(o2>4e-7?sqrt((o1+1e-7)*(o2+1e-7))-1e-7:(o1+o2)/2):sqrt(o1*o2);if(m<=o1||m>=o2)m=(o1+o2)/2;rec(o1,m,w1,w2,dep+1);rec(m,o2,w1,w2,dep+1);}
  else{double m=sqrt((w1+.003)*(w2+.003))-.003;rec(o1,o2,w1,m,dep+1);rec(o1,o2,m,w2,dep+1);}}
int main(int ac,char**av){
  FILE*f=fopen(av[1],"r");double mlo,mhi,dm;int nt;if(!f)return 2;
  if(fscanf(f,"%lf %lf %lf %lf %lf %lf %lf %lf %lf %lf",&a,&sl,&n1,&Df,&K1,&nstar,&mumax,&mlo,&mhi,&dm)!=10)return 2;if(ac>2)sl*=atof(av[2]);double shift=ac>3?atof(av[3]):0;setrow();
  double tr[64][3];if(fscanf(f,"%d",&nt)!=1)return 2;for(int i=0;i<nt;i++)if(fscanf(f,"%lf %lf %lf",tr[i],tr[i]+1,tr[i]+2)!=3)return 2;
  if(fscanf(f,"%d",&nk)!=1)return 2;for(int i=0;i<nk;i++)if(fscanf(f,"%lf",ks+i)!=1)return 2;if(fscanf(f,"%d",&nb)!=1)return 2;for(int i=0;i<nb;i++)if(fscanf(f,"%lf %lf",kb+i,tb+i)!=2)return 2;
  int nd,fails=0,tot=0;double ws=9,wd=9,wo=9;if(fscanf(f,"%d",&nd)!=1)return 2;long allc=0;
  for(int d=0;d<nd;d++){int nc;if(fscanf(f,"%lf %lf %lf %lf %d",&eta,&L,&a0max,&zmax,&nc)!=5)return 2;for(int i=0;i<nk;i++)if(fscanf(f,"%lf",al+i)!=1)return 2;for(int i=0;i<nb;i++)if(fscanf(f,"%lf",be+i)!=1)return 2;
    eta+=shift;setdes();KJ=0;cnt=0;worst=9;bad=0;
    double o=0;while(o<2&&!bad){double o2=fmn(2,o<1e-6?1e-6:o*1.05);double hi=(o<=1&&o2>=1)?3:fmx(wmax(o),wmax(o2)),lo=fmn(wmin(o),wmin(o2));if((o<2./3&&o2>2./3)||(o<4./3&&o2>4./3)||o==0)lo=0;rec(o,o2,lo,hi,0);o=o2;}
    allc+=cnt;if(bad)fails++;wd=fmn(wd,worst);
    double(*R)[4]=malloc(nc*32);double*S=calloc(nc*8,8);double*A0=malloc(nc*8),*Z0=malloc(nc*8),*mm=malloc(nc*8);int*br=malloc(nc*4),*ti=malloc(nc*4);
    for(int i=0;i<nc;i++){if(fscanf(f,"%lf %lf %lf %lf",R[i],R[i]+1,R[i]+2,R[i]+3)!=4)return 2;double mc=(R[i][0]+R[i][1])/2,rc=(R[i][2]+R[i][3])/2,bs=-9;for(int j=0;j<nt;j++)if(tr[j][1]+mc*tr[j][2]>bs+1e-12){bs=tr[j][1]+mc*tr[j][2];ti[i]=j;}
      double G=(tr[ti[i]][1]+mc*tr[ti[i]][2]-mc*rc-errE)/6;br[i]=(1-4*rc>=4*G-4./3)?0:1;Z0[i]=br[i]?4*G-4./3:1-4*rc;A0[i]=12*G-mc*(1-2*rc)+m0;mm[i]=9;}
    double Is=0,Jh0=0,Jp=0,Ja=0,Jh=0,JC=0,J4=0,Jn=0;const int N=320;static double cc[200],ss[200],mu1[200];for(int i=0;i<=N/2;i++){double p=2*PI*i/N;cc[i]=cos(p);ss[i]=sin(p)*sin(p);mu1[i]=((i==0||2*i==N)?1.:2.)/N;}
    for(int i=0;i<=N/2;i++)for(int j=0;j<=i;j++)for(int k=0;k<=j;k++){double W=mu1[i]*mu1[j]*mu1[k]*(i==j&&j==k?1:(i==j||j==k?3:6)),C=(cc[i]+cc[j]+cc[k])/3,w=ss[i]+ss[j]+ss[k],lq=log(fmx((1+C)/2,1e-300)),h=0,B=0;
      for(int l=0;l<nk;l++)h+=al[l]*(ks[l]>0?exp(ks[l]*lq):1);for(int l=0;l<nb;l++)B+=be[l]*exp(kb[l]*lq-tb[l]*w);
      Jp+=W*w*B*h;Ja+=W*w*fabs(B)*h;Jh+=W*w*h*h;JC+=W*w*h*h*C;J4+=W*w*h*h*h*h;Jn+=W*h*h*h*h;Jh0+=W*h*h;{double q=fmx((1+C)/2,1e-300),g1=0,g2=0,j1=1/sqrt(m0),j2=4/m0,G=h*h;for(int l=0;l<ng;l++)if(gk[l]>0){double t=gc[l]*gk[l]*exp((gk[l]-1)*lq);g1+=t;if(gk[l]>1)g2+=t*(gk[l]-1)/q;}double dg=g1*(1+w)/12,lg=g2*w/36+g1/2;Is+=W*G*(w*(lg+2*dg*j1+G*j2)+(1+w)*(dg+G*j1)+1.5*G);}double x=W*w*B*B;
      for(int c=0;c<nc;c++){double M=A0[c]-6*Z0[c]*C,s=sqrt(M);if(M<mm[c])mm[c]=M;S[8*c]+=x*s;S[8*c+1]+=x/s;S[8*c+2]+=x*C/s;}}
    double r1=0;for(int i=0;i<20000;i++){double p=PI*(i+.5)/20000;r1+=exp(-tau*sin(p)*sin(p))/20000;}double R0=pow(r1,3)*1.001,al_=1; /* al_: bound of |grid mean - integral| for w B^2 (M+m0)^{1/2}, by the exponential moments of the walk kernels */
    for(double t=.04;t<.22;t+=.01){double y=a0max/(a0max+m0)*(2+cosh(t))/3;if(y>=1)break;double v=0;for(int l=0;l<nb;l++)v+=fabs(be[l])*exp(kb[l]*log(1+(cosh(t)-1)/6)+tb[l]*sinh(t)*sinh(t)-t*N/2);v=v*v*6*3*pow(cosh(t),2)*sqrt(2*(a0max+m0))*2/sqrt(1-y);al_=fmn(al_,v);}al_+=1e-7;if(al_>alm)alm=al_;
    double mg=0;for(int l=0;l<ng;l++)mg+=gc[l]*momG[l];double Ix=(1+thc)*.25*(cs*Is*1.001+4.5*P1*P1*Jh0*1.001*mg)+1e-6;if(Ix>ixm)ixm=Ix;
    double M2=2*a0max+m0,z2=zmax*zmax,sE=(1/sqrt(m0)-1/sqrt(M2))/(M2-m0),RX=cE>0?1.03*.5*sqrt(6*a0max/kap)*R0+3.5*e+1e-5:0;
    double C4=1.5*(1+1/thz)*(1+e*e)*2*e*e*Hn*Hn,C5=.375*(1+1/thc)*(36*e*e*zmax*(Jn*1.001+al_)/m0+4*e*e*pow(h1m,4)*(1+1.8*PI/Df/sqrt(m0))+144*pow(e*Hn,4)),C6=(T6+KJ/2)*2*e*e,C7=288*pow(Hn,6)/(K1*K1*vv*th4)+613*pow(Hn,6)*pow(DD+2,3)/(K1*vv*vv)+4/sqrt(K1*Hn*Hn*vv)+1e-6;
    double noise=.5*sqrt((12+mumax)/(kap*(1-st)))*3/(2*PI*PI*n1)*1.02,ec=.5*pow(th*sqrt(1.5*n1)+eps*sqrt(n1/6),2),need=((noise+1e-6)/(1-ff)+ec/the)/(1-the)+1e-4;rmax=fmx(rmax,L/eta2*3*E8b*Hn*Hn/(1-ff)/(1-the));
    for(int c=0;c<nc;c++){double J0=S[8*c]+al_,J1=S[8*c+1]+al_/sqrt(m0),J2=S[8*c+2],mi=9;
      double sG=1-.75*L-6*L*J1/(1-e1)+(br[c]?12*L*J2/(1-e1)-3*L*z2*sE*(Jh+al_)/(1-e1):0),sZ=-3*J2+1.5*z2*sE*JC;
      for(int p=0;p<4;p++){double m=R[c][p&1],r=R[c][2+(p>>1)],z=1-2*r,G=(tr[ti[c]][1]+m*tr[ti[c]][2]-m*r-errE)/6,a0=12*G-m*z+3*th*th,ze=(br[c]?4*G-4./3:1-4*r)-errz;
        double I1=.5*(J0+(a0+m0)*J1-6*ze*J2),Ei=(((M2-m0-a0)*(Jh+al_)+6*ze*JC)/sqrt(m0)+(a0*(Jh+al_)-6*ze*JC)/sqrt(M2))/(M2-m0);
        double X=.75*G+(I1-z*(Jp-al_)+z*eP*(Ja*1.001+al_)+z2/4*Ei)/(1-e1)+(1+thc)*z*(J4+al_)/4+zmax*Ix+C4+C5+C6+C7;mi=fmn(mi,(eta*r-r+G-errGp-L*X-cE*RX)/eta2);}
      tot++;wo=fmn(wo,mi);ws=fmn(ws,mi-need);if(!(mi>need&&sG>0&&sZ<0&&mm[c]>.02))fails++;}
    free(R);free(S);free(A0);free(Z0);free(mm);free(br);free(ti);}
  ws-=rmax;if(!(ws>0))fails++;
  printf("%s designs %d rectangles %d cells %ld min domination %.5f min order %.5f min surplus %.5f aliasing %.2g smoothing const %.2g fails %d\nRESULT %s H0 = %.5g\n",strrchr(av[1],'/')?strrchr(av[1],'/')+1:av[1],nd,tot,allc,wd,wo,ws,alm,ixm,fails,fails?"REFUSED":"PASS",H0);return 0;}
