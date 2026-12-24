/* The certificate in interval arithmetic (Section 10 of the paper): domination, integrals and margins at the corners of all rectangles.
   Written separately from the other two programs, from an own derivation of the error terms.
   INTERVAL arithmetic: every operation is rounded outwards by a factor 1 -+ 4.5e-16, exp and log of libm by 1e-15 (assumption: libm is right to 4 ulp).
   Sums over the torus grid: plain sums plus the a-priori bound (number of terms)*2^-53*sum|terms|.  usage: cert_interval designs_ROW.txt first last [factor on lambda*sigma] [added to eta]
   build: cc -O2 -ffp-contract=off -o cert_interval cert_interval.c -lm */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
typedef struct{double l,h;}I;
static inline double U(double x){return x+fabs(x)*4.5e-16+1e-290;}static inline double D(double x){return x-fabs(x)*4.5e-16-1e-290;}
static inline I pt(double x){I r={x,x};return r;}static inline I mk(double l,double h){I r={l,h};return r;}
static inline I add(I a,I b){return mk(D(a.l+b.l),U(a.h+b.h));}static inline I sub(I a,I b){return mk(D(a.l-b.h),U(a.h-b.l));}
static inline I mul(I a,I b){double p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h,m=fmin(fmin(p,q),fmin(r,s)),M=fmax(fmax(p,q),fmax(r,s));return mk(D(m),U(M));}
static inline I sc(double c,I a){return mul(pt(c),a);}static inline double ab(I a){return fmax(fabs(a.l),fabs(a.h));}
static inline I ex(I x){double a=exp(x.l),b=exp(x.h);return mk(a-a*1e-15,b+b*1e-15+1e-290);}
static inline I ln(I x){double a=x.l>0?log(x.l):-1e4,b=x.h>0?log(x.h):-1e4;return mk(a-fabs(a)*1e-15-1e-290,b+fabs(b)*1e-15+1e-290);}
#define G1 (1+1e-12)   /* outward factor for constants computed once in plain double */
static const double PI=3.14159265358979323846,m0=.3,thc=.02,thz=.003,th4=.0005,tau=80,ff=.2,s_=.1;enum{RH=130,PO=69};
static int nk,nb,ng;static double ks[99],kb[99],tb[99],al[99],be[99],gk[999],gg[999],mB[99],mG[999];
static double a,sl,n1,Df,K1,nst,mumax,eps,e,kap,e1,cs,errG,errGp,errz,v,Dr,lam,E8,eta,La,amax,zmax,eta2,cE,T6,P1,H,h1s,eP,cr2,s14,s12,KJ;
static double fourth(double k,double t,double b2,double b4){double w2=k/2,w4=k/2+k*(k-1)*5/12,s2=6*t,s4=24*t+60*t*t;if(k<1)w2=w4=0;
  double x2=w2+s2,x4=w4+s4+6*w2*s2;x4=x4+1+6*x2;x2+=1;x4=x4+b4+6*x2*b2;return pow(x4,.25)*G1;}
static void ser(double p,int n,double*nm,double*b2,double*b4,double*tail){double A=amax+m0,x=amax/A,c=1,s=1,u=0,w=0,tl=0;for(int i=1;i<=8000;i++){c*=(i-1-p)/i;double t=fabs(c)*pow(x,i);if(i<=n){s+=t;u+=t*i*(double)i;w+=t*pow(i,4);}else tl+=t;}*nm=s*pow(A,p)*G1;*b2=u/s*G1;*b4=w/s*G1;*tail=tl;}
static double rem(double nm,double r){double x=PI/Df*r,y=PI/Df;return nm*((x*x*x+.9*y*y*x)/(3*PI)+x*x*x*x/6)*G1;}
static void row(void){double th=PI/(2*a),mp=2.1*a+2*n1+3;eps=sqrt(27*mp*mp/4*sl/.05/ff)*G1;e=(sqrt(3.)*th/2*(1+1/a)+eps/2)*G1;kap=nst/2*(1-nst/2)*(1-1e-9);v=pow(Df/2,3);Dr=Df+2+2*RH;
  e1=(1/K1+11/K1/K1+45/K1/K1/K1+th4+1e-5)*G1;cs=PI*PI/(2*Df*Df)*G1;errG=(55/a+eps*eps/2)*G1;errGp=(.29*eps+th*th/4)*G1;errz=3*th*th*G1;
  lam=sqrt(sl*.95*.449)/(.05*.5);double nt=2.1*a+Dr+2;E8=27*pow(2*nt+1,3)*1.03*Dr*Dr*Dr*K1*sl/(4*a*a*a)*G1;}
static void des(void){eta2=1.1*eta;cE=fmax(eta-2./3+.014,0)/4*1.15;T6=fmin(1.32e4/La,1.2e5);P1=pow(m0,-.25)*G1;h1s=0;for(int i=0;i<nk;i++)h1s+=al[i];H=h1s*P1*G1;
  double nq,b2,b4,nh,c2,c4,np,d2,d4,t;ser(.25,8000,&nq,&b2,&b4,&t);ser(.5,8000,&nh,&c2,&c4,&t);ser(-.25,PO,&np,&d2,&d4,&t);eP=fmax(t*pow(2,.25)*1.0001,1e-9);
  double r=sqrt(ks[nk-1]/2)+sqrt(d2)+1;cr2=cs*r*r*H*G1;s14=pow(2*amax+m0,.25)*G1;s12=s14*s14*G1;
  for(int i=0;i<nb;i++)mB[i]=rem(nq,fourth(kb[i],tb[i],b2,b4));ng=0;
  for(int i=0;i<nk;i++)for(int j=0;j<nk;j++){double k=ks[i]+ks[j];int f=-1;for(int l=0;l<ng;l++)if(gk[l]==k)f=l;if(f<0){f=ng++;gk[f]=k;gg[f]=0;}gg[f]+=al[i]*al[j]*G1;}
  for(int l=0;l<ng;l++)mG[l]=rem(nh,fourth(gk[l],0,c2,c4));}
/* lower bound of F-(D-eta2 c^2-cE E r)/Lambda on om=1-C in [o1,o2], w in [w1,w2]; *dq,*dw: contributions of the two half widths */
static double low(double o1,double o2,double w1,double w2,double*cq,double*cw){
  I q=mk(D(1-o2/2),U(1-o1/2)),w=mk(w1,w2),lq=ln(q),h=pt(0),hd=pt(0),B=pt(0),Bq=pt(0),Bw=pt(0);if(q.l<0)q.l=0;double qi=U(1/q.h),R=0,qq=0,qw=0,ww=0,sw=U(sqrt(w2));
  double ell=acos(fmax(1-o1,-1))*(1-1e-14),L3[3],T3[3];static const double fr[3]={.1,.2,.35};
  for(int j=0;j<3;j++){double kp=fr[j]*ell;L3[j]=log(1-(1-cos(ell-kp))/6)+1e-14;T3[j]=kp*Df>20*PI?fmin(1,3*(10.1/pow(Df*kp,3)+57/pow(Df,3))*G1):1;}
  #define QK(k) ((k)>0?ex(sc(k,lq)):pt(1))
  for(int i=0;i<nk;i++){h=add(h,sc(al[i],QK(ks[i])));if(ks[i]>0)hd=add(hd,sc(al[i]*ks[i],QK(ks[i]-1)));}
  for(int i=0;i<nb;i++){double k=kb[i],t=tb[i];I E=t>0?ex(sc(-t,w)):pt(1),g=mul(QK(k),E),g1=k>0?sc(k,mul(QK(k-1),E)):pt(0);double b=be[i],c=fabs(b);
    B=add(B,sc(b,g));Bq=add(Bq,sc(b,g1));Bw=sub(Bw,sc(b*t,g));
    double g2=k>1?k*(k-1)*QK(k-2).h*E.h:0;qq+=b*0+c*0;(void)g2;
    double nr=2;for(int j=0;j<3;j++)nr=fmin(nr,(k>0?exp(k*L3[j])*(1+1e-14):1)+T3[j]);
    double gr=g1.h*sw/6+2*t*g.h*sw,lp=g2*w2/36+2*t*g1.h*w2/3+4*t*t*g.h*w2+.5*g1.h+6*t*g.h;  /* |grad|, |Laplace| of q^k e^{-tw} */
    double dir=s14*(nr+g.h)+cs*s14*(lp+gr/sqrt(m0)+2.25/m0*g.h+2*(gr+.5/sqrt(m0)*g.h)+g.h);R+=c*fmin(mB[i],dir)*G1;}
  /* second derivatives of B with signs, natural enclosures */
  I Sq=pt(0),Sm=pt(0),Sw=pt(0);for(int i=0;i<nb;i++){double k=kb[i],t=tb[i],b=be[i];I E=t>0?ex(sc(-t,w)):pt(1);if(k>1)Sq=add(Sq,sc(b*k*(k-1),mul(QK(k-2),E)));if(k>0&&t>0)Sm=sub(Sm,sc(b*k*t,mul(QK(k-1),E)));if(t>0)Sw=add(Sw,sc(b*t*t,mul(QK(k),E)));}
  qq=ab(Sq);qw=ab(Sm);ww=ab(Sw);
  double Ba=ab(B),gB=ab(Bq)*sw/6+2*ab(Bw)*sw,lB=qq*w2/36+2*qw*w2/3+4*ww*w2+.5*ab(Bq)+6*ab(Bw),gP=gB+Ba*.5/sqrt(m0),lP=lB+gB/sqrt(m0)+Ba*2.25/m0,z=zmax,hh=h.h,hp=hh*P1;
  double ea=2*hh*cs*(w2*lP+w2*Ba+2*sw*gP)+2*hp*sqrt(3*w2)*R+z*hp*sqrt(3*w2)*cr2;
  double eb=(e1*z+thz)*hp*hp*w2+3*z*hp*cr2+3*(1+1/thz)*e*e*hp*H;
  double G=hh*hh,Gq=0,Gqq=0,RG=0;for(int l=0;l<ng;l++)if(1){double k=gk[l];double p=QK(k).h,p1=k>0?k*QK(k-1).h:0,p2=k>1?k*(k-1)*QK(k-2).h:0;Gq+=gg[l]*p1;Gqq+=gg[l]*p2;
    double nr=2;for(int j=0;j<3;j++)nr=fmin(nr,(k>0?exp(k*L3[j])*(1+1e-14):1)+T3[j]);RG+=gg[l]*fmin(mG[l],s12*(nr+p)+cs*s12*(p2*w2/36+.5*p1+2*p1*sw/6/sqrt(m0)+4/m0*p+2*(p1*sw/6+p/sqrt(m0))+p));}
  double dG=Gq*sw/6,lG=Gqq*w2/36+.5*Gq,c3=(1+thc)/4,ec=c3*hh*hh*(cs*(w2*(lG+2*dG/sqrt(m0)+G*4/m0)+2*sw*(dG+G/sqrt(m0))+1.5*G)+3*RG*P1*P1);
  double ed=.375*(1+1/thc)*36*e*e*hp*hp*H*H,K=2*hh*(sw*Ba+cs*(sw*(lP+Ba)+2*gP))+2*sqrt(3.)*hp*R+z*hp*hp*sw+sqrt(3.)*z*hp*cr2;K*=1+1e-10;if(K>KJ)KJ=K;
  double err=(ea+eb+ec+ed+K*K/(2*T6)+2*hh*w2*Ba*eP)*(1+1e-10);
  /* main part, mean value form with interval gradient */
  I h3=mul(h,mul(h,h)),r=ex(sc(-tau,w)),pn=ex(sc(2*n1-1,lq)),om=mk(o1,o2);
  I fq=sub(sc(2,mul(w,add(mul(hd,B),mul(h,Bq)))),sc(4*c3,mul(w,mul(h3,hd))));fq=add(fq,sc(1/La,sub(sc(eta2*2*n1,pn),add(pt(2),sc(12*cE,r)))));
  I fw=sub(sc(2,mul(h,add(B,mul(w,Bw)))),sc(c3,mul(h,h3)));fw=sub(fw,sc(6*cE*tau/La,mul(om,r)));
  double oc=(o1+o2)/2,wc=(w1+w2)/2;I qc=mk(D(1-oc/2),U(1-oc/2)),lc=ln(qc),wi=pt(wc),hc=pt(0),Bc=pt(0);
  for(int i=0;i<nk;i++)hc=add(hc,sc(al[i],ks[i]>0?ex(sc(ks[i],lc)):pt(1)));for(int i=0;i<nb;i++)Bc=add(Bc,sc(be[i],ex(add(sc(kb[i],lc),sc(-tb[i],wi)))));
  I hc2=mul(hc,hc),f0=sub(sc(2*wc,mul(hc,Bc)),sc(c3*wc,mul(hc2,hc2)));I dd=sub(sub(pt(eta),pt(oc)),add(sc(eta2,ex(sc(2*n1,lc))),sc(6*cE*oc,ex(sc(-tau,wi)))));f0=sub(f0,sc(1/La,dd));
  *cq=ab(fq)*(o2-o1)/4*G1;*cw=ab(fw)*(w2-w1)/2*G1;
  double A=f0.l-*cq-*cw,Dh=U(eta-o1-eta2*ex(sc(2*n1,lq)).l-6*cE*o1*r.l);
  I nat=sub(sc(2,mul(mul(h,w),B)),sc(c3,mul(w,mul(h,h3))));double N=nat.l-(Dh>0?Dh/La*G1:Dh/La*(1-1e-12));
  return fmax(A,N)-err-1e-13;}
static double wmn(double o){double S=3*(1-o);return S>=1?1-(S-2)*(S-2):S>=-1?1-S*S:1-(S+2)*(S+2);}static double wmx(double o){return 3*o*(2-o);}
static long cnt;static int bad;static double worst;
static void rec(double o1,double o2,double w1,double w2,int dep){if(bad)return;double lo=fmin(wmn(o1),wmn(o2)),hi=(o1<=1&&o2>=1)?3:fmax(wmx(o1),wmx(o2));if((o1<2./3&&o2>2./3)||(o1<4./3&&o2>4./3))lo=0;if(w1>hi+1e-13||w2<lo-1e-13)return;
  double cq,cw;cnt++;double x=low(o1,o2,w1<0?0:w1,w2,&cq,&cw);if(x>0){if(x<worst)worst=x;return;}if(dep>60||cnt>6000000){bad=1;worst=x;fprintf(stderr,"stuck om %.6g %.6g w %.6g %.6g value %.3g\n",o1,o2,w1,w2,x);return;}
  if(o1==0&&o2>1e-8&&dep<30){double m=o2/8;rec(0,m,w1,w2,dep+1);rec(m,o2,w1,w2,dep+1);}
  else if(cq>=cw){double m=(o1+o2)/2;rec(o1,m,w1,w2,dep+1);rec(m,o2,w1,w2,dep+1);}else{double m=(w1+w2)/2;rec(o1,o2,w1,m,dep+1);rec(o1,o2,m,w2,dep+1);}}
int main(int ac,char**av){FILE*f=fopen(av[1],"r");const char*nm=strrchr(av[1],'/')?strrchr(av[1],'/')+1:av[1];double x;int d0=atoi(av[2]),d1=atoi(av[3]),nt,nd;double tr[64][3];
  if(!f||fscanf(f,"%lf%lf%lf%lf%lf%lf%lf%lf%lf%lf",&a,&sl,&n1,&Df,&K1,&nst,&mumax,&x,&x,&x)!=10)return 2;if(ac>4)sl*=atof(av[4]);double sh=ac>5?atof(av[5]):0;row();
  if(fscanf(f,"%d",&nt)!=1)return 2;for(int i=0;i<nt;i++)if(fscanf(f,"%lf%lf%lf",tr[i],tr[i]+1,tr[i]+2)!=3)return 2;
  if(fscanf(f,"%d",&nk)!=1)return 2;for(int i=0;i<nk;i++)if(fscanf(f,"%lf",ks+i)!=1)return 2;if(fscanf(f,"%d",&nb)!=1)return 2;for(int i=0;i<nb;i++)if(fscanf(f,"%lf%lf",kb+i,tb+i)!=2)return 2;
  int tot=0,fails=0;long allc=0;double wo=9,ws=9,wd=9,rmax=0,walias=0,c7m=0;if(fscanf(f,"%d",&nd)!=1)return 2;
  for(int d=0;d<nd;d++){int nc;if(fscanf(f,"%lf%lf%lf%lf%d",&eta,&La,&amax,&zmax,&nc)!=5)return 2;for(int i=0;i<nk;i++)if(fscanf(f,"%lf",al+i)!=1)return 2;for(int i=0;i<nb;i++)if(fscanf(f,"%lf",be+i)!=1)return 2;
    double(*R)[4]=malloc(32*nc);for(int i=0;i<nc;i++)for(int j=0;j<4;j++)if(fscanf(f,"%lf",&R[i][j])!=1)return 2;if(d<d0||d>d1){free(R);continue;}
    for(int i=0;i<nk;i++)if(al[i]<0)return 3;eta+=sh;des();KJ=0;cnt=0;bad=0;worst=9;
    double o=0;while(o<2&&!bad){double p=fmin(2,o<1e-4?1e-4:o*1.12);double hi=(o<=1&&p>=1)?3:fmax(wmx(o),wmx(p)),w=0;while(w<hi&&!bad){double y=fmin(hi*(1+1e-14),w<.002?.002:w*1.3);rec(o,p,w,y,0);w=y>=hi?hi:y;if(y>=hi)break;}o=p;}
    allc+=cnt;wd=fmin(wd,worst);if(bad){fails++;printf("design %d domination FAILS\n",d);}
    /* integrals on the N=300 torus grid */
    enum{N=300};static double c_[N],s2[N],mu1[N];for(int i=0;i<=N/2;i++){double p=2*PI*i/N;c_[i]=cos(p);s2[i]=sin(p)*sin(p);mu1[i]=((i==0||2*i==N)?1.:2.)/N;}
    double*J=calloc(nc*4,8),*A0=malloc(8*nc),*Z0=malloc(8*nc),*mm=malloc(8*nc);int*ti=malloc(4*nc),*br=malloc(4*nc);
    for(int i=0;i<nc;i++){double m=(R[i][0]+R[i][1])/2,r=(R[i][2]+R[i][3])/2,bs=-99;for(int j=0;j<nt;j++){double y=tr[j][1]+m*tr[j][2];if(y>bs+1e-12){bs=y;ti[i]=j;}}double G=(bs-m*r-errG)/6;br[i]=!(1-4*r>=4*G-4./3);Z0[i]=br[i]?4*G-4./3:1-4*r;A0[i]=12*G-m*(1-2*r)+m0;mm[i]=9;}
    double Jp=0,Ja=0,Jh=0,JC=0,J4=0,Jn=0,Jh0=0,Is=0,ab_=0;long np=0;
    for(int i=0;i<=N/2;i++)for(int j=0;j<=i;j++)for(int k=0;k<=j;k++){double W=mu1[i]*mu1[j]*mu1[k]*((i==j&&j==k)?1:(i==j||j==k)?3:6),C=(c_[i]+c_[j]+c_[k])/3,w=s2[i]+s2[j]+s2[k],q=fmax((1+C)/2,1e-300),lq=log(q),h=0,B=0;np++;
      for(int l=0;l<nk;l++)h+=al[l]*(ks[l]>0?exp(ks[l]*lq):1);for(int l=0;l<nb;l++)B+=be[l]*exp(kb[l]*lq-tb[l]*w);double wW=W*w;Jp+=wW*B*h;Ja+=wW*fabs(B)*h;Jh+=wW*h*h;JC+=wW*h*h*C;J4+=wW*h*h*h*h;Jn+=W*h*h*h*h;Jh0+=W*h*h;ab_+=wW*B*B*3;
      double g1=0,g2=0;for(int l=0;l<ng;l++)if(gk[l]>0){double t=gg[l]*gk[l]*exp((gk[l]-1)*lq);g1+=t;g2+=t*(gk[l]-1)/q;}double sw=sqrt(w),dg=g1*sw/6,lg=g2*w/36+g1/2,G=h*h;Is+=W*G*(w*(lg+2*dg/sqrt(m0)+4*G/m0)+2*sw*(dg+G/sqrt(m0))+1.5*G);
      double y=wW*B*B;for(int c=0;c<nc;c++){double M=A0[c]-6*Z0[c]*C;if(M<mm[c])mm[c]=M;if(M>0){double s=sqrt(M);J[4*c]+=y*s;J[4*c+1]+=y/s;J[4*c+2]+=y*C/s;}}}
    double al_=1;for(double t=.03;t<.25;t+=.004){double y=amax/(amax+m0)*(2+cosh(t))/3;if(y>=1)break;double s=0;for(int l=0;l<nb;l++)s+=fabs(be[l])*exp(kb[l]*log(1+(cosh(t)-1)/6)+tb[l]*sinh(t)*sinh(t));al_=fmin(al_,6*exp(-t*N)*s*s*(2+cosh(t)*cosh(t))*sqrt(amax+m0)*2/sqrt(1-y));}
    al_=al_*1.0001/sqrt(m0)+np*1.2e-16*(ab_*3+J4+Jn+Jh)+1e-9;walias=fmax(walias,al_);
    double r1=0;for(int i=0;i<4096;i++){double s=sin(PI*(i+.5)/4096);r1+=exp(-tau*s*s)/4096;}double R0=r1*r1*r1*1.0001;
    double mg=0;for(int l=0;l<ng;l++)mg+=gg[l]*mG[l];double Ix=(1+thc)/4*(cs*Is*1.001+3*P1*P1*Jh0*1.001*mg)+1e-9;   /* Is: gradients at the grid, factor 1.001 for the aliasing of smooth positive functions */
    double M2=2*amax+m0,z2=zmax*zmax,sE=(1/sqrt(m0)-1/sqrt(M2))/(M2-m0),RX=cE>0?1.03*.5*sqrt(6*amax/kap)*R0+3.5*e+1e-5:0,H2=H*H,H6=H2*H2*H2;
    double C4=1.5*(1+1/thz)*(1+e*e)*2*e*e*H2,C5=.375*(1+1/thc)*(36*e*e*zmax*(Jn+al_)*1.001/m0+4*e*e*pow(h1s,4)*(1+1.8*PI/Df/sqrt(m0))+144*pow(e*H,4)),C6=(T6+KJ/2)*2*e*e;
    double C7=288*H6/(K1*K1*v*th4)+613*H6*pow(Dr+2,3)/(K1*v*v)+4/sqrt(K1*H2*v)+1e-6;c7m=fmax(c7m,C7*La/eta2);
    double Itor=3/(2*PI*PI*n1)*1.02,noise=.5*sqrt((12+mumax)/(kap*(1-s_)))*Itor,th=PI/(2*a),ec=.5*pow(th*sqrt(1.5*n1)+eps*sqrt(n1/6),2),need=((noise+1e-6)/(1-ff)+10*ec)/.9+1e-4,ex8=La*H2/eta2*3*E8/((1-ff)*.9);rmax=fmax(rmax,ex8);
    for(int c=0;c<nc;c++){double J0=J[4*c]+al_,J1=J[4*c+1]+al_,J2=J[4*c+2],mi=9;tot++;int neg=0;
      double sG=1-.75*La-6*La*J1/(1-e1)+(br[c]?12*La*(J2-al_)/(1-e1)-3*La*z2*sE*(Jh+al_)/(1-e1):0),sZ=-3*(J2-al_)+1.5*z2*sE*fabs(JC);
      for(int p=0;p<4;p++){double m=R[c][p&1],r=R[c][2+(p>>1)],z=1-2*r,G=(tr[ti[c]][1]+m*tr[ti[c]][2]-m*r-errG)/6,a0=12*G-m*z+errz,ze=(br[c]?4*G-4./3:1-4*r)-errz;if(z>zmax+1e-12||12/sqrt(12.)-m*z>amax+1e-9)neg=1;
        double Q1=.5*(J0+(a0+m0)*J1-6*ze*(ze>0?J2-al_:J2+al_)),mean=a0+m0,Ei=((M2-mean)*(Jh+al_)/sqrt(m0)+(mean-m0)*(Jh+al_)/sqrt(M2)+6*ze*(JC+(ze>0?al_:-al_))*(1/sqrt(m0)-1/sqrt(M2)))/(M2-m0);
        double X=.75*G+(Q1-z*(Jp-al_)+z*eP*(Ja+al_)*1.001+z2/4*Ei)/(1-e1)+(1+thc)*z*(J4+al_)/4+zmax*Ix+C4+C5+C6+C7;mi=fmin(mi,(eta*r-(r-G)-errGp-La*X-cE*RX)/eta2);}
      wo=fmin(wo,mi);double su=mi-need-ex8;ws=fmin(ws,su);if(!(su>0&&sG>0&&sZ<0&&mm[c]>.02)||neg){fails++;}}
    free(R);free(J);free(A0);free(Z0);free(mm);free(ti);free(br);}
  printf("%s designs %d-%d rectangles %d cells %ld min domination %.2e min order %.5f min surplus %.5f alias+rounding %.1e excess term %.5f C7 part %.5f fails %d H0 %.5g lam %.4g eps %.3g RESULT %s\n",nm,d0,d1,tot,allc,wd,wo,ws,walias,rmax,c7m,fails,lam*.0245,lam,eps,fails?"REFUSED":"PASS");return 0;}
