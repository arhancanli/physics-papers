// Program 1 for the oscillator model. Reduced form: z_j' = lam_j (H - z_j), D = sum m_j z_j + E(t) + p(t), H = 1 where D < 0, H = 0 where D > 0,
// for every perturbation p with |p| <= eta and Lipschitz constant <= Lp. A set is c + B xi + rho with |xi_k| <= 1, |rho_j| <= r_j, and a label H.
// (1) the trap: the box of half width rho around the reference state at age T1 is followed to age 0 as one set; a second set follows the differences of two solutions;
// (2) the boxes: the cube Q = [0,1]^3 at age T0 is halved again and again (at most `depth` times) until the image of a box at age T1 lies in the trap with the same label.
// Boxes that cannot be decided at the largest depth are counted; nothing is claimed for them.
// usage: relay1 PREFIX K0 M T0 T1 rho eta Lp depth      (depth -1: trap only)     environment: PART, NPART share out the 512 boxes of depth 9; NOFORCE=e replaces E by the constant e (control); CENTRE=a,b,c sets the centre of the trap (default: a floating-point orbit)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#define PD 1e-9        // rounding, and the errors of the table of E
#define PZ 1e-13
#define NC 26
typedef struct{double c[3],B[3][NC],r[3];int H,n;long i;}P;
static double lam[3],m[3],q[3],K3,K2,VH[2],h,eta,Lp,eh[3],K2t,K3t,*F; static long N,K0; static int M;
static double mn(double a,double b){return a<b?a:b;} static double mx(double a,double b){return a>b?a:b;}
static double age(long i){return K0-(double)i*h;}
static double lin(const double*w,const P*p,double*W){double s=0;*W=0;for(int j=0;j<3;j++){s+=w[j]*p->c[j];*W+=fabs(w[j])*p->r[j];}for(int k=0;k<p->n;k++){double t=0;for(int j=0;j<3;j++)t+=w[j]*p->B[j][k];*W+=fabs(t);}return s;}
static double E0(long i){return i<N?F[6*i]:F[6*(i-1)+1];} static double E1(long i){return i<N?F[6*i+2]:F[6*(i-1)+3];}
typedef struct{double lo,hi,dl,dh,gc,dc;}V;    // enclosures of G and G' at a grid time, and their values at the centre
static V gv(const P*p,long i){V v;double W,s=p->H?-1:1,d=lin(m,p,&W)+E0(i);W+=eta+PD;v.gc=s*d;v.lo=s*d-W;v.hi=s*d+W;d=E1(i)-lin(q,p,&W);W+=Lp+PD;v.dc=s*d;v.dl=s*d-W;v.dh=s*d+W;return v;}
static void stepf(P*p){for(int j=0;j<3;j++){p->c[j]=p->H+(p->c[j]-p->H)*eh[j];for(int k=0;k<p->n;k++)p->B[j][k]*=eh[j];p->r[j]=p->r[j]*eh[j]+PZ;}}
static void stepd(P*p){for(int j=0;j<3;j++){for(int k=0;k<p->n;k++)p->B[j][k]*=eh[j];p->r[j]=p->r[j]*eh[j]+PZ;}}
static P*dset=0;      // set of the differences of two solutions with the same p (centre 0), carried along when not null
// a new column; if there is no room the smallest of the later columns goes into the box remainder
static void addcol(P*z,const double*v){ if(z->n==NC){ int kb=3;double sb=1e9; for(int l=3;l<NC;l++){double s=0;for(int j=0;j<3;j++)s+=fabs(z->B[j][l]); if(s<sb){sb=s;kb=l;}}
    for(int j=0;j<3;j++){z->r[j]+=fabs(z->B[j][kb]);z->B[j][kb]=z->B[j][NC-1];} z->n--; } for(int j=0;j<3;j++)z->B[j][z->n]=v[j]; z->n++; }
// clean crossing: image at the end of the window; the error lies along lam_j e^{-lam_j sg}, which does not move D in first order. diff=1: set of differences (A times R, R = distance of the switching times from the centre)
static double Rlast=0;
static void image(P*z,double sg,double wl,double gmin,double gmax,double te,int diff){ double im=(1/gmin+1/gmax)/2,ir=(1/gmin-1/gmax)/2+1e-13,ea=te,A=te,dir[3],v[3]; for(int j=0;j<3;j++)dir[j]=lam[j]*exp(-lam[j]*sg);
  double ds=mx(sg,wl-sg); for(int l=0;l<z->n;l++){ double g=0,g1=0,g2=0; for(int j=0;j<3;j++){double b=z->B[j][l]*exp(lam[j]*sg); g+=m[j]*b;g1+=q[j]*b;g2+=fabs(q[j]*lam[j]*b)*exp(lam[j]*ds);} double er=fabs(g1)*ds+g2*ds*ds/2; ea+=fabs(g)*ir+er*(im+ir); A+=(fabs(g)+er)*(im+ir); for(int j=0;j<3;j++)z->B[j][l]-=dir[j]*g*im; }
  double rr=0; for(int j=0;j<3;j++)rr+=fabs(m[j])*exp(lam[j]*wl)*z->r[j]; ea+=rr*(im+ir);A+=rr*(im+ir); if(A>wl+te)A=wl+te;
  double A2=A*A/2,A3=A*A*A/6,RR=A; if(diff){RR=Rlast;A2=A*RR;A3=A*RR*RR/2;} else Rlast=A;
  for(int j=0;j<3;j++)v[j]=dir[j]*ea; addcol(z,v); for(int j=0;j<3;j++){v[j]=dir[j]*lam[j]*A2;z->r[j]+=lam[j]*lam[j]*lam[j]*A3*exp(lam[j]*RR)+PZ;} addcol(z,v); }
typedef struct{long a,b;int H;}Ev; static Ev ev[4096]; static int nev=0;
// 0 reached iend, 1 a window lies over iend, 2 undecided contact (p unchanged since the start of the window), 3 no true state left
static int advance(P*p,long iend,int rec){ double pad2=h*h/8*K2t,pad3=h*h/8*K3t;
  while(p->i<iend){ long i=p->i; V v=gv(p,i); if(v.hi<0)return 3;
    P n=*p; stepf(&n); n.i=i+1; V v1=gv(&n,i+1);
    if((v.lo>pad2&&v1.lo>pad2)||mn(v.dl,v1.dl)-pad3>0){*p=n;if(dset)stepd(dset);continue;}       // on its side during the step, or moving away
    double ext=0,gl=v.dl-pad3,gh=v.dh+pad3; if(gh>=0)return 2; if(v.lo<=0){ext=(-v.lo+pad2)/(-gh)*1.5+1e-6; if(ext>.5||K2t*ext>.3*(-gh))return 2; gh+=K2t*ext;gl-=K2t*ext;}
    P w=*p; double tc=-1e9,te=0; if(v.gc<=0){tc=-(-v.gc)/(-v.dc);te=(K2t*tc*tc/2+PD+eta)/(-gh);} int ok=0; double g0=v.gc,d0=v.dc;
    for(long k=i;;k++){ if(k>=iend)return 1; if(k-i>640)return 2; stepf(&w); w.i=k+1; V a=gv(&w,k+1);
      gl=mn(gl,a.dl-pad3);gh=mx(gh,a.dh+pad3); if(gh>=-1e-6)return 2;
      if(tc<-1e8&&a.gc<=0){ double x=0,y=h; for(int it=0;it<60;it++){double t=(x+y)/2,s=t/h; double u=g0*(1+2*s)*(1-s)*(1-s)+d0*h*s*(1-s)*(1-s)+a.gc*s*s*(3-2*s)+a.dc*h*s*s*(s-1); if(u>0)x=t;else y=t;}
        tc=(k-i)*h+(x+y)/2; te=(PD+eta)/(-gh)+1e-12; }     // crossing time of the centre
      g0=a.gc;d0=a.dc;
      if(a.hi<-pad2){ double wl=(k+1-i)*h+ext; if(wl>8)return 2; double dH=p->H?-1:1;
        P z=w; double sg=(k+1-i)*h-tc; image(&z,sg,wl,-gh,-gl,te,0); for(int j=0;j<3;j++)z.c[j]=w.c[j]+dH*(1-exp(-lam[j]*sg));
        z.H=!p->H; V b=gv(&z,k+1); if(b.lo>pad2||b.dl>pad3){ if(rec&&nev<4096){ev[nev].a=i;ev[nev].b=k+1;ev[nev].H=z.H;nev++;} if(dset){for(long u=i;u<=k;u++)stepd(dset);image(dset,sg,wl,-gh,-gl,0,1);} *p=z; ok=1; break;} }
    } if(!ok)return 2; }
  return 0; }
static double rad(const P*p,int j){double s=p->r[j];for(int k=0;k<p->n;k++)s+=fabs(p->B[j][k]);return s;}
int main(int ac,char**av){ char f[500]; if(ac<10)return 9; K0=atol(av[2]);M=atoi(av[3]); double T0=atof(av[4]),T1=atof(av[5]),rho=atof(av[6]); eta=atof(av[7]);Lp=atof(av[8]); int maxd=atoi(av[9]); h=1./M;N=K0*M;
  double pr[10]; snprintf(f,500,"%s.par",av[1]); FILE*fp=fopen(f,"rb"); if(!fp||fread(pr,8,10,fp)!=10)return 2; fclose(fp); for(int j=0;j<3;j++){lam[j]=pr[j];m[j]=pr[3+j];q[j]=m[j]*lam[j];eh[j]=exp(-lam[j]*h);} K3=pr[6];K2=pr[7];VH[0]=pr[8];VH[1]=pr[9];
  F=malloc(N*48); snprintf(f,500,"%s.bin",av[1]); fp=fopen(f,"rb"); if(!fp||fread(F,48,N,fp)!=(size_t)N)return 2; fclose(fp);
  if(getenv("NOFORCE")){double o=atof(getenv("NOFORCE"));for(long i=0;i<N;i++){F[6*i]=F[6*i+1]=o;F[6*i+2]=F[6*i+3]=F[6*i+4]=F[6*i+5]=0;}}
  K2t=K2;K3t=K3; for(int j=0;j<3;j++){K2t+=1.05*fabs(m[j])*lam[j]*lam[j];K3t+=1.05*fabs(m[j])*pow(lam[j],3);}   // |H - z| <= 1.05 on all sets (checked below for the trap)
  // Lemma "one switch": the relay term kap(s) = - sum m_j lam_j e^{-lam_j s} is positive on (0,8]
  for(int k=0;k<=800;k++){double x=k*.01,t=0,dt=0;for(int j=0;j<3;j++){t-=q[j]*exp(-lam[j]*x);dt+=fabs(q[j])*lam[j];} if(x>.05&&t-.01*dt<=0){printf("RESULT FAIL sign of the relay term\n");return 4;} if(x<=.06){double u=0;for(int j=0;j<3;j++)u+=q[j]*lam[j]*exp(-lam[j]*x); if(u<=0){printf("RESULT FAIL sign of the relay term\n");return 4;}}}
  long i0=lround((K0-T0)*M),i1=lround((K0-T1)*M); double z[3]={.5,.5,.5},ref[3]; long ib=i0-1000L*M; if(ib<0)ib=0; for(long i=ib;i<i1;i++){double D=E0(i);for(int j=0;j<3;j++)D+=m[j]*z[j]; int H=D<0; for(int j=0;j<3;j++)z[j]=H+(z[j]-H)*eh[j];}   // floating-point guess of the reference state
  if(getenv("CENTRE"))sscanf(getenv("CENTRE"),"%lf,%lf,%lf",z,z+1,z+2);
  double D=E0(i1);for(int j=0;j<3;j++){D+=m[j]*z[j];ref[j]=z[j];} int rH=D<0; for(int j=0;j<3;j++)if(ref[j]<rho-.05||ref[j]>1.05-rho)return 8;
  P t;memset(&t,0,sizeof t);for(int j=0;j<3;j++){t.c[j]=ref[j];t.B[j][j]=rho;}t.H=rH;t.i=i1;t.n=3; P dd=t;for(int j=0;j<3;j++){dd.c[j]=0;dd.B[j][j]=2*rho;} dset=&dd; int rc=0; printf("trap at %.0f ka: centre %.6f %.6f %.6f label %d half width %g, eta %g, Lp %g\n",T1,ref[0],ref[1],ref[2],rH,rho,eta,Lp);
  double T2[8]={1200,1000,900,700,500,300,100,0}; for(int k=0;k<8;k++){ if(T2[k]>=T1)continue; long ie=lround((K0-T2[k])*M); do{rc=advance(&t,ie,1); if(rc==1)ie+=M;}while(rc==1&&ie<=N);
    if(rc){V v=gv(&t,t.i);printf("RESULT trap FAIL (code %d) at age %.2f: G [%.5f,%.5f] slope [%.5f,%.5f]\n",rc,age(t.i),v.lo,v.hi,v.dl,v.dh);return 1;}
    double dV=0,dW=fabs(VH[0])*dd.r[0]+fabs(VH[1])*dd.r[2],rm=0; for(int l=0;l<t.n;l++)dV+=fabs(VH[0]*t.B[0][l]+VH[1]*t.B[2][l]); dV=2*(dV+fabs(VH[0])*t.r[0]+fabs(VH[1])*t.r[2]); for(int l=0;l<dd.n;l++)dW+=fabs(VH[0]*dd.B[0][l]+VH[1]*dd.B[2][l]); for(int j=0;j<3;j++)rm=mx(rm,rad(&t,j));
    printf("  age %.0f: radius of the set %.3g, spread of V %.3g, difference of V for the same p %.3g\n",age(t.i),rm,dV,dW); }
  dset=0; int no=0; for(int e=0;e<nev;e++)if(ev[e].H){no++;printf("  onset [%.3f,%.3f]",age(ev[e].b),age(ev[e].a)); if(e+1<nev)printf("  end [%.3f,%.3f]",age(ev[e+1].b),age(ev[e+1].a)); printf("\n");} printf("RESULT trap PASS, %d onsets\n",no); fflush(stdout); if(maxd<0)return 0;
  int part=getenv("PART")?atoi(getenv("PART")):0,npart=getenv("NPART")?atoi(getenv("NPART")):1; typedef struct{double c[3],w[3];int d;}Bx; static Bx bs[256]; int nq=1; for(int j=0;j<3;j++)bs[0].c[j]=bs[0].w[j]=.5; bs[0].d=0; double good=0,bad=0; long idx=0,runs=0,ng=0,nb=0;
  while(nq>0){ Bx b=bs[--nq]; if(b.d==9&&(idx++)%npart!=part)continue; int ok=b.d>=9; if(ok){ runs++; for(int H=0;H<2&&ok;H++){ P p;memset(&p,0,sizeof p);for(int j=0;j<3;j++){p.c[j]=b.c[j];p.B[j][j]=b.w[j];}p.n=3;p.H=H;p.i=i0;
        long ie=i0; while(1){ ie+=40*M;if(ie>i1)ie=i1; rc=advance(&p,ie,0); if(rc==3)break; if(rc==2||(rc==1&&ie==i1)){ok=0;break;} if(ie==i1){ if(p.H!=rH)ok=0; for(int j=0;j<3&&ok;j++)if(fabs(p.c[j]-ref[j])+rad(&p,j)>rho)ok=0; break; } } } }   // code 3: no state with this label in the box
    double vol=ldexp(1.,-b.d); if(ok){good+=vol;ng++;continue;} if(b.d>=maxd){bad+=vol;nb++;continue;}
    int k=0; double g=0,wt[3]={3,1.5,1}; for(int j=0;j<3;j++)if(b.w[j]*wt[j]>g){g=b.w[j]*wt[j];k=j;} for(int s=-1;s<2;s+=2){Bx n=b;n.w[k]=b.w[k]/2;n.c[k]=b.c[k]+s*b.w[k]/2;n.d++;bs[nq++]=n;} }
  printf("RESULT boxes part %d of %d depth %d in the trap %ld volume %.10f ; undecided %ld volume %.10f ; runs %ld\n",part,npart,maxd,ng,good,nb,bad,runs); return 0; }
