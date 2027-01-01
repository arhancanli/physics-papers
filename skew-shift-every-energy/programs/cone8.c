/* CONE8 (two-sided, adaptive cells, fields affine in the parameter).
   Cocycle A(x,y)=[[V-E,-1],[1,0]], V=lam(z+1/z), z=exp(2 pi i x - s), over T(x,y)=(x+y,y+w).
   One parameter mu (E or lam) runs through [mu0-De, mu0+De]; lam (or E) and w have small extra half widths dl (dE) and dw.
   The torus is cut into NX x NY cells; a cell is cut again into m x m subcells where the angle of the two fields is small.
   On each subcell Q (centre p0, p=p0+(a,b), |a|<=A, |b|<=B, mu=mu0+e, |e|<=De) two affine fields c, t: f = f0 + a fx + b fy + e fe (any data are allowed) and r>0.
   D(p,mu) = {lines spanned by c + beta t, |beta|<=r}.
   CHECK for every Q, p in Q, every Q' meeting T(Q), primes at Tp:   den = |Ac^t'| - r|At^t'| > 0,  |c'^t'| > 0,  (|c'^Ac| + r|c'^At|)/den <= r'.
   Then the coefficient of c grows per step by k, | |k| - |Ac^t'|/|c'^t'| | <= r|At^t'|/|c'^t'|, and
        lower + slope*e <= L(s; mu0+e) <= upper + slope*e        for all |e| <= De (lower, slope, upper are printed).
   ROUNDING (lemma and count in the paper): u = 2^-53. Every wedge gets RND = 1e-13 = 900 u times the product of the sizes of its factors; at most 110 u of it are needed.
   The offsets al, be of a point in the coordinates of Q' carry an absolute error below 14 u = 1.6e-15, which is multiplied by the slope of the field; for this the deviation dv of a field contains 4e-15 |dg/dx|
   (and the half width dw is enlarged by 1e-12, which multiplies |dg/dy|). The second bound of the quotient |c'^At|/|Ac^t'| is used only if its exponent is below 50.
   Quotients and logarithms get 1e-12, every cell 1e-9, the mean 1e-8. sqrt, sin, cos, exp, log of the library are assumed good to 4 units in the last place. The smallest den and the largest slope are printed.
   usage: cone8 mode lam E s NX NY De dother dw P w TH [TL [ETA]]     mode E or L (which parameter moves); dother = half width of the other one; TH, TL: m = max of TH/angle and (variation of c and t over the cell)/(TL*angle), rounded up, at most 16; any choice is allowed
   environment MB = memory limit (default 280); DAMAGE=1: all radii are halved after convergence and one more pass is made, it must find violations
   compile with -DSMALL for small couplings: only the enlargement of r between two passes is different (additive 1e-4). The last pass changes nothing, so it is the check. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <sys/resource.h>
#define RND 1e-13
#ifdef SMALL
#define RUP 1.001
#define RAD 1e-4
#else
#define RUP 1.02
#define RAD 1e-5
#endif
#define TP 6.283185307179586477
typedef struct{double x,y;}C; typedef struct{C f1,f2,x1,x2,y1,y2,e1,e2;}F;
static inline C ad(C p,C q){return (C){p.x+q.x,p.y+q.y};} static inline C sb(C p,C q){return (C){p.x-q.x,p.y-q.y};}
static inline C mu(C p,C q){return (C){p.x*q.x-p.y*q.y,p.x*q.y+p.y*q.x};} static inline C sc(double k,C q){return (C){k*q.x,k*q.y};}
static inline C cj(C p){return (C){p.x,-p.y};} static inline double ab(C p){return sqrt(p.x*p.x+p.y*p.y);} static inline double nm(C p,C q){return sqrt(p.x*p.x+p.y*p.y+q.x*q.x+q.y*q.y);}
static inline double rq(C p,C q){return (p.x*q.x+p.y*q.y)/(q.x*q.x+q.y*q.y);} /* Re p/q */
static inline C X(C a1,C a2,C b1,C b2){return sb(mu(a1,b2),mu(a2,b1));}
static double peak(void){struct rusage r;getrusage(RUSAGE_SELF,&r);
#ifdef __APPLE__
  return r.ru_maxrss/1e6;
#else
  return r.ru_maxrss/1e3;
#endif
}
static double lam,E,s,De,dl,dE,dw,w,ep,em,VA,cs; static int modeL,P;
static void pot(double x,C*V,C*V1,C*Vm){double c=cos(TP*x),q=sin(TP*x);C Z={c*(em+ep),q*(em-ep)},Z1={-TP*q*(em+ep),TP*c*(em-ep)};*V=(C){lam*Z.x-E,lam*Z.y};*V1=sc(lam,Z1);*Vm=modeL?Z:(C){-1,0};}
/* fields: which=0 past (P sites), which=1 future (P sites and the site itself); v=(psi_0,psi_-1) */
static void field(double x,double y,int which,float*u){C a=which?(C){0,0}:(C){1,0},b=which?(C){1,0}:(C){0,0},O={0,0},ax=O,bx=O,ay=O,by=O,ae=O,be=O;
  for(int j=P;j>=(which?0:1);j--){double m=which?j:-j,xj=which?x+fmod(j*y+.5*j*(j-1.)*w,1.):x-fmod(j*y-.5*j*(j+1.)*w,1.);C V,V1,Vm;pot(xj,&V,&V1,&Vm);
    C*o=which?&b:&a,*q=which?&a:&b,*ox=which?&bx:&ax,*qx=which?&ax:&bx,*oy=which?&by:&ay,*qy=which?&ay:&by,*oe=which?&be:&ae,*qe=which?&ae:&be;
    C d=mu(V1,*o),t=sb(mu(V,*o),*q),tx=ad(sb(mu(V,*ox),*qx),d),ty=ad(sb(mu(V,*oy),*qy),sc(m,d)),te=ad(sb(mu(V,*oe),*qe),mu(Vm,*o));
    *q=*o;*qx=*ox;*qy=*oy;*qe=*oe;*o=t;*ox=tx;*oy=ty;*oe=te;double k=1/nm(a,b);a=sc(k,a);b=sc(k,b);ax=sc(k,ax);bx=sc(k,bx);ay=sc(k,ay);by=sc(k,by);ae=sc(k,ae);be=sc(k,be);}
  C*D[3][2]={{&ax,&bx},{&ay,&by},{&ae,&be}};for(int h=0;h<3;h++){C g=ad(mu(cj(a),*D[h][0]),mu(cj(b),*D[h][1]));*D[h][0]=sb(*D[h][0],mu(g,a));*D[h][1]=sb(*D[h][1],mu(g,b));}
  C v[8]={a,b,ax,bx,ay,by,ae,be};for(int h=0;h<8;h++){u[2*h]=v[h].x;u[2*h+1]=v[h].y;}}
static inline F getf(const float*u,int fl){F f;double*d=(double*)&f;for(int h=0;h<16;h++)d[h]=u[h];if(fl)for(int h=2;h<16;h+=4){d[h]=-d[h];d[h+1]=-d[h+1];}return f;}
typedef struct{C w1,w2,a1,a2,b1,b2,e1,e2;double nw,lin,q,sz;}I1;
static I1 img(const F*f,C V,C V1,C Vm,double A,double B,double R2){I1 r;r.w1=sb(mu(V,f->f1),f->f2);r.w2=f->f1;r.a1=ad(sb(mu(V,f->x1),f->x2),mu(V1,f->f1));r.a2=f->x1;r.b1=sb(mu(V,f->y1),f->y2);r.b2=f->y1;
  r.e1=ad(sb(mu(V,f->e1),f->e2),mu(Vm,f->f1));r.e2=f->e1;double d1=A*ab(f->x1)+B*ab(f->y1)+De*ab(f->e1),dc=A*nm(f->x1,f->x2)+B*nm(f->y1,f->y2)+De*nm(f->e1,f->e2);
  r.nw=nm(r.w1,r.w2);r.lin=A*nm(r.a1,r.a2)+B*nm(r.b1,r.b2)+De*nm(r.e1,r.e2);r.sz=VA*(nm(f->f1,f->f2)+dc);r.q=(ab(V1)*A+ab(Vm)*De)*d1+R2*(ab(f->f1)+d1)+RND*r.sz;return r;}
/* the field data g of Q' seen from Q: value at the image of the centre, and derivatives in a, b, e; ny = |dg/dy|, sz = size */
typedef struct{C q1,q2,a1,a2,b1,b2,e1,e2;double n0,lin,ny,sz,nx,dv;}Q1; /* dv = bound for the deviation from the affine form: dw|dg/dy| and the rounding of al */
static Q1 pull(const F*g,double al,double be,double A,double B){Q1 r;r.q1=ad(g->f1,ad(sc(al,g->x1),sc(be,g->y1)));r.q2=ad(g->f2,ad(sc(al,g->x2),sc(be,g->y2)));r.a1=g->x1;r.a2=g->x2;r.b1=ad(g->x1,g->y1);r.b2=ad(g->x2,g->y2);r.e1=g->e1;r.e2=g->e2;
  double nx=nm(g->x1,g->x2);r.ny=nm(g->y1,g->y2);r.n0=nm(r.q1,r.q2);r.lin=A*nx+B*nm(r.b1,r.b2)+De*nm(r.e1,r.e2);r.sz=nm(g->f1,g->f2)+(fabs(al)+A+B)*nx+(fabs(be)+B)*r.ny+De*nm(r.e1,r.e2)+dw*r.ny;r.nx=nx;r.dv=dw*r.ny+4e-15*nx;return r;}
typedef struct{C f0,fa,fb,fe;double m0,lin,rest;}W;
static inline W wedge(const I1*u,const Q1*q,double A,double B){W r;r.f0=X(u->w1,u->w2,q->q1,q->q2);r.fa=ad(X(u->a1,u->a2,q->q1,q->q2),X(u->w1,u->w2,q->a1,q->a2));r.fb=ad(X(u->b1,u->b2,q->q1,q->q2),X(u->w1,u->w2,q->b1,q->b2));
  r.fe=ad(X(u->e1,u->e2,q->q1,q->q2),X(u->w1,u->w2,q->e1,q->e2));r.m0=ab(r.f0);r.lin=A*ab(r.fa)+B*ab(r.fb)+De*ab(r.fe);
  r.rest=u->lin*q->lin+u->q*(q->n0+q->lin+q->dv)+(u->nw+u->lin)*q->dv+RND*u->sz*q->sz;return r;}
static inline double lerr(const W*f){double z=(f->lin+f->rest)/f->m0;if(z<=.5)return f->rest/f->m0+z*z+1e-12;return z<.999?z-log(1-z)+1e-12:1e9;}
/* scale of t (data only): log of G = 1 + sum_j exp(j*eta) prod_(i<=j) |At|/|Ac| at the i-th past site, for unit c, t; with t replaced by G t one radius per cell is enough when L is small */
static double scaleG(double x,double y,double eta){enum{W=4000};static double lc[W],lt[W];int Q=P/2,R=P+Q;if(R>=W)R=W-1,Q=R-P;
#define SITE(j) (x+fmod((j)*y+.5*(j)*((j)-1.)*w,1.))
#define POTV(j) double c_=cos(TP*SITE(j)),q_=sin(TP*SITE(j)),vr=lam*c_*(ep+em)-E,vi=lam*q_*(em-ep)
#define ROT(p,q,n) {double tr=vr*p[0]-vi*p[1]-q[0],ti=vr*p[1]+vi*p[0]-q[1];q[0]=p[0];q[1]=p[1];p[0]=tr;p[1]=ti;n=sqrt(p[0]*p[0]+p[1]*p[1]+q[0]*q[0]+q[1]*q[1]);p[0]/=n;p[1]/=n;q[0]/=n;q[1]/=n;}
  double a[2]={1,0},b[2]={0,0},c[2]={1,0},d[2]={0,0},n;for(int j=-R;j<=-1;j++){POTV(j);ROT(a,b,n);if(-j<=P)lc[-j]=log(n);}
  for(int j=R;j>=-P;j--){POTV(j);ROT(c,d,n);if(j<0)lt[-j]=-log(n);}
  double S=1,l=0;for(int j=1;j<=P;j++){l+=lt[j]-lc[j]+eta;if(l<-40)break;S+=exp(l);}return log(S);}
static void gfield(float*g,int MX,int NY,double hx,double hy,double eta){for(long n=0;n<(long)MX*NY;n++)g[n]=eta>0?scaleG((n%MX+.5)*hx,(n/MX+.5)*hy,eta):0;}
static void gjet(const float*g,int MX,int NY,long n,double hx,double hy,double o[3]){int i=n%MX,k=n/MX;o[0]=g[n];o[1]=(g[(long)k*MX+(i+1)%MX]-g[(long)k*MX+(i+MX-1)%MX])/(2*hx);o[2]=(g[(long)((k+1)%NY)*MX+i]-g[(long)((k+NY-1)%NY)*MX+i])/(2*hy);}
int main(int ac,char**av){if(ac<13){fprintf(stderr,"arguments\n");return 2;}
  modeL=av[1][0]=='L';lam=atof(av[2]);E=atof(av[3]);s=atof(av[4]);int NX=atoi(av[5]),NY=atoi(av[6]);De=atof(av[7])+1e-12;double doth=atof(av[8]);dw=atof(av[9])+1e-12;P=atoi(av[10]);w=atof(av[11]);double TH=atof(av[12]),TL=ac>13?atof(av[13]):0,eta=ac>14?atof(av[14]):0;
  dl=modeL?0:doth;dE=modeL?doth:0;double MB=getenv("MB")?atof(getenv("MB")):280;ep=exp(s);em=exp(-s);cs=(lam+dl+(modeL?De:0))*(ep+em);
  int hf=(E==0&&NX%2==0),MX=hf?NX/2:NX;long NB=(long)MX*NY;double hx=1./NX,hy=1./NY;VA=cs+fabs(E)+De+dE+TP*cs*hx/2+2;
  /* half torus at E=0: the field at (x+1/2; E0=0, e) is (c1,-c2) of (x; -e); so the e-derivative changes sign as well: handled by fl */
  int*st=malloc((NB+1)*sizeof(int));unsigned char*M=malloc(NB);long N=0;
  float tmp[32];int mx=1;
  for(long n=0;n<NB;n++){double x=(n%MX+.5)*hx,y=(n/MX+.5)*hy;field(x,y,0,tmp);field(x,y,1,tmp+16);F c=getf(tmp,0),t=getf(tmp+16,0);
    C g0=X(c.f1,c.f2,t.f1,t.f2),ga=ad(X(c.x1,c.x2,t.f1,t.f2),X(c.f1,c.f2,t.x1,t.x2)),gb=ad(X(c.y1,c.y2,t.f1,t.f2),X(c.f1,c.f2,t.y1,t.y2)),ge=ad(X(c.e1,c.e2,t.f1,t.f2),X(c.f1,c.f2,t.e1,t.e2));double mi=9;
    for(int i=-2;i<=2;i++)for(int j=-2;j<=2;j++)for(int k=-1;k<=1;k++){double v=ab(ad(ad(g0,sc(i*hx/4,ga)),ad(sc(j*hy/4,gb),sc(k*De,ge))));if(v<mi)mi=v;}
    int m=(int)ceil(TH/(mi+1e-9));if(TL>0){double li=hx/2*(nm(c.x1,c.x2)+nm(t.x1,t.x2))+hy/2*(nm(c.y1,c.y2)+nm(t.y1,t.y2));int m2=(int)ceil(fmin(99,li/(TL*(mi+1e-9))));if(m2>m)m=m2;}if(m<1)m=1;if(m>16)m=16;if(m>mx)mx=m;st[n]=(int)N;M[n]=m;N+=m*m;}
  st[NB]=(int)N;if(N*136./1e6>MB){printf("RESULTC memory: %ld subcells FAIL\n",N);return 8;}
  float*D=malloc(N*128),*r=malloc(N*4);if(!D||!r)return 9;
  for(long n=0;n<NB;n++){int m=M[n];for(int v=0;v<m;v++)for(int u=0;u<m;u++){double x=(n%MX+(u+.5)/m)*hx,y=(n/MX+(v+.5)/m)*hy;float*d=D+32*(st[n]+(long)v*m+u);field(x,y,0,d);field(x,y,1,d+16);}}
  if(eta>0){float*gf=malloc(NB*4);gfield(gf,MX,NY,hx,hy,eta);for(long n=0;n<NB;n++){double o[3];gjet(gf,MX,NY,n,hx,hy,o);int m=M[n];for(int v=0;v<m;v++)for(int u=0;u<m;u++){
      float*d=D+32*(st[n]+(long)v*m+u)+16;double z=exp(o[0]+o[1]*((u+.5)/m-.5)*hx+o[2]*((v+.5)/m-.5)*hy);for(int h=0;h<4;h++){d[4+h]=z*(d[4+h]+o[1]*d[h]);d[8+h]=z*(d[8+h]+o[2]*d[h]);d[12+h]*=z;}for(int h=0;h<4;h++)d[h]*=z;}}free(gf);}
  for(long n=0;n<N;n++)r[n]=1e-6f;
  int*ord=malloc(NY*sizeof(int));{char*sn=calloc(NY,1);int k=0,sh=(int)floor(w*NY+.5)%NY;for(int q=0;q<NY;q++){while(sn[k])k=(k+1)%NY;ord[q]=k;sn[k]=1;k=(k+sh)%NY;}free(sn);}
  long ch=0,bad=0;int it;double gs=0,gu=0,ge=0,mden=0,mang=0,rmax=0,smax=0;long nskip=0;int dmg=getenv("DAMAGE")?1:0;
  for(it=0;it<300;it++){ch=bad=nskip=0;gs=gu=ge=0;rmax=smax=0;mden=mang=1e9;
    for(int kq=0;kq<NY;kq++){int k=ord[kq];for(int i=0;i<MX;i++){long n=(long)k*MX+i;int m=M[n];double A=hx/2/m,B=hy/2/m,wt=1./((double)m*m);
      double R2=cs*TP*TP*A*A/2+(ep+em)*dl+dE+(modeL?(ep+em)*TP*A*De:0);
      for(int v=0;v<m;v++)for(int u=0;u<m;u++){long id=st[n]+(long)v*m+u;double t=r[id]*(1+1e-9),xc=(i+(u+.5)/m)*hx,yc=(k+(v+.5)/m)*hy;if(t>rmax)rmax=t;F fc=getf(D+32*id,0),ft=getf(D+32*id+16,0);
        C V,V1,Vm;pot(xc,&V,&V1,&Vm);I1 wc=img(&fc,V,V1,Vm,A,B,R2),wx=img(&ft,V,V1,Vm,A,B,R2);
        double H=1e9,HU=-1e9,var=0,a0=0,b0=0,e0=0;int first=1;
        double Xl=(xc+yc-A-B)*NX-1e-7,Xh=(xc+yc+A+B)*NX+1e-7,Yl=(yc+w-B-dw)*NY-1e-7,Yh=(yc+w+B+dw)*NY+1e-7;
        for(int kk=(int)floor(Yl);kk<=(int)floor(Yh);kk++)for(int ii=(int)floor(Xl);ii<=(int)floor(Xh);ii++){int ix=(ii+NX)%NX,fl=0;if(ix>=MX){ix-=MX;fl=1;}long nb=(long)(kk%NY)*MX+ix;int mm=M[nb];
          int u0=(int)floor((Xl-ii)*mm-1e-6),u1=(int)floor((Xh-ii)*mm+1e-6),v0=(int)floor((Yl-kk)*mm-1e-6),v1=(int)floor((Yh-kk)*mm+1e-6);if(u0<0)u0=0;if(v0<0)v0=0;if(u1>mm-1)u1=mm-1;if(v1>mm-1)v1=mm-1;
          for(int vv=v0;vv<=v1;vv++)for(int uu=u0;uu<=u1;uu++){long jd=st[nb]+(long)vv*mm+uu;F gc=getf(D+32*jd,fl),gt=getf(D+32*jd+16,fl);if(fl){gc.e1=sc(-1,gc.e1);gc.e2=sc(-1,gc.e2);gt.e1=sc(-1,gt.e1);gt.e2=sc(-1,gt.e2);if(modeL){gc.e1=sc(-1,gc.e1);gc.e2=sc(-1,gc.e2);gt.e1=sc(-1,gt.e1);gt.e2=sc(-1,gt.e2);}}
            double al=xc+yc-(ii+(uu+.5)/mm)*hx,be=yc+w-(kk+(vv+.5)/mm)*hy;Q1 qc=pull(&gc,al,be,A,B),qt=pull(&gt,al,be,A,B);
            W ct=wedge(&wc,&qt,A,B),tt=wedge(&wx,&qt,A,B),cc=wedge(&wc,&qc,A,B),tc=wedge(&wx,&qc,A,B);
            I1 g;g.w1=qc.q1;g.w2=qc.q2;g.a1=qc.a1;g.a2=qc.a2;g.b1=qc.b1;g.b2=qc.b2;g.e1=qc.e1;g.e2=qc.e2;g.nw=qc.n0;g.lin=qc.lin;g.q=qc.dv;g.sz=qc.sz;W an=wedge(&g,&qt,A,B);
            double lo=ct.m0-ct.lin-ct.rest,tu=t*(tt.m0+tt.lin+tt.rest),den=lo-tu,la=an.m0-an.lin-an.rest;if(den<mden)mden=den;if(la<mang)mang=la;if(!(den>1e-3)||!(la>1e-3)||!(den>1e-5*lo)){bad++;continue;}{double sl=fmax(qc.nx/nm(gc.f1,gc.f2),qt.nx/nm(gt.f1,gt.f2));if(sl>smax)smax=sl;}
            /* quotient |c'^At|/|Ac^t'|: crude bound, or through the logarithm, where the common gradients cancel; the smaller one */
            double qt1=(tc.m0+tc.lin+tc.rest)/lo,dq=A*fabs(rq(tc.fa,tc.f0)-rq(ct.fa,ct.f0))+B*fabs(rq(tc.fb,tc.f0)-rq(ct.fb,ct.f0))+De*fabs(rq(tc.fe,tc.f0)-rq(ct.fe,ct.f0)),xx=lerr(&tc)+lerr(&ct)+dq;if(xx<50){double qt2=tc.m0/ct.m0*exp(xx);if(qt2<qt1)qt1=qt2;}else nskip++; /* not a number: skipped as well */
            double R=((cc.m0+cc.lin+cc.rest)/lo+t*qt1)/(1-tu/lo)*(1+1e-9)+1e-9;if(!(R<1e9)){bad++;continue;}if(R>r[jd]){ch++;r[jd]=(float)(R*RUP+RAD);}
            double ga=rq(ct.fa,ct.f0)-rq(an.fa,an.f0),gb=rq(ct.fb,ct.f0)-rq(an.fb,an.f0),gg=rq(ct.fe,ct.f0)-rq(an.fe,an.f0);if(first){a0=ga;b0=gb;e0=gg;first=0;}
            double vr=A*fabs(ga-a0)+B*fabs(gb-b0)+De*fabs(gg-e0);if(vr>var)var=vr;double lg=log(ct.m0/an.m0),le=lerr(&ct)+lerr(&an)+1e-12,q=tu/lo*(1+1e-12);
            double h=lg-le+log(1-q),hu=lg+le+log(1+q);if(h<H)H=h;if(hu>HU)HU=hu;}}
        if(first)bad++;gs+=wt*(H-var-1e-9);gu+=wt*(HU+var+1e-9);ge+=wt*e0;}}}
    if(getenv("V"))printf("it %d sub %ld changed %ld bad %ld rmax %.3f den %.4f ang %.4f lower %.5f upper %.5f\n",it,N,ch,bad,rmax,mden,mang,gs/NB,gu/NB);
    if(dmg==2){printf("DAMAGE all radii halved: %ld violations, %ld bad pairs\n",ch,bad);bad++;break;}
    if(dmg==1&&ch==0&&bad==0){for(long n=0;n<N;n++)r[n]*=.5f;dmg=2;continue;}
    if(ch==0||(it>0&&bad>0)||bad>N/20||rmax>1e4||peak()>MB)break;}
  if(hf&&!modeL)ge=0; /* E0=0: the growth at (x+1/2; e) is that at (x; -e), so the two halves have opposite slopes and the mean slope is 0 */
  int ok=bad==0&&ch==0&&it<300&&gs/NB>-50&&peak()<=MB;
  printf("RESULTC %c lam=%.12g E=%.12g +-%.12g other+-%.3g w=%.12g+-%.3g s=%.12g mesh %dx%d m<=%d sub %ld: %s lower %.7f slope %.7f upper %.7f | den %.4f ang %.4f rmax %.3f slope %.1f skipped %ld its %d peak %.0f MB\n",
    av[1][0],lam,E,De-1e-12,doth,w,dw-1e-12,s,NX,NY,mx,N,ok?"PASS":"FAIL",ok?gs/NB-1e-8:-99.,ok?ge/NB:0.,ok?gu/NB+1e-8:99.,mden,mang,rmax,smax,nskip,it+1,peak());return ok?0:1;}
