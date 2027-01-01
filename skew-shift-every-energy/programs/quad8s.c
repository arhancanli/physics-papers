/* PROGRAM 2: the same two lemmas as program 1, other means: fields that are QUADRATIC in the cell offsets and in the parameter, and generic Taylor models of degree 2
   in (a,b,e) with an error ball that takes all higher terms, all widths and the rounding of every operation. No wedge formula is derived by hand, the whole torus is used
   (no symmetry), other starting vectors.
   Model: A(x,y)=[[V-E,-1],[1,0]], V=lam(z+1/z), z=exp(2 pi i x - s), T(x,y)=(x+y,y+w). Parameter mu=mu0+e, |e|<=De, mu=E (mode E) or lam (mode L).
   D(p,mu)={lines spanned by c+beta t, |beta|<=r(cell)}. CHECK (all p in Q, all Q' meeting T(Q), primes at Tp): |Ac^t'|-r|At^t'|>0, |c'^t'|>0, (|c'^Ac|+r|c'^At|)/(|Ac^t'|-r|At^t'|)<=r'.
   RESULT: lower + slope*e <= L(s;mu0+e) <= upper + slope*e.
   ROUNDING: every operation on Taylor models adds U = 1e-14 (45 units 2^-53*2) times the product (sum) of the sizes; one operation uses fewer than 20 roundings per coefficient.
   sqrt, sin, cos, exp, log of the library are assumed good to 4 units in the last place.
   usage: quad8 mode lam E s NX NY De dother dw P w TH TL [ETA]     environment MB, V as in program 1   VERSION s (small couplings): differs from the version without s only in how r is enlarged between passes (additive 1e-4). The last pass, which is the check, is the same.
*/
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <sys/resource.h>
#define U 1e-14
#define TP 6.283185307179586477
typedef struct{double x,y;}C; typedef struct{C c[10];double r,m0,n1,n2;}T;  /* monomials 1 a b e aa ab ae bb be ee; r error ball; m0,n1,n2 sizes of the parts */
static const int I[10]={0,1,2,3,1,1,1,2,2,3},J[10]={0,0,0,0,1,2,3,2,3,3};
static double g[10];static double lam,E,s,De,dw,w,ep,em,extra;static int modeL,P;
static inline C ad(C p,C q){return (C){p.x+q.x,p.y+q.y};} static inline C sb(C p,C q){return (C){p.x-q.x,p.y-q.y};}
static inline C mu(C p,C q){return (C){p.x*q.x-p.y*q.y,p.x*q.y+p.y*q.x};} static inline C sc(double k,C q){return (C){k*q.x,k*q.y};}
static inline void ac(C*z,C p,C q){z->x+=p.x*q.x-p.y*q.y;z->y+=p.x*q.y+p.y*q.x;} static inline double ab(C p){return sqrt(p.x*p.x+p.y*p.y);}
static inline C dv(C p,C q){double d=q.x*q.x+q.y*q.y;return (C){(p.x*q.x+p.y*q.y)/d,(p.y*q.x-p.x*q.y)/d};}
static inline void siz(T*p){p->m0=ab(p->c[0]);p->n1=p->n2=0;for(int k=1;k<4;k++)p->n1+=ab(p->c[k])*g[k];for(int k=4;k<10;k++)p->n2+=ab(p->c[k])*g[k];}
static inline double tot(const T*p){return p->m0+p->n1+p->n2;}
static inline double up(const T*p){return (tot(p)+p->r)*(1+U);} static inline double lo(const T*p){return p->m0*(1-U)-(p->n1+p->n2+p->r)*(1+U);}
/* p1*q2 - p2*q1, all degree <= 2 terms kept */
static T wedge(const T*p1,const T*p2,const T*q1,const T*q2){T z;for(int k=0;k<10;k++)z.c[k]=(C){0,0};
  for(int h=0;h<2;h++){const T*p=h?p2:p1,*q=h?q1:q2;C t[10];t[0]=mu(p->c[0],q->c[0]);for(int k=1;k<10;k++){t[k]=mu(p->c[0],q->c[k]);ac(&t[k],p->c[k],q->c[0]);}
    ac(&t[4],p->c[1],q->c[1]);ac(&t[5],p->c[1],q->c[2]);ac(&t[5],p->c[2],q->c[1]);ac(&t[6],p->c[1],q->c[3]);ac(&t[6],p->c[3],q->c[1]);ac(&t[7],p->c[2],q->c[2]);ac(&t[8],p->c[2],q->c[3]);ac(&t[8],p->c[3],q->c[2]);ac(&t[9],p->c[3],q->c[3]);
    for(int k=0;k<10;k++)z.c[k]=h?sb(z.c[k],t[k]):t[k];}
  double R=0;for(int h=0;h<2;h++){const T*p=h?p2:p1,*q=h?q1:q2;double tp=tot(p),tq=tot(q);R+=p->n1*q->n2+p->n2*q->n1+p->n2*q->n2+tp*q->r+p->r*tq+p->r*q->r+8*U*tp*tq;}
  z.r=R*(1+U);siz(&z);return z;}
static void pot(double x,C*Z){double c=cos(TP*x),q=sin(TP*x);Z[0]=(C){c*(ep+em),q*(em-ep)};Z[1]=(C){-TP*q*(ep+em),TP*c*(em-ep)};Z[2]=(C){-TP*TP*Z[0].x/2,-TP*TP*Z[0].y/2};}
/* quadratic jet of the direction from the past (which=0) or the future (which=1); offsets of site j: a + m b */
static void jet(double x,double y,int which,float*o){C f[2][10];for(int h=0;h<2;h++)for(int k=0;k<10;k++)f[h][k]=(C){0,0};f[0][0]=(C){which?.31:.95,.1};f[1][0]=(C){which?.95:.31,-.2};int hot=which?1:0,cnt=0;
  for(int j=P;j>=(which?0:1);j--){double m=which?j:-j,xj=which?x+fmod(j*y+.5*j*(j-1.)*w,1.):x-fmod(j*y-.5*j*(j+1.)*w,1.);C Z[3],v[10];pot(xj,Z);for(int k=0;k<10;k++)v[k]=(C){0,0};
    v[0]=sc(lam,Z[0]);v[0].x-=E;v[1]=sc(lam,Z[1]);v[2]=sc(m,v[1]);v[4]=sc(lam,Z[2]);v[5]=sc(2*m,v[4]);v[7]=sc(m*m,v[4]);if(modeL){v[3]=Z[0];v[6]=Z[1];v[8]=sc(m,Z[1]);}else v[3]=(C){-1,0};
    C*p=f[hot],*q=f[1-hot],t[10];t[0]=mu(p[0],v[0]);for(int k=1;k<10;k++){t[k]=mu(p[0],v[k]);ac(&t[k],p[k],v[0]);if(k>3){ac(&t[k],p[I[k]],v[J[k]]);if(I[k]!=J[k])ac(&t[k],p[J[k]],v[I[k]]);}}
    for(int k=0;k<10;k++){C z=sb(t[k],q[k]);q[k]=p[k];p[k]=z;}
    if(++cnt%6==0||j==(which?0:1)){ /* divide by the scalar jet <f(0), f>, so that the direction keeps its size */
      C a=f[0][0],b=f[1][0];double n=1/(a.x*a.x+a.y*a.y+b.x*b.x+b.y*b.y),rn=sqrt(n);C u[10],i[10];for(int k=0;k<10;k++){u[k]=(C){0,0};ac(&u[k],(C){a.x*n,-a.y*n},f[0][k]);ac(&u[k],(C){b.x*n,-b.y*n},f[1][k]);}
      i[0]=(C){rn,0};for(int k=1;k<4;k++)i[k]=sc(-rn,u[k]);for(int k=4;k<10;k++){C z=sc(-1,u[k]),y2=mu(u[I[k]],u[J[k]]);i[k]=sc(rn,ad(z,sc(I[k]==J[k]?1:2,y2)));}
      for(int h=0;h<2;h++){C*p2=f[h];C t2[10];t2[0]=mu(p2[0],i[0]);for(int k=1;k<10;k++){t2[k]=mu(p2[0],i[k]);ac(&t2[k],p2[k],i[0]);if(k>3){ac(&t2[k],p2[I[k]],i[J[k]]);if(I[k]!=J[k])ac(&t2[k],p2[J[k]],i[I[k]]);}}for(int k=0;k<10;k++)p2[k]=t2[k];}}}
  for(int h=0;h<2;h++)for(int k=0;k<10;k++){o[20*h+2*k]=f[h][k].x;o[20*h+2*k+1]=f[h][k].y;}}
/* component h of a stored field at the point T(p): offsets X=al+a+b, Y=be+b+eta, |eta|<=dw */
static T pull(const float*d,double al,double be){C f[10];double sz=0;double GX=fabs(al)+g[1]+g[2]+1e-15,GY=fabs(be)+g[2]+dw+1e-15,G[10]={1,GX,GY,g[3],GX*GX,GX*GY,GX*g[3],GY*GY,GY*g[3],g[9]};
  for(int k=0;k<10;k++){f[k]=(C){d[2*k],d[2*k+1]};sz+=ab(f[k])*G[k];}T z;
#define L2(p,c1,q,c2) ad(sc(c1,p),sc(c2,q))
  z.c[0]=ad(ad(ad(f[0],L2(f[1],al,f[2],be)),L2(f[4],al*al,f[5],al*be)),sc(be*be,f[7]));z.c[1]=ad(f[1],L2(f[4],2*al,f[5],be));z.c[2]=ad(ad(f[2],L2(f[5],al,f[7],2*be)),z.c[1]);z.c[3]=ad(f[3],L2(f[6],al,f[8],be));
  z.c[4]=f[4];z.c[5]=L2(f[4],2,f[5],1);z.c[6]=f[6];z.c[7]=ad(ad(f[4],f[5]),f[7]);z.c[8]=ad(f[6],f[8]);z.c[9]=f[9];
  z.r=(dw+4e-16*(fabs(al)+fabs(be)+2))*(ab(f[1])+ab(f[2])+GX*(2*ab(f[4])+ab(f[5]))+GY*(2*ab(f[7])+ab(f[5]))+g[3]*(ab(f[8])+ab(f[6])))*(1+1e-9)+4*U*sz;siz(&z);return z;}
static T jetT(const float*d){T z;for(int k=0;k<10;k++)z.c[k]=(C){d[2*k],d[2*k+1]};z.r=0;siz(&z);return z;}
typedef struct{double l,q[10],e;}LG; /* log|p| = l + Re sum q_k monomial +- e */
static LG lg(const T*p){LG o;C u[10];double n1=0,n2=0,m=p->m0,r=p->r/m;for(int k=1;k<10;k++)u[k]=dv(p->c[k],p->c[0]);n1=p->n1/m;n2=p->n2/m;o.l=log(m);o.q[0]=0;for(int k=1;k<4;k++)o.q[k]=u[k].x;
  for(int k=4;k<10;k++){C y=mu(u[I[k]],u[J[k]]);o.q[k]=u[k].x-(I[k]==J[k]?.5:1)*y.x;}
  double z=(n1+n2+r)*(1+1e-12);o.e=z<.95?(r*(1+z)+n1*n2+n2*n2/2+z*z*z/(3*(1-z))+r*r+1e-12)*(1+1e-9):1e12;return o;} /* log(1+u)=u-u^2/2+R3; u=lin+quad+ball */
static double peak(void){struct rusage r;getrusage(RUSAGE_SELF,&r);
#ifdef __APPLE__
  return r.ru_maxrss/1e6;
#else
  return r.ru_maxrss/1e3;
#endif
}
static void setg(double A,double B){g[0]=1;g[1]=A;g[2]=B;g[3]=De;for(int k=4;k<10;k++)g[k]=g[I[k]]*g[J[k]];}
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
int main(int n_,char**v_){if(n_<14){fprintf(stderr,"arguments\n");return 2;}modeL=v_[1][0]=='L';lam=atof(v_[2]);E=atof(v_[3]);s=atof(v_[4]);int NX=atoi(v_[5]),NY=atoi(v_[6]);De=atof(v_[7])+1e-12;double doth=atof(v_[8]);dw=atof(v_[9])+1e-12;P=atoi(v_[10]);w=atof(v_[11]);
  double TH=atof(v_[12]),TL=atof(v_[13]),eta=n_>14?atof(v_[14]):0,MB=getenv("MB")?atof(getenv("MB")):280;ep=exp(s);em=exp(-s);long NB=(long)NX*NY,N=0;double hx=1./NX,hy=1./NY;extra=(modeL?doth:(ep+em)*doth)+1e-13;
  int*st=malloc((NB+1)*4);unsigned char*M=malloc(NB);float tmp[80];int mx=1;
  for(long n=0;n<NB;n++){double x=(n%NX+.5)*hx,y=(n/NX+.5)*hy;jet(x,y,0,tmp);jet(x,y,1,tmp+40);setg(hx/2,hy/2);T c1=jetT(tmp),c2=jetT(tmp+20),t1=jetT(tmp+40),t2=jetT(tmp+60),q=wedge(&c1,&c2,&t1,&t2);double mi=9;
    for(int i=-2;i<=2;i++)for(int j=-2;j<=2;j++)for(int k=-1;k<=1;k++){double v[3]={i*hx/4,j*hy/4,k*De};C z=q.c[0];for(int l=1;l<4;l++)z=ad(z,sc(v[l-1],q.c[l]));for(int l=4;l<10;l++)z=ad(z,sc(v[I[l]-1]*v[J[l]-1],q.c[l]));double u=ab(z);if(u<mi)mi=u;}
    double li=g[1]*(ab(c1.c[1])+ab(c2.c[1])+ab(t1.c[1])+ab(t2.c[1]))+g[2]*(ab(c1.c[2])+ab(c2.c[2])+ab(t1.c[2])+ab(t2.c[2]));
    int m=(int)ceil(fmin(99,fmax(TH/(mi+1e-9),TL>0?li/(TL*(mi+1e-9)):0)));if(m<1)m=1;if(m>16)m=16;if(m>mx)mx=m;st[n]=(int)N;M[n]=m;N+=m*m;}
  st[NB]=(int)N;if(N*328./1e6>MB){printf("RESULT8 memory: %ld subcells FAIL\n",N);return 8;}
  float*D=malloc(N*320);double*r=malloc(N*8);if(!D||!r)return 9;
  for(long n=0;n<NB;n++){int m=M[n];for(int v=0;v<m;v++)for(int u=0;u<m;u++){double x=(n%NX+(u+.5)/m)*hx,y=(n/NX+(v+.5)/m)*hy;float*d=D+80*(st[n]+(long)v*m+u);jet(x,y,0,d);jet(x,y,1,d+40);r[st[n]+(long)v*m+u]=1e-5;}}
  if(eta>0){float*gf=malloc(NB*4);gfield(gf,NX,NY,hx,hy,eta);for(long n=0;n<NB;n++){double o[3];gjet(gf,NX,NY,n,hx,hy,o);int m=M[n];for(int v=0;v<m;v++)for(int u=0;u<m;u++){
      float*d=D+80*(st[n]+(long)v*m+u)+40;double z=exp(o[0]+o[1]*((u+.5)/m-.5)*hx+o[2]*((v+.5)/m-.5)*hy),p=o[1],q=o[2];for(int h=0;h<2;h++)for(int y=0;y<2;y++){float*f=d+20*h+y;double f0=f[0],f1=f[2],f2=f[4],f3=f[6];
        f[0]=z*f0;f[2]=z*(f1+p*f0);f[4]=z*(f2+q*f0);f[6]=z*f3;f[8]=z*(f[8]+p*f1+p*p/2*f0);f[10]=z*(f[10]+p*f2+q*f1+p*q*f0);f[12]=z*(f[12]+p*f3);f[14]=z*(f[14]+q*f2+q*q/2*f0);f[16]=z*(f[16]+q*f3);f[18]=z*f[18];}}}free(gf);}
  int*ord=malloc(NY*4);char*sn=calloc(NY,1);{int k=NY/3,sh=(int)floor(w*NY+.5)%NY;for(int q=0;q<NY;q++){while(sn[k])k=(k+1)%NY;ord[q]=k;sn[k]=1;k=(k+sh)%NY;}}
  long ch=0,bad=0;int it;double lw=0,uw=0,sl=0,s2=0,mden=0,mang=0,rmax=0;
  for(it=0;it<300;it++){ch=bad=0;lw=uw=sl=s2=0;rmax=0;mden=mang=1e9;
    for(int kq=0;kq<NY;kq++){int k=ord[kq];for(int i=0;i<NX;i++){long n=(long)k*NX+i;int m=M[n];double A=hx/2/m*(1+1e-12),B=hy/2/m*(1+1e-12),wt=1./((double)m*m);setg(A,B);
      double lm=lam+(modeL?De:doth),qv=lm*(ep+em)*TP*TP*TP*A*A*A/6*(1+1e-9)+(modeL?De*(ep+em)*TP*TP*A*A/2*(1+1e-9):0)+extra;
      for(int v=0;v<m;v++)for(int u=0;u<m;u++){long id=st[n]+(long)v*m+u;double t=r[id],xc=(i+(u+.5)/m)*hx,yc=(k+(v+.5)/m)*hy;if(t>rmax)rmax=t;
        C Z[3];pot(xc,Z);T Vt;for(int l=0;l<10;l++)Vt.c[l]=(C){0,0};Vt.c[0]=sc(lam,Z[0]);Vt.c[0].x-=E;Vt.c[1]=sc(lam,Z[1]);Vt.c[4]=sc(lam,Z[2]);if(modeL){Vt.c[3]=Z[0];Vt.c[6]=Z[1];}else Vt.c[3]=(C){-1,0};Vt.r=qv;siz(&Vt);Vt.r+=8*U*(tot(&Vt)+fabs(E)+lam*(ep+em));
        T w1[2],w2[2];for(int h=0;h<2;h++){T f1=jetT(D+80*id+40*h),f2=jetT(D+80*id+40*h+20),one;for(int l=0;l<10;l++)one.c[l]=(C){l==0,0};one.r=0;siz(&one);w1[h]=wedge(&Vt,&f2,&one,&f1);w2[h]=f1;} /* V f1 - f2*1 */
        double Xl=(xc+yc-A-B)*NX-1e-7,Xh=(xc+yc+A+B)*NX+1e-7,Yl=(yc+w-B-dw)*NY-1e-7,Yh=(yc+w+B+dw)*NY+1e-7,H=1e18,HU=-1e18,var=0,rf[10];int first=1;
        for(int kk=(int)floor(Yl);kk<=(int)floor(Yh);kk++)for(int ii=(int)floor(Xl);ii<=(int)floor(Xh);ii++){long nb=(long)(kk%NY)*NX+ii%NX;int mm=M[nb],u0=(int)floor((Xl-ii)*mm-1e-6),u1=(int)floor((Xh-ii)*mm+1e-6),v0=(int)floor((Yl-kk)*mm-1e-6),v1=(int)floor((Yh-kk)*mm+1e-6);
          if(u0<0)u0=0;if(v0<0)v0=0;if(u1>mm-1)u1=mm-1;if(v1>mm-1)v1=mm-1;
          for(int vv=v0;vv<=v1;vv++)for(int uu=u0;uu<=u1;uu++){long jd=st[nb]+(long)vv*mm+uu;double al=xc+yc-(ii+(uu+.5)/mm)*hx,be=yc+w-(kk+(vv+.5)/mm)*hy;const float*q=D+80*jd;
            T c1=pull(q,al,be),c2=pull(q+20,al,be),t1=pull(q+40,al,be),t2=pull(q+60,al,be),ct=wedge(&w1[0],&w2[0],&t1,&t2),tt=wedge(&w1[1],&w2[1],&t1,&t2),cc=wedge(&c1,&c2,&w1[0],&w2[0]),tc=wedge(&c1,&c2,&w1[1],&w2[1]),an=wedge(&c1,&c2,&t1,&t2);
            double lc=lo(&ct),tu=t*up(&tt)*(1+U),den=lc-tu,la=lo(&an);if(den<mden)mden=den;if(la<mang)mang=la;if(!(den>1e-3)||!(la>1e-3)){bad++;continue;}
            LG p=lg(&ct),a=lg(&an),b=lg(&tc);double dv_=0;for(int l=1;l<10;l++)dv_+=fabs(b.q[l]-p.q[l])*g[l]; /* the quotient |c'^At|/|Ac^t'| through its logarithm: common gradients cancel */
            double R=(up(&cc)/lc+t*exp(b.l-p.l+b.e+p.e+dv_)*(1+1e-12))/(1-tu/lc)*(1+1e-12);if(!(R<1e9)){bad++;continue;}if(R>r[jd]){ch++;r[jd]=R*1.001+1e-4;}
            double q1=tu/lc*(1+1e-12),h=p.l-a.l-p.e-a.e+log1p(-q1)-1e-12,hu=p.l-a.l+p.e+a.e+log1p(q1)+1e-12,vr=0;if(first)for(int l=1;l<10;l++)rf[l]=p.q[l]-a.q[l];first=0;
            for(int l=1;l<10;l++)vr+=fabs(p.q[l]-a.q[l]-rf[l])*g[l];if(vr>var)var=vr;if(h<H)H=h;if(hu>HU)HU=hu;}}
        if(first||bad)continue;double me=rf[4]*A*A/3+rf[7]*B*B/3;lw+=wt*(H-var+me-1e-11);uw+=wt*(HU+var+me+1e-11);sl+=wt*rf[3];s2+=wt*rf[9];}}}
    if(getenv("V"))printf("it %d sub %ld changed %ld bad %ld rmax %.3g den %.4f ang %.4f lower %.6f upper %.6f\n",it,N,ch,bad,rmax,mden,mang,lw/NB,uw/NB);
    if(ch==0||(it>0&&bad>0)||bad>N/20||rmax>1e5||peak()>MB)break;}
  int ok=bad==0&&ch==0&&it<300&&peak()<=MB;double q2=fabs(s2/NB)*De*De+1e-8;
  printf("RESULT8 %c lam=%.12g E=%.12g +-%.12g other+-%.3g w=%.12g+-%.3g s=%.12g mesh %dx%d m<=%d sub %ld: %s lower %.7f slope %.7f upper %.7f | den %.4f ang %.4f rmax %.3f its %d peak %.0f MB\n",
    v_[1][0],lam,E,De-1e-12,doth,w,dw-1e-12,s,NX,NY,mx,N,ok?"PASS":"FAIL",ok?lw/NB-q2:-99.,ok?sl/NB:0.,ok?uw/NB+q2:99.,mden,mang,rmax,it+1,peak());return ok?0:1;}
