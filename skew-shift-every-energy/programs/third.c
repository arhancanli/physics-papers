/* THIRD PROGRAM (31 Dec 2026), written from Lemma A and Lemma B alone. Interval arithmetic, no hand-made wedge formula, no Taylor remainder:
   every wedge is a quintuple (value at the centre, value on the box, three partial derivatives on the box), all intervals; products by the product rule.
   Outward rounding: every operation moves both ends by 2.3e-16*|end|+1e-300 (more than half a unit in the last place). cos, sin, exp are interval Taylor series; of the library sqrt (pad 1e-15), log (1e-14), log1p (1e-13) and exp of a double in one quotient (1e-12) are trusted.
   Uniform mesh NX x NY, NY = q NX, half-open cells, image cells in x by exact integers. Fields: affine, slopes by secants, orbits of P sites, any data allowed.
   usage: ref3 lam dlam E De w dw s NX NY P eta     (eta > 0: t multiplied by G; E=0 and De=0: half torus by x -> x+1/2)   ref3 F lam E w s N : floating-point exponent */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <sys/resource.h>
typedef struct{double l,h;}I; typedef struct{I x,y;}Z; typedef struct{Z o,v,d[3];}G; typedef struct{double x,y;}C;
#define EP 2.3e-16
static inline I ou(double l,double h){return (I){l-fabs(l)*EP-1e-300,h+fabs(h)*EP+1e-300};}
static inline I pt(double a){return (I){a,a};} static inline I ia(I a,I b){return ou(a.l+b.l,a.h+b.h);} static inline I is(I a,I b){return ou(a.l-b.h,a.h-b.l);}
static inline I im(I a,I b){double p=a.l*b.l,q=a.l*b.h,r=a.h*b.l,s=a.h*b.h,l=p<q?p:q,m=r<s?r:s,h=p>q?p:q,n=r>s?r:s;return ou(l<m?l:m,h>n?h:n);}
static inline I idv(I a,double k){return ou(a.l/k,a.h/k);} /* k>0 exact */ static inline I cap(I a,I b){I r={a.l>b.l?a.l:b.l,a.h<b.h?a.h:b.h};return r;}
static inline double mg(I a){double p=fabs(a.l),q=fabs(a.h);return p>q?p:q;} static inline double mi(I a){return a.l>0?a.l:a.h<0?-a.h:0;}
static inline Z za(Z a,Z b){return (Z){ia(a.x,b.x),ia(a.y,b.y)};} static inline Z zs(Z a,Z b){return (Z){is(a.x,b.x),is(a.y,b.y)};}
static inline Z zm(Z a,Z b){return (Z){is(im(a.x,b.x),im(a.y,b.y)),ia(im(a.x,b.y),im(a.y,b.x))};} static inline Z zr(I k,Z a){return (Z){im(k,a.x),im(k,a.y)};}
static inline double up(Z a){double p=mg(a.x),q=mg(a.y);return sqrt(p*p+q*q)*(1+1e-15);} static inline double lo(Z a){double p=mi(a.x),q=mi(a.y);return sqrt(p*p+q*q)*(1-1e-15);}
static I bx[3]; /* [-A,A], [-B,B], [-De,De] */ static int nd=3;
static inline G fin(G g){Z t=g.o;for(int k=0;k<nd;k++)t=za(t,zr(bx[k],g.d[k]));g.v.x=cap(g.v.x,t.x);g.v.y=cap(g.v.y,t.y);return g;}
static inline G gm(const G*a,const G*b){G r;r.o=zm(a->o,b->o);r.v=zm(a->v,b->v);for(int k=0;k<nd;k++)r.d[k]=za(zm(a->d[k],b->v),zm(a->v,b->d[k]));return r;}
static inline G gs(G a,G b){a.o=zs(a.o,b.o);a.v=zs(a.v,b.v);for(int k=0;k<nd;k++)a.d[k]=zs(a.d[k],b.d[k]);return a;}
static inline G wd(const G*p1,const G*p2,const G*q1,const G*q2){return fin(gs(gm(p1,q2),gm(p2,q1)));}
/* log|g| = L0 + sum D_k * offset; returns 0 when the box value may vanish */
static int lg(const G*g,I*L0,I*D){double a=lo(g->v),A=up(g->v),c=lo(g->o),C_=up(g->o);if(!(a>1e-12)||!(c>1e-12))return 0;*L0=(I){log(c)-1e-14*(1+fabs(log(c))),log(C_)+1e-14*(1+fabs(log(C_)))};
  I n={1/(A*A)*(1-1e-15),1/(a*a)*(1+1e-15)};for(int k=0;k<nd;k++)D[k]=im(n,ia(im(g->d[k].x,g->v.x),im(g->d[k].y,g->v.y)));return 1;}
/* interval Taylor series; |t| <= 3.2 */
static const I PI2={6.28318530717958623,6.28318530717958712};
static void cs(I t,I*c,I*s){I t2=im(t,t),a=pt(1),b=t,C1=a,S1=b;for(int k=1;k<30;k++){a=im(a,t2);a=idv(a,(2.*k-1)*(2.*k));a=(I){-a.h,-a.l};b=im(b,t2);b=idv(b,(2.*k)*(2.*k+1));b=(I){-b.h,-b.l};C1=ia(C1,a);S1=ia(S1,b);}*c=ia(C1,(I){-1e-20,1e-20});*s=ia(S1,(I){-1e-20,1e-20});}
static I ex(I t){I a=pt(1),r=a;for(int k=1;k<40;k++){a=idv(im(a,t),k);r=ia(r,a);}return ia(r,(I){-1e-20,1e-20});}
static double lam,E,w,s,epf,emf;static int P;
#define V_(x) double c_=cos(6.283185307179586*(x)),q_=sin(6.283185307179586*(x)),vr=lam*c_*(epf+emf)-Ev,vi=lam*q_*(emf-epf)
static void nrm(C*a,C*b,double*n){*n=sqrt(a->x*a->x+a->y*a->y+b->x*b->x+b->y*b->y);a->x/=*n;a->y/=*n;b->x/=*n;b->y/=*n;}
static double site(double x,double y,int j){return x+fmod(j*y,1.)+fmod(.5*j*(j-1.)*w,1.);}
static double dirs(double x,double y,double Ev,double eta,C*c,C*t){static double lc[2000],lt[2000];int J=eta>0?P:0;double n;C a={.8,.1},b={-.3,.5};
  for(int j=-(J+P);j<0;j++){V_(site(x,y,j));C z={vr*a.x-vi*a.y-b.x,vr*a.y+vi*a.x-b.y};b=a;a=z;nrm(&a,&b,&n);if(-j<=J)lc[-j]=log(n);}c[0]=a;c[1]=b;
  a=(C){.2,-.4};b=(C){.7,.3};for(int j=P;j>=-J;j--){V_(site(x,y,j));C z={-a.x+vr*b.x-vi*b.y,-a.y+vr*b.y+vi*b.x};a=b;b=z;nrm(&a,&b,&n);if(j<0)lt[-j]=-log(n);if(j==0){t[0]=a;t[1]=b;}}
  if(!(eta>0))return 1;double S=1,l=0;for(int i=1;i<=J;i++){l+=lt[i]-lc[i]+eta;if(l<-40)break;S+=exp(l);}return S;}
static void gauge(const C*f0,C*f,double g){C d={0,0};for(int h=0;h<2;h++){d.x+=f0[h].x*f[h].x+f0[h].y*f[h].y;d.y+=f0[h].x*f[h].y-f0[h].y*f[h].x;}double n=d.x*d.x+d.y*d.y;for(int h=0;h<2;h++){C z=f[h];f[h].x=g*(z.x*d.x+z.y*d.y)/n;f[h].y=g*(z.y*d.x-z.x*d.y)/n;}}
static double peak(void){struct rusage r;getrusage(RUSAGE_SELF,&r);return r.ru_maxrss/1e6;}
static inline Z fz(const float*u,int sg){return (Z){pt(sg*(double)u[0]),pt(sg*(double)u[1])};}
int main(int n_,char**v){if(v[1][0]=='F'){lam=atof(v[2]);double Ev=atof(v[3]);w=atof(v[4]);s=atof(v[5]);long N=atol(v[6]);epf=exp(s);emf=exp(-s);double T=0,T2=0;int K=16;for(int q=0;q<K;q++){double x=fmod(.123+.618033988*q,1.),y=fmod(.377+.7548776662*q,1.),n,S=0;C a={1,0},b={0,0};for(long i=0;i<N+500;i++){V_(x);C z={vr*a.x-vi*a.y-b.x,vr*a.y+vi*a.x-b.y};b=a;a=z;nrm(&a,&b,&n);if(i>=500)S+=log(n);x+=y;if(x>=1)x-=1;y+=w;if(y>=1)y-=1;}S/=N;T+=S;T2+=S*S;}
    T/=K;printf("FLOAT lam=%s E=%s w=%s s=%s L=%.6f +- %.6f\n",v[2],v[3],v[4],v[5],T,sqrt((T2/K-T*T)/K));return 0;}
  lam=atof(v[1]);double dl=atof(v[2]);E=atof(v[3]);double De=atof(v[4]);w=atof(v[5]);double dw=atof(v[6]);s=atof(v[7]);int NX=atoi(v[8]),NY=atoi(v[9]);P=atoi(v[10]);double eta=atof(v[11]);if(NY%NX)return 2;int q=NY/NX;
  int half=(E==0&&De==0&&NX%2==0),MX=half?NX/2:NX;nd=De>0?3:2;int S=nd==3?16:12,ST=2*S;long N=(long)MX*NY;double nx2=2.*NX,ny2=2.*NY;epf=exp(s);emf=exp(-s);
  I si=ou(s,s),ep=ex(si),em=ex((I){-si.h,-si.l}),ch=ia(ep,em),sh=is(em,ep),li=ou(lam-dl,lam+dl),wi=ou(w-dw,w+dw),A=ou(1/nx2,1/nx2),B=ou(1/ny2,1/ny2);double Ah=A.h,Bh=B.h,Dh=De*(1+1e-15);bx[0]=(I){-Ah,Ah};bx[1]=(I){-Bh,Bh};bx[2]=(I){-Dh,Dh};
  G*VV=malloc(MX*sizeof(G));for(int i=0;i<MX;i++){int m=2*i+1;if(m>NX)m-=2*NX;I th=im(PI2,ou(m/nx2,m/nx2)),c,z;cs(th,&c,&z);I d=im(PI2,bx[0]),d2=im(d,d);d2=(I){-mg(d2)/2*(1+1e-15),mg(d2)/2*(1+1e-15)};I cb=ia(is(c,im(z,d)),d2),zb=ia(ia(z,im(c,d)),d2);G g;memset(&g,0,sizeof g);
    g.o.x=is(im(li,im(c,ch)),ou(E,E));g.o.y=im(li,im(z,sh));g.d[0].x=im(li,im((I){-PI2.h,-PI2.l},im(zb,ch)));g.d[0].y=im(li,im(PI2,im(cb,sh)));g.d[2].x=pt(-1);g.v.x=g.v.y=(I){-1e300,1e300};VV[i]=fin(g);}
  float*D=malloc(N*ST*4),*r=malloc(N*4);if(!D||!r)return 9;
  for(long n=0;n<N;n++){double x=(2*(n%MX)+1)/nx2,y=(2*(n/MX)+1)/ny2,st[3]={.6/nx2,.6/ny2,.6*De};C f[2][2],g[2][2];double G0=dirs(x,y,E,eta,f[0],f[1]);float*u=D+n*ST;for(int h=0;h<2;h++){double k=h?G0:1;u[S*h]=k*f[h][0].x;u[S*h+1]=k*f[h][0].y;u[S*h+2]=k*f[h][1].x;u[S*h+3]=k*f[h][1].y;}
    for(int k=0;k<nd;k++){C p[2][2][2];for(int z=0;z<2;z++){double e=z?st[k]:-st[k];double G1=dirs(x+(k==0)*e,y+(k==1)*e,E+(k==2)*e,eta,g[0],g[1]);for(int h=0;h<2;h++){gauge(f[h],g[h],h?G1:1);p[z][h][0]=g[h][0];p[z][h][1]=g[h][1];}}
      for(int h=0;h<2;h++)for(int j=0;j<2;j++){u[S*h+4*(k+1)+2*j]=(p[1][h][j].x-p[0][h][j].x)/(2*st[k]);u[S*h+4*(k+1)+2*j+1]=(p[1][h][j].y-p[0][h][j].y)/(2*st[k]);}}
    r[n]=1e-6f;}
  fprintf(stderr,"fields done peak %.0f MB\n",peak());
  int*ord=malloc(NY*4);char*sn=calloc(NY,1);{int k=NY/7,shf=(int)floor(w*NY+.5)%NY;for(int z=0;z<NY;z++){while(sn[k])k=(k+1)%NY;ord[z]=k;sn[k]=1;k=(k+shf)%NY;}}
  long chg=0,bad=0,pairs=0;int it;double SL=0,SU=0,SE=0,RE=0,mden=0,mang=0,rmax=0;
  for(it=0;it<600;it++){chg=bad=pairs=0;SL=SU=SE=RE=0;mden=mang=1e9;rmax=0;
    for(int z=0;z<NY;z++){int k=ord[z];I yl=ia(pt(k),im(wi,pt(NY)));int k0=(int)floor(yl.l),k1=(int)floor(yl.h+1+1e-12);for(int i=0;i<MX;i++){long n=(long)k*MX+i;double t=r[n];if(t>rmax)rmax=t;const float*u=D+n*ST;
      G F[2][2],Y[2][2];for(int h=0;h<2;h++)for(int j=0;j<2;j++){G g;g.o=fz(u+S*h+2*j,1);for(int d=0;d<nd;d++)g.d[d]=fz(u+S*h+4*(d+1)+2*j,1);g.v.x=g.v.y=(I){-1e300,1e300};F[h][j]=fin(g);}
      for(int h=0;h<2;h++){Y[h][0]=fin(gs(gm(&VV[i],&F[h][0]),F[h][1]));Y[h][1]=F[h][0];}
      double L=1e300,U=-1e300;I H[3];int first=1;long m0=(long)i*q+k;
      for(long i1=m0/q;i1<=(m0+q)/q;i1++)for(int kk=k0;kk<=k1;kk++){int ix=i1%NX,fl=1;if(ix>=MX){ix-=MX;fl=-1;}long jd=(long)(kk%NY)*MX+ix;const float*o=D+jd*ST;pairs++;
        double an_=(double)((2L*i+1)*q+2L*k+1-(2*i1+1)*q),bn=2.*(k-kk);I al=ou(an_/ny2,an_/ny2),be=ia(ou(bn/ny2,bn/ny2),wi);
        G X[2][2];for(int h=0;h<2;h++)for(int j=0;j<2;j++){int sg=j?fl:1;Z p0=fz(o+S*h+2*j,sg),pa=fz(o+S*h+4+2*j,sg),pb=fz(o+S*h+8+2*j,sg);G g;g.o=za(p0,za(zr(al,pa),zr(be,pb)));g.d[0]=pa;g.d[1]=za(pa,pb);if(nd==3)g.d[2]=fz(o+S*h+12+2*j,sg);g.v.x=g.v.y=(I){-1e300,1e300};X[h][j]=fin(g);}
        G ct=wd(&Y[0][0],&Y[0][1],&X[1][0],&X[1][1]),tt=wd(&Y[1][0],&Y[1][1],&X[1][0],&X[1][1]),cc=wd(&X[0][0],&X[0][1],&Y[0][0],&Y[0][1]),tc=wd(&X[0][0],&X[0][1],&Y[1][0],&Y[1][1]),an=wd(&X[0][0],&X[0][1],&X[1][0],&X[1][1]);
        double lc=lo(ct.v),qq=t*up(tt.v)/lc*(1+1e-14),la=lo(an.v);if(lc*(1-qq)<mden)mden=lc*(1-qq);if(la<mang)mang=la;I l1,l2,l3,d1[3],d2[3],d3[3];if(!(lc>0)||!(qq<.999)||!lg(&ct,&l1,d1)||!lg(&an,&l2,d2)){bad++;continue;}
        double Q=up(tc.v)/lc*(1+1e-14);if(lg(&tc,&l3,d3)){double e=l3.h-l1.l;for(int d=0;d<nd;d++)e+=mg(is(d3[d],d1[d]))*bx[d].h;e=exp(e)*(1+1e-12);if(e<Q)Q=e;}
        double R=(up(cc.v)/lc+t*Q)/(1-qq)*(1+1e-13);if(!(R<1e7)){bad++;continue;}if(R>r[jd]){chg++;r[jd]=(float)(R*(1+(eta>0?.001:.01))+(eta>0?5e-5:2e-5));}
        double a=l1.l-l2.h+log1p(-qq)-1e-13,b=l1.h-l2.l+log1p(qq)+1e-13;if(a<L)L=a;if(b>U)U=b;for(int d=0;d<nd;d++){I x=is(d1[d],d2[d]);if(first)H[d]=x;else{if(x.l<H[d].l)H[d].l=x.l;if(x.h>H[d].h)H[d].h=x.h;}}first=0;}
      if(first){bad++;continue;}double ls=0;for(int d=0;d<2;d++)ls+=(H[d].h-H[d].l)/2*bx[d].h/2*(1+1e-13);double me=0,re=0;if(nd==3){me=(H[2].h+H[2].l)/2;re=(H[2].h-H[2].l)/2*(1+1e-13)+1e-15*fabs(me);}SL+=L-ls;SU+=U+ls;SE+=me;RE+=re;}}
    if(getenv("VB"))fprintf(stderr,"it %d changed %ld bad %ld rmax %.4g den %.4f ang %.4f\n",it,chg,bad,rmax,mden,mang);
    if((chg==0&&bad==0)||(it>0&&bad>0)||bad>N/20||peak()>280)break;}
  int okk=chg==0&&bad==0;double eN=1e-9;
  printf("REF3 lam=%s+-%s E=%s+-%s w=%s+-%s s=%s %dx%d%s pairs %ld its %d: %s lower %.10f slope %.7f upper %.10f | den %.4f ang %.4f rmax %.4g peak %.0f MB\n",v[1],v[2],v[3],v[4],v[5],v[6],v[7],NX,NY,half?" half":"",pairs,it+1,okk?"PASS":"FAIL",okk?SL/N-RE/N*Dh-eN:-99.,okk?SE/N:0.,okk?SU/N+RE/N*Dh+eN:99.,mden,mang,rmax,peak());return okk?0:1;}
