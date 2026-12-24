// Program A for the window inequality (W): numerical witnesses, then verification in interval arithmetic.
// part A: all gap vectors outside the cube |d-1|_inf<=sg0 ; part B: inside the cube (scaled problem, explicit cubic remainder).
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
#include <cstring>
#include <ctime>
typedef double D_;
typedef double D;
using std::vector;
struct I{D l,u;I(D x=0):l(x),u(x){}I(D a,D b):l(a),u(b){}};
typedef double D;
static inline D dn(D x){return std::nextafter(x,-INFINITY);} static inline D up(D x){return std::nextafter(x,INFINITY);}
I operator+(I a,I b){return I(dn(a.l+b.l),up(a.u+b.u));} I operator-(I a,I b){return I(dn(a.l-b.u),up(a.u-b.l));} I operator-(I a){return I(-a.u,-a.l);}
I operator*(I a,I b){D p=a.l*b.l,q=a.l*b.u,r=a.u*b.l,s=a.u*b.u;return I(dn(std::min(std::min(p,q),std::min(r,s))),up(std::max(std::max(p,q),std::max(r,s))));}
I operator/(I a,I b){if(b.l<=0&&b.u>=0)return I(-INFINITY,INFINITY);return a*I(dn(1/b.u),up(1/b.l));}
I sqr(I a){if(a.l>=0)return I(dn(a.l*a.l),up(a.u*a.u));if(a.u<=0)return I(dn(a.u*a.u),up(a.l*a.l));return I(0,up(std::max(a.l*a.l,a.u*a.u)));}
I isqrt(I a){return I(std::max(0.,dn(std::sqrt(std::max(a.l,0.)))),up(std::sqrt(a.u)));}
typedef std::vector<std::vector<I>> MI;
bool psd(MI A){int n=A.size();for(int k=0;k<n;k++){int b=k;for(int i=k;i<n;i++)if(A[i][i].l>A[b][b].l)b=i;if(b!=k){for(int j=0;j<n;j++)std::swap(A[k][j],A[b][j]);for(int j=0;j<n;j++)std::swap(A[j][k],A[j][b]);}if(!(A[k][k].l>0))return false;for(int i=k+1;i<n;i++){I f=A[i][k]/A[k][k];for(int j=k+1;j<=i;j++){A[i][j]=A[i][j]-f*A[j][k];A[j][i]=A[i][j];}}}return true;} // strictly positive definite
using namespace std;
const int m=6,n=5,K=4; double C[m][m],Nm[n][n],T1[n][8],T2[n-1][3]; double cF=.0045,cB=.045,U=2,t0,kap;
double h(double s){return s<U?s*s:2*U*s-U*U;} double dh(double s){return s<U?2*s:2*U;}
void eig(double A0[m][m],double ev[m],double V[m][m]=0){double A[m][m];memcpy(A,A0,sizeof A);if(V)for(int i=0;i<m;i++)for(int j=0;j<m;j++)V[i][j]=i==j;for(int sw=0;sw<30;sw++){double off=0;for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)off+=A[i][j]*A[i][j];if(off<1e-30)break;
  for(int p=0;p<m;p++)for(int q=p+1;q<m;q++){if(fabs(A[p][q])<1e-300)continue;double th=(A[q][q]-A[p][p])/(2*A[p][q]);double t=(th>=0?1:-1)/(fabs(th)+sqrt(th*th+1)),c=1/sqrt(t*t+1),s=t*c;
   for(int k=0;k<m;k++){double a=A[k][p],b=A[k][q];A[k][p]=c*a-s*b;A[k][q]=s*a+c*b;}for(int k=0;k<m;k++){double a=A[p][k],b=A[q][k];A[p][k]=c*a-s*b;A[q][k]=s*a+c*b;}if(V)for(int k=0;k<m;k++){double a=V[k][p],b=V[k][q];V[k][p]=c*a-s*b;V[k][q]=s*a+c*b;}}}for(int i=0;i<m;i++)ev[i]=A[i][i];}
void addE(double A[m][m],int p,int q,double c,int sg){A[p][p]+=c;A[q][q]+=c;A[p][q]+=sg*c;A[q][p]+=sg*c;} // sg=-1: |r_p-r_q|^2 ; +1: |r_p+r_q|^2
double qmin(double a,double b,double lo,double hi){double v=min(a*lo+b*lo*lo,a*hi+b*hi*hi);if(b>0){double x=-a/(2*b);if(x>lo&&x<hi)v=min(v,a*x+b*x*x);}return v;}
struct Box{double d[n],h[n];float Y[m][K];};
double A[m][m];bool opB[n];double d0[n],cf[n];
double Ey(double Y[m][K],double G[m][K]){double e=0;for(int i=0;i<m;i++)for(int c=0;c<K;c++){double z=0;for(int j=0;j<m;j++)z+=A[i][j]*Y[j][c];e+=z*Y[i][c];G[i][c]=2*z;}
  for(int p=0;p<m;p++){double d=0;for(int q=p+1;q<m;q++){d+=d0[q-1];double s=0;for(int c=0;c<K;c++){double z=Y[p][c]-Y[q][c];s+=z*z;}double r2=max(d*d+s,1e-10),r=sqrt(r2);e+=C[p][q]/r;double f=-C[p][q]/(r2*r);
    if(q==p+1){if(!opB[p]){e-=kap*h(s);f-=2*kap*dh(s);}else{e-=4*kap*s;f-=8*kap;}e+=cf[p]*s;f+=2*cf[p];}for(int c=0;c<K;c++){double z=(Y[p][c]-Y[q][c])*f;G[p][c]+=z;G[q][c]-=z;}}}return e;}
void miny(double Y[m][K],int iters){const int nn=m*K;double H[nn][nn];for(int i=0;i<nn;i++)for(int j=0;j<nn;j++)H[i][j]=(i==j)*.25;double G[m][K];double e=Ey(Y,G);
  for(int it=0;it<iters;it++){double p[nn],g0[nn],gg=0,sl=0;for(int i=0;i<nn;i++)g0[i]=G[i/K][i%K];for(int i=0;i<nn;i++){p[i]=0;for(int j=0;j<nn;j++)p[i]-=H[i][j]*g0[j];gg+=g0[i]*g0[i];}for(int i=0;i<nn;i++)sl+=p[i]*g0[i];if(gg<1e-16)break;
   if(sl>=0){for(int i=0;i<nn;i++)for(int j=0;j<nn;j++)H[i][j]=(i==j)*.25;for(int i=0;i<nn;i++)p[i]=-g0[i]*.25;sl=-gg*.25;}
   double t=1,Z[m][K],G2[m][K],e2;int tr=0;for(;;){for(int i=0;i<nn;i++)Z[i/K][i%K]=Y[i/K][i%K]+t*p[i];e2=Ey(Z,G2);if(e2<=e+1e-4*t*sl||++tr>25)break;t/=2;}if(tr>25)break;
   double s[nn],y[nn],sy=0;for(int i=0;i<nn;i++){s[i]=t*p[i];y[i]=G2[i/K][i%K]-g0[i];sy+=s[i]*y[i];}memcpy(Y,Z,sizeof Z);memcpy(G,G2,sizeof G2);e=e2;
   if(sy>1e-20){double Hy[nn],yHy=0;for(int i=0;i<nn;i++){Hy[i]=0;for(int j=0;j<nn;j++)Hy[i]+=H[i][j]*y[j];yHy+=y[i]*Hy[i];}for(int i=0;i<nn;i++)for(int j=0;j<nn;j++)H[i][j]+=(1+yHy/sy)*s[i]*s[j]/sy-(Hy[i]*s[j]+s[i]*Hy[j])/sy;}}}

// ===== verification part: interval arithmetic =====
static I DEC(const char*s){double v=strtod(s,0);return v==0?I(0):I(dn(v),up(v));}
I IC[m][m],IN[n][n],IT[n][8],IT2[n-1][3],IcF,IcB,It0,Ikap,IA0[m][m],INN[m][m];
static I hull(I a,I b){return I(min(a.l,b.l),max(a.u,b.u));} static double mag(I a){return max(fabs(a.l),fabs(a.u));} static I ipow(I a,int k){I r(1);for(int i=0;i<k;i++)r=r*a;return r;}
static bool lmi(I B[m][m],double M[m][m]){MI A(m,std::vector<I>(m));for(int i=0;i<m;i++)for(int j=0;j<m;j++)A[i][j]=B[i][j];for(int p=0;p<m;p++)for(int q=p+1;q<m;q++){I z(M[p][q]);A[p][p]=A[p][p]-z;A[q][q]=A[q][q]-z;A[p][q]=A[p][q]+z;A[q][p]=A[q][p]+z;}return psd(A);}
static I rcube(I m0,I c){ // enclosure of (c/(2m))^(1/3)
  I t=c/(I(2)*m0);double a=cbrt(t.l),b=cbrt(t.u);a*=1-1e-14;b*=1+1e-14;while(ipow(I(a),3).u>t.l)a*=1-1e-13;while(ipow(I(b),3).l<t.u)b*=1+1e-13;return I(a,b);}
double U1=2;
int why=0;
bool vbox(const double*d,const double*h0,double mu[m][m],double&low){ // lower bound of P' on the box, constants mu
  if(!lmi(IA0,mu))return (why=1,false);I V(0),G[n],loss(0);for(int k=0;k<n;k++)G[k]=I(0);double LB[n];
  for(int p=0;p<m;p++)for(int q=p+1;q<m;q++){int j=q-p;I c=IC[p][q],D(0),hh(0);for(int k=p;k<q;k++){D=D+I(d[k]);hh=hh+I(h0[k]);}I M(mu[p][q]);
    if(j>1){if(!(M.l>0))return (why=2,false);I r=rcube(M,c);I val,g;I a1=c*I(1.5)/r-M*sqr(D),g1=-(I(2)*M*D),a2,g2;bool canD=D.u>=r.l;if(canD){if(!(D.l>0))return (why=3,false);a2=c/D;g2=-(c/sqr(D));}
        if(!canD){val=a1;g=g1;}else if(D.l>=r.u){val=a2;g=g2;}else{val=hull(a1,a2);g=hull(g1,g2);}V=V+val;for(int k=p;k<q;k++)G[k]=G[k]+g;loss=loss+M*sqr(hh);}
    else{I lo=I(d[p])-I(h0[p]),hi=I(d[p])+I(h0[p]);lo.l=max(lo.l,0.);bool L=d[p]<1;I t5=L?IT[p][4]:I(0),t6=L?IT[p][5]:I(0),e=L?I(1)-D:I(0),E=L?I(max(0.,(I(1)-hi).l),(I(1)-lo).u):I(0);
      bool B;{I x=sqr(hi)+I(2);B=!((I(2)*Ikap*sqr(x)*isqrt(x)).u<=(I(.72)*c).l);}I kk=B?I(0):Ikap,off=B?I(4)*Ikap:I(0);
      I mc=M+t5*e+t6*sqr(e)-off, mb=M+t5*E+t6*sqr(E)-off; if(!((mb-I(4)*kk).l>1e-9))return (why=4,false);
      // minimiser s* at the centre: bracket [s1,s2] with slope(s1)>=mc>=slope(s2), slope(s)=c/2 (D^2+s)^(-3/2)+kk h'(s)
      auto sl=[&](double s){I r2=sqr(D)+I(s);if(!(r2.l>0))return I(1e300);I r=isqrt(r2);return I(.5)*c/(r2*r)+kk*(s<=2?I(2)*I(s):I(4));};
      double s1=0,s2=0;I S0;if(mc.l>=sl(0).u)S0=I(0);else{double a=0,b=1;while(!(sl(b).u<=mc.l)){b*=2;if(b>1e7)return (why=5,false);}double A=0,Bb=b;for(int t=0;t<70;t++){double z=(a+b)/2;I v=sl(z);if(v.l>=mc.u)a=A=z;else if(v.u<=mc.l)b=Bb=z;else{break;}}
          double z=(a+b)/2,w=max(1e-15,1e-15*z);for(int t=0;t<60;t++){double y=max(0.,z-w);if(y==0||sl(y).l>=mc.u){A=max(A,y);break;}w*=2;}w=max(1e-15,1e-15*z);for(int t=0;t<60;t++){double y=z+w;if(sl(y).u<=mc.l){Bb=min(Bb,y);break;}w*=2;}S0=I(A,Bb);}
      I r2=sqr(D)+S0;I r=isqrt(r2);if(!(r.l>0))return (why=6,false);I hs=S0.u<=2?sqr(S0):(S0.l>=2?I(4)*S0-I(4):I((S0.l*S0.l)*(1-1e-15),(4*S0.u-4)*(1+1e-15)));
      V=V+c/r+mc*S0-kk*hs;G[p]=G[p]-c*D/(r2*r)-(t5+I(2)*t6*e)*S0;
      I rh=rcube(mb-I(4)*kk,c),rl=rcube(mb,c);double Rh=rh.u,Rl=max(rl.l,lo.l);if(Rl<1e-3)return (why=8,false);I rt=I(min(Rh,isqrt(sqr(hi)+I(2)).u));I v=t5+I(2)*t6*E;double va=mag(v);I sh(max(0.,(sqr(I(Rh))-sqr(lo)).u));
      I lb=-(I(2)*I(mb.u))+I(min(0.,(I(2)*t6*sh).l))+I((I(4)*I(lo.l,hi.u)*v).l)-sqr(I(va))*ipow(I(Rh),5)/(I(.75)*c);
      if(!B){I th=I(2)*kk*ipow(rt,5)/(I(.75)*c);if(!(th.u<.98))return (why=7,false);I X=I(3)*c*sqr(hi)/ipow(I(Rl),5)+I(4)*hi*I(va)+sqr(I(va))*ipow(rt,5)/(I(.75)*c);lb=lb-th/(I(1)-th)*X;}
      LB[p]=min(lb.l,0.);}
    V=V+c*(I(-2)/I(j)+D/I(j*j));for(int k=p;k<q;k++)G[k]=G[k]+c/I(j*j);}
  for(int p=0;p<n;p++){I a1=IT[p][0]-It0,a2=IT[p][1],a3=IT[p][2],a4=IT[p][3]-It0,cu;if(d[p]<1){I e=I(1)-I(d[p]),E(max(0.,(e-I(h0[p])).l),(e+I(h0[p])).u);V=V+a1*sqr(e)+a2*ipow(e,3)+a3*ipow(e,4);G[p]=G[p]-(I(2)*a1*e+I(3)*a2*sqr(e)+I(4)*a3*ipow(e,3));
      I em=I(.5)*(I(E.l)+I(E.u)),er=I(E.u)-em; I c0=I(2)*a1+I(6)*a2*em+I(12)*a3*sqr(em),c1=I(6)*a2+I(24)*a3*em; cu=c0-I(mag(c1))*I(er.u)+I(min(0.,(I(12)*a3*sqr(er)).l));}
     else{I ff=I(d[p])-I(1),f1(max(0.,(ff-I(h0[p])).l)),f2((ff+I(h0[p])).u);V=V+a4*sqr(ff)/(I(1)+ff);G[p]=G[p]+a4*(I(1)-I(1)/sqr(I(1)+ff));cu=hull(I(2)*a4/ipow(I(1)+f1,3),I(2)*a4/ipow(I(1)+f2,3));}
     loss=loss-I(.5)*I(min(0.,dn(cu.l+LB[p])))*sqr(I(h0[p]));}
  for(int p=0;p+1<n;p++){I z=I(1)-I(.5)*(I(d[p])+I(d[p+1])),hh=I(.5)*(I(h0[p])+I(h0[p+1])),e(max(0.,z.l),max(0.,z.u)),E(max(0.,(z-hh).l),max(0.,(z+hh).u));I a1=IT2[p][0],a2=IT2[p][1];V=V+a1*sqr(e)+a2*ipow(e,3);I g=-(I(2)*a1*e+I(3)*a2*sqr(e))*I(.5);G[p]=G[p]+g;G[p+1]=G[p+1]+g;
     if(E.u>0){I cu=I(2)*a1+I(6)*a2*E;double lo=min(cu.l,0.);loss=loss-I(.5)*I(lo)*sqr(hh);}}
  I tot=V-loss;for(int k=0;k<n;k++)tot=tot-I(mag(G[k]))*I(h0[k]);low=tot.l;return low>0;}
// ---- part B: |beta|_inf = sg <= sg0, beta=sg*bh, multipliers mu=c/(2 j^3) (1+sg*om)
bool vsph(const double*b0,const double*h0,double om[m][m],double sg0,double&low){double M[m][m];I NS[m][m];for(int i=0;i<m;i++)for(int j=0;j<m;j++)NS[i][j]=INN[i][j]/I(sg0);
  MI A(m,std::vector<I>(m));for(int i=0;i<m;i++)for(int j=0;j<m;j++)A[i][j]=NS[i][j];for(int p=0;p<m;p++)for(int q=p+1;q<m;q++){I z=I(.5)*IC[p][q]/I((q-p)*(q-p)*(q-p))*I(om[p][q]);A[p][p]=A[p][p]-z;A[q][q]=A[q][q]-z;A[p][q]=A[p][q]+z;A[q][p]=A[q][p]+z;}if(!psd(A))return false;
  I V(0),G[n],loss(0),R(0);for(int k=0;k<n;k++)G[k]=I(0);
  for(int p=0;p<m;p++)for(int q=p+1;q<m;q++){int j=q-p;I c=IC[p][q],D(0),hh(0);for(int k=p;k<q;k++){D=D+I(b0[k]);hh=hh+I(h0[k]);}I x=D/I(j),hx=hh/I(j);I w(om[p][q]),sl(3),k=I(1)/I(6),T6a(0);
    if(j==1){k=I(1)/(I(16)*(I(.375)-Ikap/c));if(b0[p]<0){sl=I(3)-I(2)*IT[p][4]/c;T6a=I(mag(IT[p][5]));}}
    I a=w+sl*x;I an(min(0.,a.l),min(0.,a.u));V=V+c/I(j)*(sqr(x)-k*sqr(an));I g=c/I(j*j)*(I(2)*x-I(2)*k*sl*an);for(int z=p;z<q;z++)G[z]=G[z]+g;
    I cu=I(1)-k*sqr(sl);loss=loss-c/I(j)*I(min(0.,cu.l))*sqr(hx);
    double X=mag(x)+hx.u,W=mag(w)+(j==1?mag(I(2)*IT[p][4]/c)*X:0.);I IX(X),IW(W),s(sg0);
    if(j>1)R=R+c/I(j)*(I(.12)*ipow(IW,3)+I(.5)*IW*sqr(IX)+I(1.03)*ipow(IX,3)+I(10)*s*ipow(IX,4)); // valid for sg*(|om|+|x|) <= .02
    else{I Sx=(IW+I(3)*IX+I(1))/(I(1.5)-I(4)*Ikap/c);I y=I(2)*IX+Sx+s*sqr(IX);R=R+c*(I(.75)*(I(2)*IX+Sx)*sqr(IX)+I(.34)*ipow(y,3))+T6a*sqr(IX)*Sx+I(4)*T6a*k*(IW+I(3)*IX)*sqr(IX);if((s*(y+IW)).u>.02||y.u>20)return false;}
    if((s*(IX+IW)).u>.02)return false;}
  for(int p=0;p<n;p++){I b(b0[p]);bool L=b0[p]<0;I a=(L?IT[p][0]:IT[p][3])-It0;V=V+a*sqr(b);G[p]=G[p]+I(2)*a*b;loss=loss-I(min(0.,a.l))*sqr(I(h0[p]));R=R+I(L?mag(IT[p][1])+mag(IT[p][2]):mag(a));}
  for(int p=0;p+1<n;p++){I z=-(I(.5)*(I(b0[p])+I(b0[p+1]))),hh=I(.5)*(I(h0[p])+I(h0[p+1])),e(max(0.,z.l),max(0.,z.u));I a=IT2[p][0];V=V+a*sqr(e);I g=-(a*e);G[p]=G[p]+g;G[p+1]=G[p+1]+g;loss=loss-I(min(0.,a.l))*sqr(hh);R=R+I(mag(IT2[p][1]));}
  I tot=V-loss-I(sg0)*R;for(int k=0;k<n;k++)tot=tot-I(mag(G[k]))*I(h0[k]);low=tot.l;return low>0;}
bool solve6(double A[m][m],double*b){for(int i=0;i<m;i++){int p=i;for(int k=i;k<m;k++)if(fabs(A[k][i])>fabs(A[p][i]))p=k;if(fabs(A[p][i])<1e-14)return false;for(int k=0;k<m;k++)swap(A[i][k],A[p][k]);swap(b[i],b[p]);for(int k=i+1;k<m;k++){double f=A[k][i]/A[i][i];for(int j=i;j<m;j++)A[k][j]-=f*A[i][j];b[k]-=f*b[i];}}for(int i=m-1;i>=0;i--){for(int j=i+1;j<m;j++)b[i]-=A[i][j]*b[j];b[i]/=A[i][i];}return true;}
int main(int ac,char**av){ if(ac<4){printf("winA cert sg0 A|B\n");return 1;}double sg0=atof(av[2]);char part=av[3][0];
  FILE*f=fopen(av[1],"r");char w[64];auto rd=[&](I&a,double&b){if(fscanf(f,"%63s",w)!=1)exit(2);a=DEC(w);b=atof(w);};for(int i=0;i<m;i++)for(int j=0;j<m;j++)rd(IC[i][j],C[i][j]);for(int i=0;i<n;i++)for(int j=0;j<n;j++)rd(IN[i][j],Nm[i][j]);for(int i=0;i<n;i++)for(int j=0;j<8;j++)rd(IT[i][j],T1[i][j]);for(int i=0;i<n-1;i++)for(int j=0;j<3;j++)rd(IT2[i][j],T2[i][j]);
  bool ok=true;for(int i=0;i<m;i++)for(int j=0;j<m;j++)ok&=C[i][j]==C[j][i]&&C[i][j]==C[m-1-i][m-1-j];for(int i=0;i<n;i++)for(int j=0;j<n;j++)ok&=Nm[i][j]==Nm[j][i]&&Nm[i][j]==Nm[n-1-i][n-1-j];for(int i=0;i<n;i++){for(int j=0;j<6;j++)ok&=T1[i][j]==T1[n-1-i][j];ok&=T1[i][6]==0&&T1[i][7]==0;}for(int i=0;i<n-1;i++)ok&=T2[i][0]==T2[n-2-i][0]&&T2[i][1]==T2[n-2-i][1]&&T2[i][2]==0;
  t0=.001;kap=cF/5+t0;IcF=DEC("0.0045");IcB=DEC("0.045");It0=DEC("0.001");Ikap=IcF/I(5)+It0;
  for(int i=0;i<m;i++)for(int j=0;j<m;j++)IA0[i][j]=INN[i][j]=I(0);auto add=[&](I X[m][m],int p,int q,I c,int sg){X[p][p]=X[p][p]+c;X[q][q]=X[q][q]+c;I z=sg>0?c:-c;X[p][q]=X[p][q]+z;X[q][p]=X[q][p]+z;};
  for(int a=0;a<n;a++)for(int b=0;b<n;b++)for(int x=0;x<2;x++)for(int y=0;y<2;y++)INN[a+x][b+y]=INN[a+x][b+y]+IN[a][b];for(int p=0;p<n;p++)add(INN,p,p+1,-(IcB/I(5)+It0),1);
  for(int i=0;i<m;i++)for(int j=0;j<m;j++)IA0[i][j]=INN[i][j];for(int p=0;p<m;p++)for(int q=p+1;q<m;q++)add(IA0,p,q,I(.5)*IC[p][q]/I((q-p)*(q-p)*(q-p)),-1);
  double Af[m][m],Nf[m][m];for(int i=0;i<m;i++)for(int j=0;j<m;j++){Af[i][j]=(IA0[i][j].l+IA0[i][j].u)/2;Nf[i][j]=(INN[i][j].l+INN[i][j].u)/2;}double ma=1e9;{double ev[m];eig(Af,ev);for(int i=0;i<m;i++)ma=min(ma,ev[i]);}
  {MI A(n,std::vector<I>(n));for(int i=0;i<n;i++)for(int j=0;j<n;j++){A[i][j]=IN[i][j];if(i==j)A[i][j]=A[i][j]-(IcB/I(5)+It0);}bool z=psd(A);printf("eta form positive definite %d\n",z);ok&=z;}
  // growth for d_p>=6: sum_{pairs containing p} c (1/j^2-1/36) - |min(T1[p][3]-t0,0)| >= 0
  for(int k=0;k<n;k++){I s(0);for(int p=0;p<=k;p++)for(int q=k+1;q<m;q++)s=s+IC[p][q]*(I(1)/I((q-p)*(q-p))-I(1)/I(36));I a=IT[k][3]-It0;s=s-I(max(0.,-a.l));ok&=s.l>0;}printf("symmetry and growth beyond d=6: %d\n",ok);
  for(int p=0;p<n;p++){I x=sqr(I(1.0001))+I(2);ok&=(I(2)*Ikap*sqr(x)*isqrt(x)).u<=(I(.75)*IC[p][p+1]).l;}printf("neighbour terms convex in s for d<=1.0001 (part B): %d\n",ok);
  clock_t tt=clock();std::vector<Box>st;long nodes=0,leaves=0,loc=0,skip=0,fail=0;double minlow=1e9;
  if(part=='A'){for(int z=0;z<32;z++){Box b;for(int k=0;k<n;k++){bool u=z>>k&1;b.d[k]=u?3.5:.5;b.h[k]=u?2.5:.5;}for(int i=0;i<m;i++)for(int c=0;c<K;c++)b.Y[i][c]=(i%2?-1:1)*.4*(c==0)+.05*((i*5+c*3)%4-1.5);st.push_back(b);}}
  else for(int fc=0;fc<n;fc++)for(int sg=-1;sg<=1;sg+=2)for(int z=0;z<16;z++){Box b;int t=0;for(int k=0;k<n;k++){if(k==fc){b.d[k]=sg;b.h[k]=0;}else{b.d[k]=(z>>t&1)?.5:-.5;b.h[k]=.5;t++;}}st.push_back(b);}
  while(!st.empty()){Box b=st.back();st.pop_back();nodes++;bool done=false;double low=-1;
    if(b.d[0]+b.h[0]<b.d[n-1]-b.h[n-1]){skip++;continue;}
    if(part=='A'){double q=0;for(int k=0;k<n;k++)q=max(q,up(up(fabs(b.d[k]-1))+b.h[k]));if(q<=sg0){loc++;continue;}
      double x[m];x[0]=0;for(int k=0;k<n;k++)x[k+1]=x[k]+b.d[k];for(int p=0;p<n;p++){d0[p]=b.d[p];double e=max(0.,1-b.d[p]),hi=b.d[p]+b.h[p];cf[p]=T1[p][4]*e+T1[p][5]*e*e;opB[p]=2*kap*pow(hi*hi+U,2.5)>.72*C[p][p+1];}
      memcpy(A,Af,sizeof A);double Y[m][K],mu[m][m],me=-1;for(int i=0;i<m;i++)for(int c=0;c<K;c++)Y[i][c]=b.Y[i][c];
      double bn=0;for(int k=0;k<n;k++)bn=max(bn,fabs(b.d[k]-1));if(bn<.02){double l=0,Kc=-40*kap;for(int p=0;p<m;p++)for(int r=p+1;r<m;r++)if((r-p)%2){l-=1.5*C[p][r]*((x[r]-x[p])-(r-p))/pow(r-p,4);Kc+=3*C[p][r]/pow(r-p,5);}for(int p=0;p<n;p++)l-=T1[p][4]*max(0.,1-b.d[p]);double a=sqrt(max(l,0.)/Kc+1e-9*bn);for(int i=0;i<m;i++)for(int c=0;c<K;c++)Y[i][c]=c==0?(i%2?-a:a):0;}
      for(int tr=0;tr<14;tr++){miny(Y,200);double B[m][m];memcpy(B,Af,sizeof B);for(int p=0;p<m;p++)for(int q=p+1;q<m;q++){double d=x[q]-x[p],s=0;for(int c=0;c<K;c++){double z=Y[p][c]-Y[q][c];s+=z*z;}double r2=max(d*d+s,1e-10);double l=.5*C[p][q]/(r2*sqrt(r2));if(q==p+1)l+=(opB[p]?4*kap:kap*dh(s))-cf[p];mu[p][q]=l;addE(B,p,q,-l,-1);}
        double ev[m],V[m][m];eig(B,ev,V);me=1e9;int bi=0;for(int i=0;i<m;i++)if(ev[i]<me){me=ev[i];bi=i;}if(me>-1e-8)break;int cc=0;double bq=1e9;for(int c=0;c<K;c++){double z=0;for(int i=0;i<m;i++)z+=Y[i][c]*Y[i][c];if(z<bq){bq=z;cc=c;}}for(int i=0;i<m;i++)Y[i][cc]+=min(.1,sqrt(-me))*V[i][bi];}
      double tol=max(1e-13,1e-9*bn*bn);double eta=me<tol?(tol-me)/(ma-me):0;for(int p=0;p<m;p++)for(int q=p+1;q<m;q++)mu[p][q]*=1-eta;for(int i=0;i<m;i++)for(int c=0;c<K;c++)b.Y[i][c]=Y[i][c];done=vbox(b.d,b.h,mu,low);}
    else{ // scaled problem: minimise y.(N/sg0)y + sum (c/j)[x^2+1.5 x s+.375 s^2] - kap s^2 + coef s
      double l=0,Kc=-40*kap,D[m][m];for(int p=0;p<m;p++){double d=0;for(int r=p+1;r<m;r++){d+=b.d[r-1];D[p][r]=d;if((r-p)%2){l-=1.5*C[p][r]*d/pow(r-p,4);Kc+=3*C[p][r]/pow(r-p,5);}}}for(int p=0;p<n;p++)l-=T1[p][4]*max(0.,-b.d[p]);double a=sqrt(max(l,0.)/Kc+1e-10),y[m],om[m][m];for(int i=0;i<m;i++)y[i]=i%2?-a:a;
      auto lamf=[&](int p,int r,double s){int j=r-p;double x=D[p][r]/j,c=C[p][r]/j;double z=c*(1.5*x+.75*s/(j*j))/(j*j);if(j==1){z+=-2*kap*s+(b.d[p]<0?-T1[p][4]*b.d[p]:0);}return z;}; // dE/ds
      for(int it=0;it<30;it++){double H[m][m],g[m];for(int i=0;i<m;i++){g[i]=0;for(int k=0;k<m;k++){H[i][k]=2*Nf[i][k]/sg0;g[i]+=H[i][k]*y[k];}}for(int p=0;p<m;p++)for(int r=p+1;r<m;r++){int j=r-p;double z=y[p]-y[r],s=z*z,la=lamf(p,r,s),cc=.75*C[p][r]/pow(j,5)-(j==1?2*kap:0);g[p]+=2*la*z;g[r]-=2*la*z;double q=2*la+4*cc*s;H[p][p]+=q;H[r][r]+=q;H[p][r]-=q;H[r][p]-=q;}
        for(int i=0;i<m;i++)H[i][i]+=1e-9;double gg=0;for(int i=0;i<m;i++){gg+=g[i]*g[i];g[i]=-g[i];}if(gg<1e-24)break;if(!solve6(H,g))break;double st1=1,mx=0;for(int i=0;i<m;i++)mx=max(mx,fabs(g[i]));if(mx>.3)st1=.3/mx;for(int i=0;i<m;i++)y[i]+=st1*g[i];}
      double B[m][m];for(int i=0;i<m;i++)for(int k=0;k<m;k++)B[i][k]=Nf[i][k]/sg0;for(int p=0;p<m;p++)for(int r=p+1;r<m;r++){int j=r-p;double z=y[p]-y[r];double la=-lamf(p,r,z*z)+(j==1&&b.d[p]<0?0:0);if(j==1)la=-(lamf(p,r,z*z));om[p][r]=la;addE(B,p,r,-la,-1);}
      double ev[m];eig(B,ev);double me=1e9;for(int i=0;i<m;i++)me=min(me,ev[i]);double eps=me<1e-8?(1e-8-me):0; // lower all NN multipliers a little: sum E_{p,p+1} on z is 20/6
      for(int p=0;p<m;p++)for(int r=p+1;r<m;r++){int j=r-p;if(j==1)om[p][r]-=eps*.31;om[p][r]*=2*pow(j,3)/C[p][r];}
      done=vsph(b.d,b.h,om,sg0,low);}
    if(done){leaves++;continue;}
    int bk=0;double bv=-1;for(int k=0;k<n;k++){double z=b.h[k]*(part=='A'&&b.d[k]>1.5?.5:1)*(1+.01*k);if(z>bv){bv=z;bk=k;}}
    if(bv<(part=='A'?1e-6:1e-3)){fail++;if(fail<4){printf("fail low=%.3e why=%d",low,why);for(int k=0;k<n;k++)printf(" %.6f(%.0e)",part=='A'?b.d[k]-1:b.d[k],b.h[k]);printf("\n");}if(fail>50)break;continue;}
    Box c1=b;c1.h[bk]=b.h[bk]/2;Box c2=c1;c1.d[bk]=b.d[bk]-c1.h[bk];c2.d[bk]=b.d[bk]+c1.h[bk];st.push_back(c1);st.push_back(c2);if(nodes%500000==0){printf("nodes %ld leaves %ld stack %zu t=%.0f\n",nodes,leaves,st.size(),(double)(clock()-tt)/CLOCKS_PER_SEC);fflush(stdout);}
    if(nodes>40000000)break;}
  printf("RESULT winA part %c sg0=%g nodes=%ld leaves=%ld local=%ld mirror=%ld fail=%ld left=%zu t=%.0fs %s\n",part,sg0,nodes,leaves,loc,skip,fail,st.size(),(double)(clock()-tt)/CLOCKS_PER_SEC,ok&&!fail&&st.empty()?"PASS":"FAIL");}
