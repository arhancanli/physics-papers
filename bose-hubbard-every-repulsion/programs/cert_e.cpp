// Program E.  Mode P proves Proposition "certificate near one particle per site": program C with the second Gram matrix (constants pi, r of the text: gp, gr), with t above 1 (c0), and with trial states that may be used only up to a largest U (um).
// Doubles, outward rounding, all 32 vertices of every box.  Mode G (plain doubles) finds the boxes; no part of the proof.   compile: c++ -O2 -std=c++17 -ffp-contract=off -DDM_=3
// usage: cert_e P bins states margin < tree  |  cert_e G bins states margin regime r1 r2 u1 u2 > tree  |  cert_e W bins states margin rho U ... (best value at single points, floating point)
#include <cstdio>
#include <cmath>
#include <vector>
#include <algorithm>
#include <cstdlib>
#include <cstring>
#include <string>
#include <functional>
using namespace std;typedef double D0;
#ifndef DM_
#define DM_ 3
#endif
static const double T2=2.*DM_;
struct I{D0 lo,hi;I(){lo=hi=0;}I(D0 x){lo=hi=x;}I(D0 a,D0 b){lo=a;hi=b;}};static const D0 EP=2.3e-16,DN=1e-300;
static inline D0 dn(D0 x){return x-fabs(x)*EP-DN;}static inline D0 up(D0 x){return x+fabs(x)*EP+DN;}
static inline I operator+(I a,I b){return I(dn(a.lo+b.lo),up(a.hi+b.hi));}static inline I operator-(I a,I b){return I(dn(a.lo-b.hi),up(a.hi-b.lo));}static inline I operator-(I a){return I(-a.hi,-a.lo);}
static inline I operator*(I a,I b){D0 p=a.lo*b.lo,q=a.lo*b.hi,r=a.hi*b.lo,s=a.hi*b.hi;return I(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));}
static inline I operator/(I a,I b){if(!(b.lo>0))return I(-INFINITY,INFINITY);D0 p=a.lo/b.lo,q=a.lo/b.hi,r=a.hi/b.lo,s=a.hi/b.hi;return I(dn(min(min(p,q),min(r,s))),up(max(max(p,q),max(r,s))));}
static inline I Sq(I a){return I(dn(sqrt(max(0.,a.lo))),up(sqrt(max(0.,a.hi))));}static inline I Mx(I a,I b){return I(max(a.lo,b.lo),max(a.hi,b.hi));}static inline I Mn(I a,I b){return I(min(a.lo,b.lo),min(a.hi,b.hi));}
static inline D0 Lo(I a){return a.lo;}static inline D0 Hi(I a){return a.hi;}
static inline D0 Sq(D0 a){return sqrt(max(0.,a));}static inline D0 Mx(D0 a,D0 b){return max(a,b);}static inline D0 Mn(D0 a,D0 b){return min(a,b);}static inline D0 Lo(D0 a){return a;}static inline D0 Hi(D0 a){return a;}
template<class R>static R mkv();template<>D0 mkv<D0>(){return 1;}template<>I mkv<I>(){return I(1-4e-13,1);}
struct Bin{D0 C1,C2,cb1,cb2,r1,r2,rb1,rb2,vol,wb1,wb2,w1,w2;};static vector<Bin> B;struct S3{D0 r,g,k,um;};static vector<S3> T;
struct Par{D0 c0,lam,n,s,th;int a1,a2,b1,b2,c1,c2;D0 db,dc,rt;int hop,ze;};
struct Cell{D0 r[2],u[2],y[2],k[2];int reg;};
template<class R>struct Vx{R rho,G,k,b,m,zt,D,P2,hop,z;};
template<class R>static R chord(int a,int b,R x,R U,int reg){R w=(x-R(T[a].r))/(R(T[b].r)-R(T[a].r));R g=R(T[a].g)+(R(T[b].g)-R(T[a].g))*w;R e=R(0)-R(T2)*g;if(reg!=1)e=e+U*(R(T[a].k)+(R(T[b].k)-R(T[a].k))*w);return e;}
template<class R>static Vx<R> vert(const Par&P,int reg,D0 r,D0 u,D0 y,D0 kk,int eta){Vx<R> v;R ro=R(r),uu=R(u);v.rho=ro;R UK=reg?R(kk):uu*R(kk);v.k=reg==1?uu*R(kk):(reg==2?R(0):R(kk));R e=chord<R>(P.a1,P.a2,ro,uu,reg);
 v.G=(UK-e+R(y))/R(T2);v.b=(chord<R>(P.b1,P.b2,ro-R(P.db),uu,reg)-e+R(y))/R(P.db);v.m=(chord<R>(P.c1,P.c2,ro+R(P.dc),uu,reg)-e+R(y))/R(P.dc);
 R z=R(1)-R(2)*ro;if(eta)z=z+R(3)*v.k;v.z=z;R t=R(P.th);v.zt=z+t*t*(R(1)-z);v.D=z+t*(R(1)-z);v.P2=P.th==0?R(0):(reg==1?R(2)*t*t*ro/uu:R(2)*t*t*uu*ro);
 v.hop=P.hop==0?R(2)*v.G:(P.hop==1?R(1.5)*v.G+R(.5)*(R(1)-ro+v.k):R(1.5)*v.G+R(.5)*ro);return v;}
template<class R>static R ddl(const Par&P,const Vx<R>&v,R G){R t=R(P.th),u=R(1)-t,z;if(P.ze==0)z=R(1)-R(4)*v.rho;else if(P.ze==1)z=R(1)-R(4)*(R(1)-v.rho+v.k)-R(2)*v.k;else if(P.ze==2){R a=R(1)-R(2)*R(P.rt);z=a*a-R(4)*a*(v.rho-R(P.rt))-R(4)*G*G-R(9)*v.k;}else z=R(-1);return t*t+R(2)*t*u*v.z+u*u*z;}
template<class R>static R ddu(const Par&P,const Vx<R>&v){R t=R(P.th),u=R(1)-t;return t*t+R(2)*t*u*v.z+u*u;}
// smallest value over the vertices of  val/rho - margin... returns lower bound of val-margin*rho ; kap chosen in plain arithmetic at the centre
static bool parok(const Par&P){bool nf=P.th==1;if(!(P.lam>0&&P.lam<4./DM_))return false;if(nf)return P.c0>=(DM_==3?-1./3:-1.)+1e-9&&P.c0<1;
 D0 e1=1-P.c0,e3=(DM_==3?-1./3:-1.)-P.c0;if(!(P.n>e1*1.0001+1e-9&&P.n-2*P.s>1e-3&&P.n-P.s>1e-3&&P.n>1e-3&&P.c0<1+.999*P.s*P.s/(P.n-2*P.s)&&P.th>=0&&P.th<1))return false;if(P.s*P.s+e3*(P.n-2*P.s)>-1e-9)return false;D0 u=1-P.th;return u*u*P.n+2*P.s*P.th*u>=1e-9;}
template<class R>static D0 evalc(const Par&P,const Cell&c,D0 mar,bool centre,D0*spread=0){
 bool nf=P.th==1;int nv;Vx<R> v[32];Vx<D0> ce[2];D0 cr=.5*(c.r[0]+c.r[1]),cu=.5*(c.u[0]+c.u[1]),cy=.5*(c.y[0]+c.y[1]),ck=.5*(c.k[0]+c.k[1]);for(int e=0;e<2;e++)ce[e]=vert<D0>(P,c.reg,cr,cu,cy,ck,e);
 if(centre){nv=2;for(int e=0;e<2;e++)v[e]=vert<R>(P,c.reg,cr,cu,cy,ck,e);}else{nv=32;for(int i=0;i<32;i++)v[i]=vert<R>(P,c.reg,c.r[i&1],c.u[(i>>1)&1],c.y[(i>>2)&1],c.k[(i>>3)&1],i>>4);}
 D0 z1=9,z2=-9,b1=1e9,m1=1e9,o1=1e9,o2=1e9,p1=1e9,h1=1e9,Gm=1e9,dl=-9,du=9;R u1=R(1)-R(P.th);
 for(int i=0;i<nv;i++){z1=min(z1,Lo(v[i].zt));z2=max(z2,Hi(v[i].zt));b1=min(b1,Lo(v[i].b));m1=min(m1,Lo(v[i].m));p1=min(p1,Lo(v[i].P2));h1=min(h1,Lo(v[i].hop));Gm=min(Gm,max(0.,Lo(v[i].G)));du=min(du,Lo(ddu<R>(P,v[i])));}
 R on[32],M0[32],DL[32],DU[32],J[32];D0 M0h=-1e9;for(int i=0;i<nv;i++){R f1=v[i].b*R(z2)+R(b1)*(v[i].zt-R(z2)),f2=v[i].m*R(-z1)+R(m1)*(R(z1)-v[i].zt);if(z2>0)o1=min(o1,Lo(f1));if(z1<0)o2=min(o2,Lo(f2));on[i]=z2<=0?f2:(z1>=0?f1:Mx(f1,f2));M0[i]=on[i]+v[i].P2+R(T2)*u1*u1*v[i].hop;M0h=max(M0h,Hi(M0[i]));DL[i]=ddl<R>(P,v[i],v[i].G);DU[i]=ddu<R>(P,v[i]);dl=max(dl,Hi(ddl<R>(P,v[i],R(Gm))));J[i]=R(0);}
 D0 onl=z2>0?o1:o2;if(z2>0&&z1<0)onl=max(o1,o2);R Mlo=R(onl)+R(p1)+R(T2)*u1*u1*R(h1);D0 dlm=9;for(int i=0;i<nv;i++)dlm=min(dlm,Lo(DL[i]));D0 dum=-9;for(int i=0;i<nv;i++)dum=max(dum,Hi(DU[i]));
 R c0=R(P.c0),lam=R(P.lam),n=R(P.n),s=R(P.s),N=n-R(2)*s;D0 Nd=P.n-2*P.s;if(nf)Nd=1e9;
 auto ell=[&](R e,R be){return nf?e+be:R(2)*(n-s)-R(2)*Sq((n-e)*(N-be));};
 D0 cM[2];for(int e=0;e<2;e++){D0 zt=ce[e].zt,uu=1-P.th;D0 o=zt>0?ce[e].b*zt:-ce[e].m*zt;cM[e]=o+ce[e].P2+T2*uu*uu*ce[e].hop;}int ec=cM[1]*0+1?0:0;D0 cDL=ddl<D0>(P,ce[ec],ce[ec].G),cDU=ddu<D0>(P,ce[ec]),czt=ce[ec].zt,cD=ce[ec].D;
 R ZL[32],Ur[32];D0 zz1=9,zz2=-9;Par Q0=P;Q0.th=0;for(int i=0;i<nv;i++){zz1=min(zz1,Lo(v[i].z));zz2=max(zz2,Hi(v[i].z));ZL[i]=ddl<R>(Q0,v[i],v[i].G);D0 uv=centre?cu:c.u[(i>>1)&1];Ur[i]=c.reg==1?(uv>0?R(2)*v[i].rho/R(uv):R(INFINITY)):R(2)*R(uv)*v[i].rho;}D0 cZ=ddl<D0>(Q0,ce[0],ce[0].G),cUr=c.reg==1?2*cr/max(cu,1e-300):2*cu*cr;bool CH2=!getenv("NO_SECOND_VECTOR")&&(c.reg==0||(c.reg==1&&c.u[0]>0));R VF=mkv<R>();
 for(const Bin&q:B){R e2=R(q.C2)-c0,e1=R(q.C1)-c0;R vol=R(q.vol);D0 e2h=q.C2-P.c0;
  R tc,tcl;{R den=R(q.C2)-R(q.C1);tc=(R(.5)*(R(q.cb1)+R(q.cb2))-R(q.C1))/den;}
  if(nf){if(Hi(e2)<=0)continue;}else{R br2=s*s+e2*N,br1=s*s+e1*N;if(Hi(br2)<=0){
    // option A: no trial vector, B>=|zt| ; option B: doublon channel T=t beta^+ (x) alpha /A11 (needs z<0 in the whole cell)
    D0 cA=1e9;D0 mCb=.5*(q.cb1+q.cb2),wB=.5*(q.wb1+q.wb2);if(z2<=0){D0 e=mCb-P.c0;cA=-ce[ec].zt*(P.s*P.s+e*(P.n-2*P.s))/(P.n-e);}D0 cB=1e9,tt=0,gp=0,gr=0;D0 sgm=P.s*(1-P.th),nuu=(1-P.th)*(1-P.th)*P.n+2*P.s*P.th*(1-P.th);
    if(zz2<-.05&&CH2){D0 e=mCb-P.c0,az=-ce[ec].z,ml=ce[ec].m*az+T2*ce[ec].hop-T2*mCb*(mCb>=0?cZ:1),b0=T2*ce[ec].hop-T2*mCb*(mCb>=0?cZ:1),ms=b0*(2+1/az)-T2*mCb*(1+2*az)+cUr;
      for(D0 f:{0.,.2,.4,.6,.8,.95}){if(!(ms>0)||!(ms<1e6))break;D0 t=f*(1+az)/ms,lw=P.lam*wB;for(int gm=0;gm<2;gm++){D0 pi=0,r=0;if(gm){if(getenv("NO_SECOND_GRAM"))break;D0 R0=az*(nuu-e)-lw*t*t*max(0.,ml)/az,P0=az*(e-sgm-lw*t)-t*lw*(1+az);if(!(R0>1e-3))break;D0 q0=P0/R0;r=q0*az/(1+az+az*q0*q0);
        for(int it=0;it<4;it++){D0 pn=1e9;for(D0 Cq:{q.C1,q.C2})for(D0 wq:{q.w1,q.w2}){D0 ee=Cq-P.c0,g=ee-sgm-pi*r-P.lam*wq*t,dd=nuu-pi*r*r-ee;if(!(dd>1e-3)){pn=0;break;}pn=min(pn,-ee-g*g/dd);}pi=max(0.,pn);}pi*=.9995;pi-=1e-7;if(!(pi>0))break;}
        D0 sg1=sgm+pi*r,nu1=nuu-pi*r*r;D0 Rq=az*(nu1-e)-lw*t*t*max(0.,ml)/az,Pq=az*(e-sg1-lw*t)-t*lw*(1+az);if(Rq<=1e-3)break;D0 F=max(az*(2*sg1-nu1),az*e-2*t*lw*(1+az)+lw*t*t*ms/az+Pq*Pq/Rq)+pi*r*r*(1+az);bool gd=true;for(D0 Cq:{q.C1,q.C2})for(D0 wq:{q.w1,q.w2}){D0 ee=Cq-P.c0,g=ee-sg1-P.lam*wq*t;if(!(nu1-ee>0)||ee+pi+g*g/(nu1-ee)>-1e-9)gd=false;}if(gd&&F<cB){cB=F;tt=t;gp=pi;gr=r;}}}}
    if(cB<cA&&cB<1e8){R t=R(tt),gP=R(gp),gR=R(gr),sg_=u1*s+gP*gR,nu_=u1*u1*n+R(2)*s*R(P.th)*u1-gP*gR*gR;R dw=R(q.w2)-R(q.w1);R tw=(R(.5)*(R(q.wb1)+R(q.wb2))-R(q.w1))/dw;R sg=Sq(Mx(R(0),tc*(R(1)-tc)))*Sq(Mx(R(0),tw*(R(1)-tw)));
     for(int i=0;i<nv;i++){R az=R(0)-v[i].z;R mf=v[i].m*R(-zz1)+R(m1)*(R(zz1)-v[i].z);R ph[2][2];for(int a=0;a<2;a++){D0 Cv=a?q.C2:q.C1;R C=R(Cv),e=C-c0;R b0=R(T2)*v[i].hop-R(T2)*C*(Cv>=0?ZL[i]:R(1));R ml=Mx(R(0),mf+b0);R ms=b0+Mx(b0*(R(1)+R(1)/R(-zz2)),b0*(R(1)+R(1)/R(-zz1)))-R(T2)*C*(R(1)+R(2)*az)+(P.th==0?Ur[i]:Ur[i]);
        for(int b=0;b<2;b++){R lw=lam*R(b?q.w2:q.w1);R i1=R(1)/R(-zz1),i2=R(1)/R(-zz2);R gg=e-sg_-lw*t;if(!(Lo(nu_-sg_)>0)||!(gp>=0)||!(Lo(nu_-e)>0)||!(Hi(e+gP+gg*gg/(nu_-e))<=0))return -1e9;R Rq=az*(nu_-e)-lw*t*t*ml*i2,Pq=az*(e-sg_-lw*t)-t*lw*(R(1)+az);if(!(Lo(Rq)>1e-6))return -1e9;ph[a][b]=Mx(az*(R(2)*sg_-nu_),az*e-R(2)*t*lw*(R(1)+az)+lw*t*t*Mx(ms*i1,ms*i2)+Pq*Pq/Rq)+gP*gR*gR*(R(1)+az);}}
       R cr=ph[1][1]-ph[1][0]-ph[0][1]+ph[0][0];R lo=ph[0][0]+(ph[0][1]-ph[0][0])*tw,hi=ph[1][0]+(ph[1][1]-ph[1][0])*tw;J[i]=J[i]+vol*R(1)*(lo+(hi-lo)*tc+Mx(cr,R(0)-cr)*sg)*VF;}
     continue;}
    if(z2<=0){R f2=br2/(n-e2),f1=br1/(n-e1);R f=f1+(f2-f1)*tc;for(int i=0;i<nv;i++)J[i]=J[i]-v[i].zt*f*vol*VF;}continue;}}
  // kappa: plain golden section at the centre
  D0 mC=(q.C1+q.C2)/2,Mc=max(1e-3,cM[ec]-T2*mC*(mC>=0?cDL:cDU)),ec1=max(q.cb1-P.c0,.0),rb=.5*(q.rb1+q.rb2);D0 Mh=max(M0h-T2*q.C1*(q.C1>=0?dlm:dum),1e-3);
  auto F=[&](D0 lk){D0 ka=exp(lk),be=ka*ka*Mc/(4*P.lam);D0 l;if(nf)l=ec1+be;else{if(be>=Nd*.999)return 1e9;l=2*(P.n-P.s)-2*sqrt((P.n-ec1)*(Nd-be));}D0 x=l-ka*cD/rb;return be*max(czt,0.)+(x>0?rb/(4*ka)*x*x:0);};
  D0 bh=nf?300*max(ec1,.02):min(Nd*.97,300*max(ec1,.02));D0 hi=.5*log(4*P.lam*bh/Mh),lo=.5*log(4*P.lam*min(1e-3*max(ec1,.02),bh/2)/Mh);const D0 gr=.6180339887;D0 x1=hi-gr*(hi-lo),x2=lo+gr*(hi-lo),f1=F(x1),f2=F(x2);for(int i=0;i<14;i++){if(f1<f2){hi=x2;x2=x1;f2=f1;x1=hi-gr*(hi-lo);f1=F(x1);}else{lo=x1;x1=x2;f1=f2;x2=lo+gr*(hi-lo);f2=F(x2);}}
  D0 ka=exp(f1<f2?x1:x2);R kp=R(ka),kk=kp*kp/(R(4)*lam);
  R b1r=R(0);if(z2>0){R a=Mlo-R(T2)*R(q.C1)*R(q.C1>=0?dl:du),b=Mlo-R(T2)*R(q.C2)*R(q.C2>=0?dl:du);D0 mm=min(Lo(a),Lo(b));if(q.C1<0&&q.C2>0)mm=min(mm,Lo(Mlo));b1r=R(max(0.,Lo(kk*R(max(0.,mm)))));}
  bool cor=q.r2<0;R tr,trc;if(!cor){R den=R(q.r2)-R(q.r1);R a=(R(q.rb1)-R(q.r1))/den,b=(R(q.rb2)-R(q.r1))/den;/*hull*/if(sizeof(R)==sizeof(I)){tr=a;((D0*)&tr)[0]=Lo(a);((D0*)&tr)[1]=min(1.,Hi(b));}else tr=(a+b)*R(.5);}
  R sg=R(0);if(!cor){R w1=Mx(R(0),tc*(R(1)-tc)),w2=Mx(R(0),tr*(R(1)-tr));sg=Sq(w1)*Sq(w2);}
  for(int i=0;i<nv;i++){R ph[2][2],LL=R(0),QQ=R(0);for(int a=0;a<2;a++){D0 C=a?q.C2:q.C1;R M=Mx(R(0),M0[i]-R(T2)*R(C)*(C>=0?DL[i]:DU[i]));R be=kk*M;if(!nf&&Hi(be)>=Nd*.9999)return -1e9;
     R l=ell(R(C)-c0,be);R Q=z2>0?Mx(R(0),be*R(z2)+b1r*(v[i].zt-R(z2))):R(0);
     if(cor){R l2=ell(e2,be);LL=Mx(LL,l2);QQ=Mx(QQ,Q);continue;}
     for(int b=0;b<2;b++){R r=R(b?q.r2:q.r1);R x=Mx(R(0),l-kp*v[i].D/r);ph[a][b]=Q+r*x*x/(R(4)*kp);}}
   if(cor){J[i]=J[i]+vol*(QQ+R(.25)*(LL*LL*R(q.rb2)/kp+R(2)*LL*Mx(R(0),R(0)-v[i].D)+kp*v[i].D*v[i].D/R(q.r1)));continue;}
   R cr=ph[1][1]-ph[1][0]-ph[0][1]+ph[0][0];R lo=ph[0][0]+(ph[0][1]-ph[0][0])*tr,hi=ph[1][0]+(ph[1][1]-ph[1][0])*tr;R acr=Mx(cr,R(0)-cr);J[i]=J[i]+vol*(lo+(hi-lo)*tc+acr*sg);}}
 R nu=nf?R(0):u1*u1*n+R(2)*s*R(P.th)*u1;D0 out=1e9;D0 vv[32];for(int i=0;i<nv;i++){R val=v[i].G*(R(1)-R(.25*DM_)*lam)-(c0+R(mar))*v[i].rho-R(2)*nu*v[i].k-J[i];vv[i]=Lo(val);if(!(vv[i]>=-1e8))vv[i]=-1e9;out=min(out,vv[i]);}
 if(spread&&!centre)for(int d=0;d<4;d++){spread[d]=0;for(int i=0;i<32;i++)if(!((i>>d)&1))spread[d]=max(spread[d],fabs(vv[i]-vv[i|(1<<d)]));}
 return out;}
// ---- generator helpers
static vector<int> hullix(D0 U,int reg,D0 U2){vector<pair<D0,int>> P;for(int i=0;i<(int)T.size();i++){if(reg==1&&T[i].k>0)continue;if(reg!=1&&T[i].um<U2)continue;P.push_back({T[i].r,i});}sort(P.begin(),P.end());auto en=[&](int i){return -T2*T[i].g+(reg==1?0:U*T[i].k);};vector<int> H;for(auto&p:P){int i=p.second;if(H.size()&&T[i].r-T[H.back()].r<1e-4){if(en(i)<en(H.back()))H.back()=i;continue;}
  while(H.size()>=2){int a=H[H.size()-2],b=H.back();if((T[b].r-T[a].r)*(en(i)-en(a))-(en(b)-en(a))*(T[i].r-T[a].r)<=0)H.pop_back();else break;}H.push_back(i);}return H;}
static bool pairfor(const vector<int>&H,D0 x1,D0 x2,D0 U,int reg,int&a,int&b,D0&val){val=1e9;D0 x=.5*(x1+x2);for(int i:H)if(T[i].r<=x1-(x1>0?1e-9:0))for(int j:H)if(T[j].r>=x2+1e-9&&T[j].r>T[i].r+1e-6){D0 e=chord<D0>(i,j,x,U,reg);if(e<val){val=e;a=i;b=j;}}return val<1e8;}
static bool outside(const Par&P,const Cell&c){D0 Gm=1e9;for(int i=0;i<16;i++)Gm=min(Gm,vert<I>(P,c.reg,c.r[i&1],c.u[(i>>1)&1],c.y[(i>>2)&1],c.k[(i>>3)&1],0).G.lo);I kx=c.reg==1?I(c.u[1])*I(c.k[1]):I(c.k[1]);if(Gm>c.r[1])return true;if(c.reg==2)return false;I g=I(1)-I(c.r[0])+I(3)*kx+I(2)*Sq(I(2)*kx*I(c.r[1]));return Gm>g.hi;}
static void statesB(const vector<int>&H,const Cell&c,Par&P){D0 U=.5*(c.u[0]+c.u[1]),r=.5*(c.r[0]+c.r[1]),y=.5*(c.y[0]+c.y[1]);D0 e=chord<D0>(P.a1,P.a2,r,U,c.reg);D0 bb=1e9,bm=1e9;D0 rmax=T[H.back()].r;for(D0 d:{.03,.05,.08,.12,.18,.25,.35,.45,.6,.8}){int a,b;D0 v;if(c.r[0]-d>=1e-7&&pairfor(H,c.r[0]-d,c.r[1]-d,U,c.reg,a,b,v)){D0 q=(v-e+y)/d;if(q<bb){bb=q;P.b1=a;P.b2=b;P.db=d;}}}
 for(D0 f:{.05,.1,.2,.35,.5,.75,.999}){D0 d=(rmax-c.r[1])*f;int a,b;D0 v;if(d>1e-3&&pairfor(H,c.r[0]+d,c.r[1]+d,U,c.reg,a,b,v)){D0 q=(v-e+y)/d;if(q<bm){bm=q;P.c1=a;P.c2=b;P.dc=d;}}}}
static D0 MAR;static long nleaf=0,nev=0;
static void opts(Par&P,const Cell&c){D0 r=.5*(c.r[0]+c.r[1]),u=.5*(c.u[0]+c.u[1]),y=.5*(c.y[0]+c.y[1]),k=.5*(c.k[0]+c.k[1]);Vx<D0> v=vert<D0>(P,c.reg,r,u,y,k,0);P.rt=r;D0 h0=2*v.G,h1=1.5*v.G+.5*(1-r+v.k),h2=1.5*v.G+.5*r;P.hop=h1<h0?1:0;if(h2<min(h0,h1))P.hop=2;D0 bz=-9;int bi=3;for(int o=0;o<4;o++){P.ze=o;Par Q=P;Q.th=0;D0 z=ddl<D0>(Q,v,v.G);if(z>bz){bz=z;bi=o;}}P.ze=bi;}
static D0 optim(Par&P,const Cell&c,bool full,bool centre,D0 stop,int maxit,const Cell*warm=0){static const D0 X[8][5]={{1.,.08,2.9,-1,0},{.85,.08,2.4,-.75,0},{.3,.6,1.5,.0,.05},{.4,.2,2.1,-.25,.06},{.05,.9,1.3,0,.3},{.05,.8,0,0,1},{.6,.15,2,-.4,0},{.05,.9,1.3,0,0}};D0 best=-1e9,bw=-1e19;Par BP=P;D0 uc=.5*(c.u[0]+c.u[1]);if(c.reg==1)uc=1/max(uc,1e-4);D0 sU=max(1.,uc/35);
 for(int q=full?0:-1;q<(full?8:0);q++){Par y=P;if(q>=0){y.c0=X[q][0];y.lam=X[q][1];y.n=X[q][2]*sU;y.s=X[q][3];y.th=X[q][4];}if(c.reg==1&&c.u[0]==0){if(y.th==1)continue;y.th=0;}if(c.reg==2&&y.th!=1)continue;D0 st[5]={.1,.12,.4*sU,.1,.08};if(q<0)for(D0&t:st)t*=.4;if(!parok(y))continue;D0 v=evalc<D0>(y,c,0,centre);
  for(int it=0;it<maxit;it++){bool im=false;for(int k=0;k<5;k++){if(y.th==1&&k>=2)continue;if(k==4&&c.reg==1&&c.u[0]==0)continue;for(int sg=-1;sg<=1;sg+=2){Par z=y;D0*f[5]={&z.c0,&z.lam,&z.n,&z.s,&z.th};*f[k]+=sg*st[k];if(k==4)z.th=min(.99,max(0.,z.th));if(!parok(z))continue;D0 w=evalc<D0>(z,c,0,centre);nev++;if(w>v+1e-7){v=w;y=z;im=true;break;}}}if(v>stop)break;if(!im){for(D0&t:st)t*=.5;if(st[1]<.006)break;}}
  if(full&&centre){D0 w=evalc<D0>(y,c,0,false);if(w>bw){bw=w;best=v;BP=y;}continue;}
  if(v>best){best=v;BP=y;}if(best>stop)break;}
 P=BP;return best;}
struct Out{vector<string> s;};
static bool rec2(const vector<int>&H,Cell c,Par P,bool warm,int dep,vector<string>&o){char buf[512];if(outside(P,c)){o.push_back("X\n");return true;}statesB(H,c,P);opts(P,c);
 D0 r=c.r[1];D0 v=optim(P,c,!warm,true,1e9,warm?25:40);if((v<.1*MAR*r||dep%3==1)&&warm){v=optim(P,c,true,true,1e9,40);}
 {// true domain check of the centre
  Vx<D0> x=vert<D0>(P,c.reg,.5*(c.r[0]+c.r[1]),.5*(c.u[0]+c.u[1]),.5*(c.y[0]+c.y[1]),.5*(c.k[0]+c.k[1]),0);bool in=x.G<=(c.reg==2?x.rho:min(x.rho,1-x.rho+3*x.k+2*sqrt(2*x.k*x.rho)));if(in&&v<MAR*r)return false;}
 D0 sp[4];D0 w=evalc<D0>(P,c,MAR,false,sp);if(w<0&&w>-.02&&v>MAR*r){Par Q=P;D0 w2=optim(Q,c,false,false,MAR*r*1.001+1e-7,10);if(w2>w+MAR*r){P=Q;}w=evalc<D0>(P,c,MAR,false,sp);}
 if(w>1e-9*0+1e-7&&evalc<I>(P,c,MAR,false)>0){snprintf(buf,512,"L %.17g %.17g %.17g %.17g %.17g %d %d %d %d %.17g %.17g %.17g %d %d\n",P.c0,P.lam,P.n,P.s,P.th,P.b1,P.b2,P.c1,P.c2,P.db,P.dc,P.rt,P.hop,P.ze);o.push_back(buf);nleaf++;return true;}
 if(dep>=9)return false;
 // is the loss mainly from (rho,u)? test: shrink (y,k) to the centre
 {Cell q=c;q.y[0]=q.y[1]=.5*(c.y[0]+c.y[1]);q.k[0]=q.k[1]=.5*(c.k[0]+c.k[1]);Vx<D0> x=vert<D0>(P,c.reg,q.r[0],q.u[0],q.y[0],q.k[0],0);bool in=x.G<=(c.reg==2?x.rho:min(x.rho,1-x.rho+3*x.k+2*sqrt(2*x.k*x.rho)));if(in&&evalc<D0>(P,q,MAR,false)<0){Par Q=P;if(optim(Q,q,false,false,MAR*r*1.001+1e-7,10)<MAR*r)return false;}}
 int d=sp[2]>sp[3]?2:3;D0*f=d==2?c.y:c.k;D0 m=.5*(f[0]+f[1]);snprintf(buf,512,"S %d\n",d);o.push_back(buf);for(int h=0;h<2;h++){Cell q=c;(d==2?q.y:q.k)[1-h]=m;if(!rec2(H,q,P,true,dep+1,o))return false;}return true;}
static int NF=0;static int DM=getenv("DM")?atoi(getenv("DM")):11;
static void rec1(D0 r1,D0 r2,D0 u1,D0 u2,int reg,int dep){Cell c;c.r[0]=r1;c.r[1]=r2;c.u[0]=u1;c.u[1]=u2;c.reg=reg;c.y[0]=c.k[0]=0;c.y[1]=up(T2*r2);c.k[1]=reg?up(T2*r2):up(up(T2*r2)/u1);D0 U=.5*(u1+u2);auto H=hullix(U,reg,u2);Par P;memset(&P,0,sizeof P);D0 v;bool ok=pairfor(H,r1,r2,U,reg,P.a1,P.a2,v);vector<string> o;long nl=nleaf;
 if(ok){P.b1=P.a1;P.b2=P.a2;P.c1=P.a1;P.c2=P.a2;P.db=P.dc=1;/* shrink root in y,k by powers of 2 is done by X leaves */ok=rec2(H,c,P,false,0,o);}
 if(ok){printf("R %d %.17g %.17g %.17g %.17g %d %d\n",reg,r1,r2,u1,u2,P.a1,P.a2);for(auto&t:o)fputs(t.c_str(),stdout);fflush(stdout);return;}
 nleaf=nl;if(dep>=DM){fprintf(stderr,"FAIL reg%d rho %.5f %.5f u %.5g %.5g\n",reg,r1,r2,u1,u2);NF++;return;}
 D0 wr=(r2-r1)/.05,wu=reg==1?(u2-u1)/.012:(reg==2?(u2-u1)/2:log(u2/u1)/.3);if(wr>wu){D0 m=.5*(r1+r2);rec1(r1,m,u1,u2,reg,dep+1);rec1(m,r2,u1,u2,reg,dep+1);}else{D0 m=.5*(u1+u2);rec1(r1,r2,u1,m,reg,dep+1);rec1(r1,r2,m,u2,reg,dep+1);}}
// ---- checker
static D0 WC=1e9;static long nl=0,nx=0,nbad=0;
static bool chk(Cell c,Par P,int dep){char l[600];if(!fgets(l,600,stdin)||dep>40)return false;if(l[0]=='X'){nx++;return outside(P,c);}
 if(l[0]=='S'){int d=atoi(l+2);if(d!=2&&d!=3)return false;D0*f=d==2?c.y:c.k;D0 m=.5*(f[0]+f[1]);bool ok=true;for(int h=0;h<2;h++){Cell q=c;(d==2?q.y:q.k)[1-h]=m;ok=chk(q,P,dep+1)&&ok;}return ok;}
 if(l[0]!='L'||sscanf(l+1,"%lf %lf %lf %lf %lf %d %d %d %d %lf %lf %lf %d %d",&P.c0,&P.lam,&P.n,&P.s,&P.th,&P.b1,&P.b2,&P.c1,&P.c2,&P.db,&P.dc,&P.rt,&P.hop,&P.ze)!=14)return false;nl++;int nT=T.size();for(int i:{P.b1,P.b2,P.c1,P.c2})if(i<0||i>=nT||(c.reg==1&&T[i].k>0)||(c.reg!=1&&!(T[i].um>=c.u[1])))return false;
 if(!(P.db>1e-4&&P.dc>1e-4&&T[P.b1].r<=(I(c.r[0])-I(P.db)).lo&&T[P.b2].r>=(I(c.r[1])-I(P.db)).hi&&T[P.c1].r<=(I(c.r[0])+I(P.dc)).lo&&T[P.c2].r>=(I(c.r[1])+I(P.dc)).hi))return false;if(!parok(P)||P.hop<0||P.hop>2||P.ze<0||P.ze>3)return false;if(c.reg==1&&c.u[0]==0&&P.th!=0)return false;if(c.reg==2&&P.th!=1)return false;
 D0 w=evalc<I>(P,c,MAR,false);if(!(w>1e-8)){nbad++;return false;}
 // constant: n0 >= val/(l0+3 lQ)
 D0 l0,lq;if(P.th==1){l0=1-P.c0;lq=max(0.,(DM_==3?1./3:0.)-P.c0);}else{I n(P.n),s(P.s);auto f=[&](I C){I e=C-I(P.c0);return (I(2)*(n-s)-I(2)*Sq((n-e)*(n-I(2)*s))).hi;};l0=f(I(1));I QC=DM_==3?I(1)/I(3):I(0);I e3=QC-I(P.c0);lq=(s*s+e3*(n-I(2)*s)).hi<=0?0:max(0.,f(QC));}
 if(l0>0)WC=min(WC,MAR/(l0+3*lq)*(1-1e-12));else if(lq>0)return false;return true;}
int main(int ac,char**av){FILE*f=fopen(av[2],"r");Bin b;while(fscanf(f,"%lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf %lf",&b.C1,&b.C2,&b.cb1,&b.cb2,&b.r1,&b.r2,&b.rb1,&b.rb2,&b.vol,&b.wb1,&b.wb2,&b.w1,&b.w2)==13)B.push_back(b);fclose(f);f=fopen(av[3],"r");S3 s;while(fscanf(f,"%lf %lf %lf %lf",&s.r,&s.g,&s.k,&s.um)==4)T.push_back(s);fclose(f);MAR=atof(av[4]);
 if(av[1][0]=='V'){for(int a=5;a+1<ac;a+=2){D0 r=atof(av[a]),U=atof(av[a+1]);auto H=hullix(U,0,U);Par P;memset(&P,0,sizeof P);D0 e;if(!pairfor(H,r,r,U,0,P.a1,P.a2,e))continue;P.b1=P.c1=P.a1;P.b2=P.c2=P.a2;P.db=P.dc=1;D0 wv=1e9,W[4]={0};Par WP=P;D0 kM=min(.4,(T2*r+e)/U);bool warm=false;
  for(int i=0;i<=9;i++)for(int j=0;j<=5;j++){D0 k=kM*pow(i/9.,2.2),yM=T2*r+e-U*k;if(yM<0)continue;D0 y=yM*pow(j/5.,2.5);Cell c;c.reg=0;c.r[0]=c.r[1]=r;c.u[0]=c.u[1]=U;c.y[0]=c.y[1]=y;c.k[0]=c.k[1]=k;D0 G=(U*k+y-e)/T2;if(G>min(r,1-r+3*k+2*sqrt(2*k*r)))continue;Par Q=WP;statesB(H,c,Q);opts(Q,c);D0 v=-1e9;if(warm)v=optim(Q,c,false,true,wv,12);if(v<wv){Par Q2=Q;Q2=WP;statesB(H,c,Q2);opts(Q2,c);D0 v2=optim(Q2,c,true,true,1e9,30);if(v2>v){v=v2;Q=Q2;}}if(v<wv){wv=v;WP=Q;warm=true;W[0]=y;W[1]=k;W[2]=G;}}
  printf("rho %.4f U %g worst/rho %.5f at y %.3f k2 %.5f G %.3f | c0 %.3f lam %.3f n %.2f s %.2f th %.3f\n",r,U,wv/r,W[0],W[1],W[2],WP.c0,WP.lam,WP.n,WP.s,WP.th);fflush(stdout);}return 0;}
 if(av[1][0]=='W'){for(int a=5;a+1<ac;a+=2){D0 r=atof(av[a]),U=atof(av[a+1]);auto H=hullix(U,0,U);Par P;memset(&P,0,sizeof P);D0 e;if(!pairfor(H,r,r,U,0,P.a1,P.a2,e))continue;P.b1=P.c1=P.a1;P.b2=P.c2=P.a2;P.db=P.dc=1;D0 wv=1e9,wk=0;Par WP=P;
  for(int i=-6;i<=9;i++){D0 k=12/U/U*pow(1.13,i);Cell c;c.reg=0;c.r[0]=c.r[1]=r;c.u[0]=c.u[1]=U;c.y[0]=c.y[1]=0;c.k[0]=c.k[1]=k;D0 G=(U*k-e)/T2;if(G<0||G>min(r,1-r+3*k+2*sqrt(2*k*r)))continue;Par Q=P;statesB(H,c,Q);opts(Q,c);D0 v=optim(Q,c,true,true,1e9,60);{Par Q2=Q;D0 v2=optim(Q2,c,false,true,1e9,60);if(v2>v){v=v2;Q=Q2;}}if(v<wv){wv=v;WP=Q;wk=k;}}
  printf("rho %.4f U %g worst/rho %.5f k2U^2 %.2f e %.4f | c0 %.3f lam %.3f n %.2f s %.2f th %.3f\n",r,U,wv/r,wk*U*U,e,WP.c0,WP.lam,WP.n,WP.s,WP.th);fflush(stdout);}return 0;}
 if(av[1][0]=='G'){rec1(atof(av[6]),atof(av[7]),atof(av[8]),atof(av[9]),atoi(av[5]),0);fprintf(stderr,"RESULT leaves %ld fails %d evals %ld\n",nleaf,NF,nev);return 0;}
 char l[600];long nr=0,bad=0;while(fgets(l,600,stdin)){Cell c;Par P;memset(&P,0,sizeof P);if(l[0]!='R'||sscanf(l+1,"%d %lf %lf %lf %lf %d %d",&c.reg,&c.r[0],&c.r[1],&c.u[0],&c.u[1],&P.a1,&P.a2)!=7){printf("format\n");return 1;}int nT=T.size();if(P.a1<0||P.a2<0||P.a1>=nT||P.a2>=nT||!(T[P.a1].r<=c.r[0]&&T[P.a2].r>=c.r[1]&&c.r[0]<c.r[1]&&c.u[0]<c.u[1])||(c.reg==1&&(T[P.a1].k>0||T[P.a2].k>0))||(c.reg!=1&&!(T[P.a1].um>=c.u[1]&&T[P.a2].um>=c.u[1]))||c.reg<0||c.reg>2||!(c.u[0]>=0)||(!c.reg&&!(c.u[0]>0))){bad++;}
  c.y[0]=c.k[0]=0;c.y[1]=up(T2*c.r[1]);c.k[1]=c.reg?up(T2*c.r[1]):up(up(T2*c.r[1])/c.u[0]);nr++;printf("B %d %.17g %.17g %.17g %.17g\n",c.reg,c.r[0],c.r[1],c.u[0],c.u[1]);if(!chk(c,P,0)){bad++;printf("REFUSED %s",l);break;}}
 printf("RESULT %s roots %ld leaves %ld outside %ld refused %ld constant n0>=%.6g rho\n",(bad||!nr)?"NOT PROVED":"PROVED",nr,nl,nx,bad,WC);}
