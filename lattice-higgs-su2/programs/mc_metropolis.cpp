// Second, separately written program: Metropolis with ALL fields and no gauge fixing, d = 4, torus L^3 x T.
// Fields: U_b in SU(2), phi_x in C^2 (as a quaternion), B_b real (only if betaY > 0).
// Weight exp(-E), E = beta sum_p s(U_p) + (betaY/2) sum_p (dB)_p^2 + (beta m2/2) sum_{(x,y)} |phi_x - U phi_y e^{iB}|^2
//                     + beta lam sum_x (|phi_x|^2 - 1)^2 ;   lam < 0: fixed length |phi_x| = 1.
// Only gauge invariant quantities are measured.  Floating point, statistical errors: an illustration, not a part of the proofs.
// usage: mc_metropolis beta betaY m2 lam L T sweeps seed
//
// The line "H" (correlation of |phi|^2) is printed in two ways:
//   H      connected with the mean over the whole run (correct estimator);
//   H old  connected with the mean of each single configuration.  This estimator is biased: it subtracts in addition the variance of
//          that mean, a constant independent of the distance.  An earlier version of this program used it and gave M(0,1) = 1.82(11)
//          for beta = 16, lam = 0.25, far from the tree value 1.317.  "tree old" is what the bias makes of the tree-level correlation.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
using namespace std; typedef double D; typedef unsigned long long u64; u64 st0,st1;
static inline D rnd(){u64 a=st0,b=st1;st0=b;a^=a<<23;st1=a^b^(a>>17)^(b>>26);return ((st1+b)>>11)*0x1.0p-53;}
struct H{D w,x,y,z;};
static H operator*(H p,H q){return{p.w*q.w-p.x*q.x-p.y*q.y-p.z*q.z,p.w*q.x+p.x*q.w+p.y*q.z-p.z*q.y,p.w*q.y-p.x*q.z+p.y*q.w+p.z*q.x,p.w*q.z+p.x*q.y-p.y*q.x+p.z*q.w};}
static H bar(H q){return{q.w,-q.x,-q.y,-q.z};}
static D dot(H p,H q){return p.w*q.w+p.x*q.x+p.y*q.y+p.z*q.z;}
static H ph(D t){return{cos(t),0,0,sin(t)};}
int n[4],V; D be,bY,m2,lam; vector<H>U,P; vector<D>B;
int nb(int s,int d,int e){int c[4];for(int i=3;i>=0;i--){c[i]=s%n[i];s/=n[i];}c[d]=(c[d]+e+n[d])%n[d];return((c[0]*n[1]+c[1])*n[2]+c[2])*n[3]+c[3];}
int main(int argc,char**v){
 if(argc<9){puts("usage: mc_metropolis beta betaY m2 lam L T sweeps seed");return 1;}
 be=atof(v[1]);bY=atof(v[2]);m2=atof(v[3]);lam=atof(v[4]);int L=atoi(v[5]);n[0]=atoi(v[6]);n[1]=n[2]=n[3]=L;int N=atoi(v[7]);
 st0=88172645463325252ULL+atoi(v[8])*7919;st1=st0*2654435761ULL+1;for(int i=0;i<50;i++)rnd();
 V=n[0]*L*L*L;U.assign(4*V,H{1,0,0,0});P.assign(V,H{1,0,0,0});B.assign(4*V,0);vector<int>F(4*V),G(4*V);
 for(int s=0;s<V;s++)for(int d=0;d<4;d++){F[4*s+d]=nb(s,d,1);G[4*s+d]=nb(s,d,-1);}
 D dU=1.2/sqrt(be),dB=bY>0?1.0/sqrt(bY):0,dP=1.2/sqrt(be*(4*m2+1));long aU=0,aP=0,tr=0;int T=n[0],K=N/10,NB=20;
 const int Q=4; // W1W2, W3, |phi|^2 raw second moment around 1, |phi|^2 with the mean of the single configuration
 vector<vector<D>>g(NB,vector<D>(Q*(T/2+1),0));vector<D>cn(NB,0),SF(NB,0),mH(NB,0);
 for(int it=0;it<N;it++){
  for(int s=0;s<V;s++){
   for(int d=0;d<4;d++){int l=4*s+d,sf=F[l];H A{0,0,0,0};D bs=0;
    for(int e=0;e<4;e++)if(e!=d){int a=F[4*s+e],q=G[4*s+e];
     H t1=U[4*s+e]*U[4*a+d]*bar(U[4*sf+e]);H t2=bar(U[4*q+e])*U[4*q+d]*U[4*F[4*q+d]+e];
     A={A.w+t1.w+t2.w,A.x+t1.x+t2.x,A.y+t1.y+t2.y,A.z+t1.z+t2.z};
     bs+=B[4*s+e]+B[4*a+d]-B[4*sf+e]-B[4*q+e]+B[4*q+d]+B[4*F[4*q+d]+e];}
    H hp=P[s]*bar(P[sf]*ph(B[l])); H S{A.w+m2*hp.w,A.x+m2*hp.x,A.y+m2*hp.y,A.z+m2*hp.z};
    for(int h=0;h<3;h++){H r{1,dU*(rnd()-.5)*2,dU*(rnd()-.5)*2,dU*(rnd()-.5)*2};D z=1/sqrt(dot(r,r));r={r.w*z,r.x*z,r.y*z,r.z*z};
     H u=r*U[l];D de=-be*(dot(u,S)-dot(U[l],S));if(de<=0||rnd()<exp(-de)){U[l]=u;aU++;}tr++;}
    if(bY>0){H w=U[l]*P[sf];for(int h=0;h<2;h++){D b=B[l]+dB*(rnd()-.5)*2;
     D de=bY*(3*(b*b-B[l]*B[l])-(b-B[l])*bs)-be*m2*(dot(P[s],w*ph(b))-dot(P[s],w*ph(B[l])));if(de<=0||rnd()<exp(-de))B[l]=b;}}}
   H S{0,0,0,0};
   for(int d=0;d<4;d++){H a=U[4*s+d]*P[F[4*s+d]]*ph(B[4*s+d]);int q=G[4*s+d];H b=bar(U[4*q+d])*P[q]*ph(-B[4*q+d]);S={S.w+a.w+b.w,S.x+a.x+b.x,S.y+a.y+b.y,S.z+a.z+b.z};}
   for(int h=0;h<2;h++){H p{P[s].w+dP*(rnd()-.5)*2,P[s].x+dP*(rnd()-.5)*2,P[s].y+dP*(rnd()-.5)*2,P[s].z+dP*(rnd()-.5)*2};
    D r0=dot(P[s],P[s]),r1=dot(p,p);if(lam<0){D z=1/sqrt(r1);p={p.w*z,p.x*z,p.y*z,p.z*z};r1=1;}
    D de=be*(m2*4*(r1-r0)-m2*(dot(p,S)-dot(P[s],S)));if(lam>=0)de+=be*lam*((r1-1)*(r1-1)-(r0-1)*(r0-1));
    if(de<=0||rnd()<exp(-de)){P[s]=p;aP++;}}}
  if(it<K)continue;int k=min(NB-1,(int)((long)(it-K)*NB/(N-K)));cn[k]++;vector<D>O(T*10,0);
  for(int s=0;s<V;s++){int t=s/(L*L*L);
   for(int d=1;d<4;d++){H w=bar(P[s])*U[4*s+d]*P[F[4*s+d]]*ph(B[4*s+d]);O[t*10+3*(d-1)]+=w.x;O[t*10+3*(d-1)+1]+=w.y;O[t*10+3*(d-1)+2]+=w.z;}
   O[t*10+9]+=dot(P[s],P[s])-1;}
  D mO=0;for(int t=0;t<T;t++)mO+=O[t*10+9]/T;mH[k]+=mO;
  for(int e=0;e<=T/2;e++){D a=0,b=0,z=0,y=0;
   for(int t=0;t<T;t++){int u=(t+e)%T;for(int j=0;j<9;j++)(j%3==2?b:a)+=O[t*10+j]*O[u*10+j];z+=O[t*10+9]*O[u*10+9];y+=(O[t*10+9]-mO)*(O[u*10+9]-mO);}
   g[k][Q*e]+=a/(6.*V);g[k][Q*e+1]+=b/(3.*V);g[k][Q*e+2]+=z/V;g[k][Q*e+3]+=y/V;}
  if(bY>0)for(int j=1;j<4;j++){D re=0,im=0;for(int s=0;s<V;s++){int t=s/(L*L*L);D f=B[4*s]+B[4*F[4*s]+j]-B[4*F[4*s+j]]-B[4*s+j];re+=f*cos(2*M_PI*t/T);im+=f*sin(2*M_PI*t/T);}SF[k]+=(re*re+im*im)/V/3;}}
 D M=2*asinh(sqrt(m2)/2),mH2=8*lam/m2,MH=lam>0?2*asinh(sqrt(mH2)/2):0;D C=0;for(D x:cn)C+=x;D L3=L*L*L;
 printf("beta %g betaY %g m2 %g lam %g L %d T %d N %d | acc U %.2f P %.2f | tree M_W %.4f M_H %.4f\n",be,bY,m2,lam,L,T,N,(D)aU/tr,(D)aP/(2.*V*N),M,MH);
 auto me=[&](D a,D b,int d){D lo=1e-4,hi=8;for(int i=0;i<70;i++){D x=(lo+hi)/2;(cosh(x*(T/2.-d-1))/cosh(x*(T/2.-d))>b/a?lo:hi)=x;}return(lo+hi)/2;};
 const char*nm[4]={"W12","W3","H","H old"};
 for(int q=0;q<4;q++){if(q>=2&&lam<0)continue;printf(" %-6s",nm[q]);
  for(int e=0;e<3&&e<T/2;e++){D A=0,Bb=0,S1=0;for(int k=0;k<NB;k++){A+=g[k][Q*e+q];Bb+=g[k][Q*(e+1)+q];S1+=mH[k];}
   D mu=0,er=0,g0m=0;vector<D>j(NB);
   for(int k=0;k<NB;k++){D c1=C-cn[k],x=(A-g[k][Q*e+q])/c1,y=(Bb-g[k][Q*(e+1)+q])/c1;if(q==2){D z=(S1-mH[k])/c1;x-=z*z/L3;y-=z*z/L3;}
    g0m+=x/NB;j[k]=(x>0&&y>0&&y<x)?me(x,y,e):NAN;mu+=j[k]/NB;}
   for(D x:j)er+=(x-mu)*(x-mu);
   if(std::isnan(mu))printf("  M(%d,%d) unusable",e,e+1);else printf("  M(%d,%d) %.4f(%.4f)",e,e+1,mu,sqrt(er*(NB-1)/NB));
   if(e==0)printf(" beta*g(0) %.4f",be*g0m);}
  puts("");}
 if(lam>0){vector<D>c(T);D z=0;for(int d=0;d<T;d++){c[d]=cosh(MH*(T/2.-d))/(2*sinh(MH)*sinh(MH*T/2.))*4/m2;z+=c[d]/T;}
  printf(" tree   H beta*g(0) %.4f  M(0,1) %.4f | tree old: beta*g(0) %.4f  M(0,1) %.4f  g(2) %s\n",c[0],me(c[0],c[1],0),c[0]-z,me(c[0]-z,c[1]-z,0),c[2]-z<0?"negative (unusable)":"positive");}
 if(bY>0){D A=0,er=0;for(D x:SF)A+=x;vector<D>j(NB);D mu=0;for(int k=0;k<NB;k++){j[k]=(A-SF[k])/(C-cn[k]);mu+=j[k]/NB;}for(D x:j)er+=(x-mu)*(x-mu);
  D k2=4*pow(sin(M_PI/T),2);
  printf(" <|F(k)|^2> smallest k (k^2=%.4f): %.5f(%.5f)  tree, massless field %.5f  for a field of mass^2 m2: %.5f\n",k2,mu,sqrt(er*(NB-1)/NB),(k2+m2)/((be+bY)*(k2+m2)-be*k2),k2/(k2+m2)/bY);}
 puts("RESULT ok");
}
