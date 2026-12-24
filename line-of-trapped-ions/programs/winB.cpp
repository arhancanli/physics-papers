// Program B for the window inequality (W) outside the cube |d-1|<=2^-15 (inside: winlocalB.py).   usage: winB CERTFILE
// Written separately from program A (winA.cpp). Differences: dyadic boxes in [0,8]^5; the one-dimensional functions of a single gap are bounded by the MEAN VALUE THEOREM
// with an enclosure of the derivative over the whole box (no second derivatives, so no curvature can be booked with a wrong sign); multipliers are defined by their
// stationary points, so no cube roots occur; positive definiteness by a floating point Cholesky factorisation with a proved shift.
#include "ball.h"
using std::vector; using std::max; using std::min;
const int m=6,n=5,KM=4; Ball C[m][m],Nn[n][n],T1[n][8],T2[n-1][3],A0[m][m]; double fA0[m][m];
const Ball t0=dec("0.001"),kap=dec("0.0019"),vB=dec("0.010"),half(.5); const double SG=0x1p-15;   // kap=cF/5+t0, vB=cB/5+t0 (cF=.0045, cB=.045)
struct Win:Opt<m,KM>{double D[m][m],cf[::n];bool lin[::n];void phi(int i,int j,double s,double&f,double&f1,double&f2)const override{double c=C[i][j].m,q=max(D[i][j]*D[i][j]+s,1e-10),r=std::sqrt(q);f=c/r;f1=-.5*c/(q*r);f2=.75*c/(q*q*r);
  if(j==i+1){f+=cf[i]*s;f1+=cf[i];double k=kap.m;if(lin[i]){f-=4*k*s;f1-=4*k;}else if(s<2){f-=k*s*s;f1-=2*k*s;f2-=2*k;}else{f-=k*(4*s-4);f1-=4*k;}}}} opt;
struct Box{unsigned k[n];unsigned char lev[n];float y[m][KM];unsigned char dim;};
static Ball bh(double s){Ball x(s);return s<=2?x*x:Ball(4)*x-Ball(4);} static Ball bdh(double s){return s<=2?Ball(2*s):Ball(4);}   // h and h'
static Ball rad3(Ball c,double D,double s,Ball&r){Ball q=Ball(D)*Ball(D)+Ball(s);double z=std::sqrt(q.m);r=Ball(z,(q.r/z+z*2*U)*GR);return c*inv(r*q);}  // r=sqrt(D^2+s) and c/r^3
// slope(D,s)=c/(2r^3)+k h'(s): strictly decreasing in s and in D; the minimiser s*(D) solves slope=m (or s*=0 if slope(D,0)<=m)
static Ball slope(Ball c,Ball k,double D,double s){Ball r;if(D==0&&s==0)return Ball(0,INFINITY);return half*rad3(c,D,s,r)+k*bdh(s);}
static double solve(double c,double k,double D,double mm){auto f=[&](double s){double q=D*D+s;return .5*c/(q*std::sqrt(q))+k*(s<=2?2*s:4)-mm;};if(D>0&&f(0)<=0)return 0;double lo=0,hi=1;while(f(hi)>0&&hi<1e9)hi*=2;for(int i=0;i<70&&hi-lo>1e-16*hi;i++){double z=.5*(lo+hi);(f(z)>0?lo:hi)=z;}return .5*(lo+hi);}
struct Cert{double p[m][m],s0[n];};
static bool verify(const double*d,const double*h,const Cert&w,double&low,double*score){
  Ball val(0),sec(0),g[n],A[m][m];for(int i=0;i<m;i++)for(int j=0;j<m;j++)A[i][j]=A0[i][j];
  auto take=[&](int p,int q,Ball mu){A[p][p]=A[p][p]-mu;A[q][q]=A[q][q]-mu;A[p][q]=A[p][q]+mu;A[q][p]=A[q][p]+mu;};
  Ball rng[n];
  for(int p=0;p<m;p++)for(int q=p+1;q<m;q++){int j=q-p;double D=0,H=0;for(int k=p;k<q;k++){D+=d[k];H+=h[k];}Ball c=C[p][q],bD(D);
    if(j>1){Ball z(w.p[p][q]),mu=half*c*z*z*z,t=z*bD,v1=Ball(1.5)*c*z-mu*bD*bD,g1=Ball(-2)*mu*bD,v2=c*inv(bD),g2=Ball(0)-v2*inv(bD),v,dv;take(p,q,mu);
      if(upper(t)<1){v=v1;dv=g1;}else if(lower(t)>1){v=v2;dv=g2;}else{v=join(v1,v2);dv=join(g1,g2);}
      val=val+v;for(int k=p;k<q;k++)g[k]=g[k]+dv;if(!((D-H)*w.p[p][q]>1+1e-12))sec=sec+mu*Ball(H)*Ball(H);}   // phi+mu D^2 is convex
    else{double lo=d[p]-h[p],hi=d[p]+h[p],s=w.s0[p];bool L=hi<=1;Ball e0(L?1-d[p]:0),dl(0,L?h[p]:0),t5=L?T1[p][4]:Ball(0),t6=L?T1[p][5]:Ball(0);
      Ball x=Ball(hi)*Ball(hi)+Ball(2);double sx=std::sqrt(x.m)*(1+1e-14);bool lin=!(upper(Ball(2)*kap*x*x*Ball(sx))<=lower(Ball(.74)*c));Ball k=lin?Ball(0):kap,off=lin?Ball(4)*kap:Ball(0);   // 4s>=h(s)
      Ball r,m0=half*rad3(c,d[p],s,r)+k*bdh(s);if(!(m0.r<1e200))return false;      // effective multiplier: s is the exact minimiser at the centre (convex in s)
      take(p,q,m0+off-t5*e0-t6*e0*e0);val=val+c*inv(r)+m0*Ball(s)-k*bh(s);
      Ball mr=m0+t5*dl+t6*dl*(Ball(2)*e0+dl);double ml=lower(mr),mu=upper(mr);if(!(ml-4*upper(k)>1e-9))return false;    // range of the multiplier over the box
      double sH=solve(c.m,k.m,lo,ml),sL=solve(c.m,k.m,hi,mu);sH=sH*(1+1e-10)+1e-13;for(int t=0;!(upper(slope(c,k,lo,sH))<=ml);t++){sH=sH*(1+1e-7)+1e-9;if(t>60)return false;}
      sL=sL*(1-1e-10)-1e-13;if(!(sL>0&&lower(slope(c,k,hi,sL))>=mu))sL=0;
      // F(d)=c d/r^3 at the minimiser: F<=2d(m-k h'(s)) always, with equality if s>0
      Ball rh;Ball ch=rad3(c,hi,sH,rh);double Fl=lower(Ball(lo)*ch),Fu=upper(Ball(2*hi)*(Ball(mu)-k*bdh(sL)));if(lo*lo+sL>0){Ball rl;Fu=min(Fu,upper(Ball(hi)*rad3(c,lo,sL,rl)));}
      if(sL>0)Fl=max(Fl,lower(Ball(2*lo)*(Ball(ml)-k*bdh(sH))));if(!(Fl<=Fu))return false;
      rng[p]=rng[p]-between(Fl,Fu)-(t5+Ball(2)*t6*(e0+dl))*between(sL,sH);}
    val=val+c*(Ball(-2)*inv(Ball(j))+bD*inv(Ball(j*j)));for(int k=p;k<q;k++)g[k]=g[k]+c*inv(Ball(j*j));}
  if(!posdef<m>(m,A))return false;
  for(int p=0;p<n;p++){Ball a1=T1[p][0]-t0,a2=T1[p][1],a3=T1[p][2],a4=T1[p][3]-t0;if(d[p]<1){Ball e(1-d[p]),D(0,h[p]),E=e+D;val=val+e*e*(a1+e*(a2+e*a3));Ball P=e*(Ball(2)*a1+e*(Ball(3)*a2+e*Ball(4)*a3));
      rng[p]=rng[p]-P-D*(Ball(2)*a1+Ball(3)*a2*(E+e)+Ball(4)*a3*(E*E+E*e+e*e));}
    else{Ball f(d[p]-1);val=val+a4*f*f*inv(Ball(d[p]));auto q=[&](double z){return a4*(Ball(1)-inv(Ball(z))*inv(Ball(z)));};rng[p]=rng[p]+join(q(d[p]-h[p]),q(d[p]+h[p]));}}
  for(int p=0;p+1<n;p++){double z=1-.5*(d[p]+d[p+1]),hh=.5*(h[p]+h[p+1]),e=max(0.,z);Ball E=between(max(0.,z-hh),max(0.,z+hh));val=val+Ball(e)*Ball(e)*(T2[p][0]+T2[p][1]*Ball(e));Ball q=Ball(-1)*E*(T2[p][0]+Ball(1.5)*T2[p][1]*E);rng[p]=rng[p]+q;rng[p+1]=rng[p+1]+q;}
  Ball tot=val-sec;for(int k=0;k<n;k++){Ball q=g[k]+rng[k];score[k]=h[k]*(mag(q)+4*h[k]*.2);tot=tot-Ball(mag(q))*Ball(h[k]);}low=lower(tot);return low>0;}
int main(int ac,char**av){if(ac<2)return 2;FILE*f=fopen(av[1],"r");char w[64];auto rd=[&]{if(!f||fscanf(f,"%63s",w)!=1)exit(2);return dec(w);};
  for(int i=0;i<m;i++)for(int j=0;j<m;j++)C[i][j]=rd();for(int i=0;i<n;i++)for(int j=0;j<n;j++)Nn[i][j]=rd();for(int i=0;i<n;i++)for(int j=0;j<8;j++)T1[i][j]=rd();for(int i=0;i<n-1;i++)for(int j=0;j<3;j++)T2[i][j]=rd();
  bool ok=true; // exact checks of the table in units of 10^-6: symmetry, sums
  {auto u=[&](Ball b){double z=std::round(b.m*1e6);ok&=fabs(b.m*1e6-z)<1e-6;return(long)z;};for(int i=0;i<m;i++)for(int j=0;j<m;j++)ok&=u(C[i][j])==u(C[j][i])&&u(C[i][j])==u(C[m-1-i][m-1-j]);for(int j=1;j<m;j++){long s=0;for(int p=0;p+j<m;p++)s+=u(C[p][p+j]);ok&=s==1000000;}
   for(int i=0;i<n;i++)for(int j=0;j<n;j++)ok&=u(Nn[i][j])==u(Nn[j][i])&&u(Nn[i][j])==u(Nn[n-1-i][n-1-j]);for(int j=0;j<8;j++){long s=0;for(int p=0;p<n;p++){s+=u(T1[p][j]);ok&=u(T1[p][j])==u(T1[n-1-p][j]);if(j>5)ok&=u(T1[p][j])==0;}ok&=s==0;}
   for(int j=0;j<3;j++){long s=0;for(int p=0;p<n-1;p++){s+=u(T2[p][j]);ok&=u(T2[p][j])==u(T2[n-2-p][j]);if(j>1)ok&=u(T2[p][j])==0;}ok&=s==0;}}printf("table: symmetric, sums 1 and 0, exact: %d\n",ok);
  for(int a=0;a<n;a++)for(int b=0;b<n;b++)for(int x=0;x<2;x++)for(int y=0;y<2;y++)A0[a+x][b+y]=A0[a+x][b+y]+(a==b?Nn[a][b]-vB:Nn[a][b]);
  for(int p=0;p<m;p++)for(int q=p+1;q<m;q++){int j=q-p;Ball z=half*C[p][q]*inv(Ball(j*j*j));A0[p][p]=A0[p][p]+z;A0[q][q]=A0[q][q]+z;A0[p][q]=A0[p][q]-z;A0[q][p]=A0[q][p]-z;}
  for(int i=0;i<m;i++)for(int j=0;j<m;j++)fA0[i][j]=A0[i][j].m;double ma=1e9;{double ev[m],V[m][m];jacobi<m>(m,fA0,ev,V);for(int i=0;i<m;i++)ma=min(ma,ev[i]);}
  // d_p>=8: the derivative in d_p is at least sum_{pairs containing the gap p} c(1/j^2-1/64)-max(0,t0-T1_p3) > 0
  for(int k=0;k<n;k++){Ball s(0);for(int p=0;p<=k;p++)for(int q=k+1;q<m;q++)s=s+C[p][q]*(inv(Ball((q-p)*(q-p)))-Ball(1./64));Ball a=T1[k][3]-t0;if(a.m<0)s=s+a;ok&=lower(s)>0;}printf("growth beyond d=8: %d\n",ok);
  opt.n=m;for(int i=0;i<m;i++)for(int j=0;j<m;j++)opt.Q[i][j]=fA0[i][j];
  vector<Box>st;Box b;memset(&b,0,sizeof b);for(int i=0;i<m;i++)b.y[i][0]=(i%2?-1:1)*.3f;st.push_back(b);long nodes=0,cert=0,loc=0,mir=0,cnt[200]={0};bool fail=false;clock_t T=clock();
  auto closed=[&](const Box&b){int s=0;for(int k=0;k<n;k++)s+=b.lev[k];cnt[s]++;};
  while(!st.empty()){b=st.back();st.pop_back();nodes++;double d[n],h[n],D[m][m],score[n];int bk=-1;
    for(int k=0;k<n;k++){h[k]=std::ldexp(4.,-b.lev[k]);d[k]=(2.*b.k[k]+1)*h[k];if(d[k]-h[k]<1&&d[k]+h[k]>1)bk=k;}
    bool done=false;double low=-1;Box e=b;
    if(bk<0){double q=0;for(int k=0;k<n;k++)q=max(q,fabs(d[k]-1)+h[k]);if(q<=SG){loc++;closed(b);continue;}if(d[0]+h[0]<d[n-1]-h[n-1]){mir++;closed(b);continue;}
      // ---- witness
      double bn=0;for(int p=0;p<m;p++){double s=0;for(int r=p+1;r<m;r++){s+=d[r-1];D[p][r]=opt.D[p][r]=s;}}for(int p=0;p<n;p++){double z=max(0.,1-d[p]),x=(d[p]+h[p])*(d[p]+h[p])+2;bn=max(bn,fabs(d[p]-1));opt.cf[p]=z*(T1[p][4].m+z*T1[p][5].m);opt.lin[p]=!(2*kap.m*x*x*std::sqrt(x)*(1+1e-12)<=.74*C[p][p+1].m);}
      double Y[m][KM],mu[m][m],ny=0,ev[m],V[m][m],B[m][m];for(int i=0;i<m;i++)for(int c=0;c<KM;c++){Y[i][c]=b.y[i][c];ny+=Y[i][c]*Y[i][c];}if(ny<.01*bn||ny>30*bn+30)for(int i=0;i<m;i++){Y[i][0]=(i%2?-.5:.5)*std::sqrt(min(bn,.6));for(int c=1;c<KM;c++)Y[i][c]=0;}
      int K=max(1,(int)b.dim);Cert ct;double me=-1;
      for(int tr=0;tr<14;tr++){opt.newton(Y,K,40,1e-11);for(int i=0;i<m;i++)for(int j=0;j<m;j++)B[i][j]=fA0[i][j];
        for(int p=0;p<m;p++)for(int q=p+1;q<m;q++){double s=0;for(int c=0;c<K;c++){double z=Y[p][c]-Y[q][c];s+=z*z;}double r2=D[p][q]*D[p][q]+s,l=.5*C[p][q].m/(r2*std::sqrt(r2));if(q==p+1)l+=(opt.lin[p]?4:s<2?2*s:4)*kap.m-opt.cf[p];mu[p][q]=l;B[p][p]-=l;B[q][q]-=l;B[p][q]+=l;B[q][p]+=l;}
        jacobi<m>(m,B,ev,V);int t=0;for(int i=1;i<m;i++)if(ev[i]<ev[t])t=i;me=ev[t];if(me>-1e-9)break;
        int q=0;if(K<KM){q=K++;for(int i=0;i<m;i++)Y[i][q]=0;}else{double z=1e300;for(int c=0;c<KM;c++){double s=0;for(int i=0;i<m;i++)s+=Y[i][c]*Y[i][c];if(s<z){z=s;q=c;}}}double sz=min(.1,std::sqrt(-me));for(int i=0;i<m;i++)Y[i][q]+=sz*V[i][t];}
      double tol=max(1e-13,1e-9*bn*bn),eta=me<tol?(tol-me)/(ma-me):0;
      for(int p=0;p<m;p++)for(int q=p+1;q<m;q++){double l=mu[p][q]*(1-eta);if(q>p+1)ct.p[p][q]=cbrt(2*l/C[p][q].m);else{double k=opt.lin[p]?0:kap.m;ct.s0[p]=solve(C[p][q].m,k,d[p],l+opt.cf[p]-(opt.lin[p]?4*kap.m:0));}}
      for(int k=0;k<n;k++)score[k]=h[k];done=verify(d,h,ct,low,score);
      for(int i=0;i<m;i++)for(int c=0;c<KM;c++)e.y[i][c]=(float)Y[i][c];double z=0;for(int i=0;i<m;i++)for(int c=1;c<K;c++)z+=Y[i][c]*Y[i][c];e.dim=z<1e-12?1:K;
      if(done){cert++;closed(b);continue;}bk=0;for(int k=1;k<n;k++)if(score[k]>score[bk])bk=k;
      if(h[bk]<1e-7){printf("FAIL tiny box");for(int k=0;k<n;k++)printf(" %.7f",d[k]);printf(" low %.2e\n",low);fail=true;break;}}
    if(nodes%2000000==0){printf("nodes %ld certified %ld stack %zu time %.0f\n",nodes,cert,st.size(),(double)(clock()-T)/CLOCKS_PER_SEC);fflush(stdout);}
    e.lev[bk]++;e.k[bk]*=2;st.push_back(e);e.k[bk]++;st.push_back(e);}
  for(int s=199;s>0;s--){cnt[s-1]+=cnt[s]/2;if(cnt[s]%2)fail=true;}bool all=cnt[0]==1; // the shares of the closed boxes add up to 1 exactly
  printf("RESULT winB nodes=%ld certified=%ld cube=%ld mirror=%ld share_is_one=%d time=%.0fs %s\n",nodes,cert,loc,mir,all,(double)(clock()-T)/CLOCKS_PER_SEC,ok&&!fail&&st.empty()&&all?"PASS":"FAIL");}
