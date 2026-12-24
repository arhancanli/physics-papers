// PROGRAM B, multiple shooting: the unknowns are (ln Pc, ln Tc), the states at the nodes, (ln R, ln L).  Uses the integrator of star.cpp.
// Krawczyk test in all unknowns for all masses |M-M0|<=tau at once, in a box around the tangent line of the curve.
#define LIB
#include "star.cpp"
#include <ctime>
typedef std::vector<double> Vec;
struct Prob{ std::vector<double> xi,xo; double xf; int nx,na,nb,N_; // xi: first nx nodes in r^2 (MODE 0), the rest and xo and xf in ln T (MODE 1)
  void set(){na=xi.size();nb=xo.size();N_=4+4*(na+nb);} // unknown order: pc,tc,lR,lL, Yi(1..na), Yo(1..nb)
  int iy(int i,int c)const{return 4+4*i+c;} int oy(int i,int c)const{return 4+4*(na+i)+c;} };
struct Sys{ std::vector<I> F,FM; std::vector<std::vector<std::pair<int,I>>> J; std::vector<int> reg; std::vector<Ev> ev; I grc,Teff; int steps; std::vector<double> rough; };
static std::vector<double> CINV; // approximate inverse of the last Newton step
// evaluate F at U (M), DF and F_M over the box U+u'tau+v
static void evalsys(const Prob&P,const Vec&U,double M,const Vec&du,double tau,const Vec&v,Sys&S){ int N=P.N_; S.F.assign(N,I(0.0));S.FM.assign(N,I(0.0));S.J.assign(N,{});S.ev.clear();S.steps=0; int ri=0,ro=0;
  for(int side=0;side<2;side++){ int n=side?P.nb:P.na; const std::vector<double>&xs=side?P.xo:P.xi; int&reg=side?ro:ri; 
    for(int k=0;k<=n;k++){ Set s; for(auto&g:s.G)for(auto&q:g)q=I(0.0); double x,xe=k<n?xs[k]:P.xf; int base; Path pa; double h0;
      MODE=(side||k>=P.nx)?1:0;
      if(k==0){ int b=side?2:0; base=b; s.np=side?3:2; s.nz=3; s.G[0][0]=I(du[b]);s.G[1][0]=I(du[b+1]);s.G[0][1]=I(1.0);s.G[1][2]=I(1.0); if(side)s.G[2][0]=I(1.0); s.z[0]=sym(tau);s.z[1]=sym(v[b]);s.z[2]=sym(v[b+1]);
        if(side){x=surface(s,U[2],U[3],M,S.Teff);h0=1e-2;} else {x=centre(s,U[0],U[1],&S.grc);reg=CREG;h0=x*.2;} }
      else { base=side?P.oy(k-1,0):P.iy(k-1,0); s.np=4;s.nz=5; x=xs[k-1]; s.z[0]=sym(tau); I y[4],V[4][4]; for(int i=0;i<4;i++){y[i]=I(U[base+i]);s.G[i][0]=I(du[base+i]);s.G[i][i+1]=I(1.0);s.z[i+1]=sym(v[base+i]);for(int j=0;j<4;j++)V[i][j]=I(i==j?1.0:0.0);}
        if(!side&&k==P.nx){ // switch from r^2 to ln T: state (lnP,lnT,mu,la) at the node -> (lnP,r^2,mu,la) at ln T=t0 exact
          double t0=y[1].mid(); I yb[4]; for(int i=0;i<4;i++){yb[i]=y[i];for(int j=0;j<5;j++)yb[i]=yb[i]+s.G[i][j]*s.z[j];} I ts=yb[1]; yb[1]=I(x); I y0[4]={y[0],I(x),y[2],y[3]},y1[4],y2[4]; M4 A,At; tiny(t0,y0,y[1],y1,At); tiny(t0,yb,ts,y2,A); I f[4][K+3];for(int i=0;i<4;i++)f[i][0]=yb[i];EI.run(f,ts,0,0,false);
          for(int i=0;i<4;i++)for(int j=0;j<4;j++){I t(0.0);for(int q=0;q<4;q++){I d=(j==1)?-f[q][1]:I((q==j)?1.0:0.0);t=t+A.a[i][q]*d;}V[i][j]=t;} thinfrom(s,y1);finishset(s,4,V); x=t0; h0=.02; }
        else { thinfrom(s,y);finishset(s,4,V); h0=MODE?.02:min(fabs(xe-x)*.3,x*.2); } }
      if(MODE==0&&k==P.nx-1&&0){}
      advance(s,x,xe,reg,h0,pa,false); S.steps+=pa.steps; for(auto&e:pa.ev)S.ev.push_back(e);
      int row=k<n?(side?P.oy(k,0):P.iy(k,0)):0; double sg=(k==n&&side)?-1:1; int npu=k==0?2:4;
      for(int i=0;i<4;i++){ I f=s.thin(i); S.F[row+i]=S.F[row+i]+(sg>0?f:-f); if(k<n){S.F[row+i]=S.F[row+i]-I(U[row+i]);S.J[row+i].push_back({row+i,I(-1.0)});} for(int j=0;j<npu;j++){I w=s.V(i,j);S.J[row+i].push_back({base+j,sg>0?w:-w});} if(k==0&&side){I w=s.V(i,2);S.FM[row+i]=S.FM[row+i]+(sg>0?w:-w);} } } }
  if(ri!=ro)throw std::runtime_error("regimes differ at the match"); }
static bool invert(std::vector<double>&A,int n,std::vector<double>&B){ B.assign(n*n,0);for(int i=0;i<n;i++)B[i*n+i]=1; for(int c=0;c<n;c++){int p=c;for(int i=c;i<n;i++)if(fabs(A[i*n+c])>fabs(A[p*n+c]))p=i; if(A[p*n+c]==0)return false; if(p!=c)for(int j=0;j<n;j++){std::swap(A[c*n+j],A[p*n+j]);std::swap(B[c*n+j],B[p*n+j]);} double d=1/A[c*n+c];for(int j=0;j<n;j++){A[c*n+j]*=d;B[c*n+j]*=d;} for(int i=0;i<n;i++)if(i!=c){double f=A[i*n+c];if(f!=0)for(int j=0;j<n;j++){A[i*n+j]-=f*A[c*n+j];B[i*n+j]-=f*B[c*n+j];}} } return true; }
static void makeC(const Sys&S,int N,std::vector<double>&Ci){ std::vector<double> A(N*N,0.0); for(int i=0;i<N;i++)for(auto&q:S.J[i])A[i*N+q.first]+=q.second.mid(); if(!invert(A,N,Ci))throw std::runtime_error("singular"); }
struct Cell{ bool ok; Vec v,e; double emax,over; I L,R,Tc,Pc,rho,dL,dR,dT; std::vector<I> duM; Sys S; };
static void scales(const Prob&P,const Vec&U,Vec&w){ w.assign(P.N_,1.0); for(int k=0;k<P.na+P.nb;k++)for(int c=2;c<4;c++)w[4+4*k+c]=fabs(U[4+4*k+c]); for(int k=P.nx;k<P.na+P.nb;k++)w[4+4*k+1]=fabs(U[4+4*k+1]); }
// Krawczyk with given radii v; returns new radii K
static Cell kraw(const Prob&P,const Vec&U,double M,const Vec&du,double tau,const Vec&v){ Cell Q; int N=P.N_; evalsys(P,U,M,du,tau,v,Q.S); std::vector<double> Ci; if((int)CINV.size()==N*N)Ci=CINV; else makeC(Q.S,N,Ci);
  std::vector<I> g(N); for(int i=0;i<N;i++){g[i]=Q.S.FM[i];for(auto&q:Q.S.J[i])g[i]=g[i]+q.second*I(du[q.first]);}
  std::vector<I> E(N*N),CF(N),T(N); for(int i=0;i<N;i++){E[i*N+i]=I(1.0);} for(int k=0;k<N;k++)for(int i=0;i<N;i++){double cc=Ci[i*N+k];if(cc==0)continue; CF[i]=CF[i]+I(cc)*Q.S.F[k];T[i]=T[i]+I(cc)*g[k];for(auto&q:Q.S.J[k])E[i*N+q.first]=E[i*N+q.first]-I(cc)*q.second;}
  // E encloses I-C DF over the box v.  If r>b+|E|r (b=|C F|+|T|tau) and r<v: exactly one zero in v, and it lies in the box r (for each mass).
  // Uniqueness in v: two zeros differ by d with |d|<=|E||d|, and |E|r<r with r>0 forces d=0.
  Q.v=v; std::vector<double> aE(N*N); for(int i=0;i<N*N;i++)aE[i]=E[i].mag(); auto mul=[&](const Vec&r,int i){double s=0;const double*p=&aE[i*N];for(int j=0;j<N;j++)s=up(s+up(p[j]*r[j]));return s;};
  auto solve=[&](const Vec&b0,Vec&r)->bool{ r.resize(N);for(int i=0;i<N;i++)r[i]=b0[i]*1.05+1e-300; for(int it=0;it<400;it++){ Vec n(N);bool ok=true;for(int i=0;i<N;i++){double q=up(b0[i]+mul(r,i));if(!(q<r[i]))ok=false;n[i]=max(r[i],q*1.03+1e-300);} if(ok)return true; r=n; if(!(r[0]<1e3))return false; } return false; };
  Vec b0(N),r;for(int i=0;i<N;i++)b0[i]=up(CF[i].mag()+up(T[i].mag()*tau)); Q.ok=solve(b0,r); Q.emax=0; double ov=0; if(Q.ok){ for(int i=0;i<N;i++){ov=max(ov,r[i]/v[i]);if(!(r[i]<v[i]))Q.ok=false;Q.emax=max(Q.emax,mul(r,i)/r[i]);} } else ov=1e9; Q.over=ov; Q.e=r; if(!Q.ok)return Q;
  for(int it=0;it<40;it++){Vec n(N);for(int i=0;i<N;i++)n[i]=min(r[i],up(b0[i]+mul(r,i)));r=n;} Q.e=r;
  Vec t0(N),tt;for(int i=0;i<N;i++)t0[i]=T[i].mag(); if(!solve(t0,tt)){Q.ok=false;return Q;} for(int it=0;it<40;it++){Vec n(N);for(int i=0;i<N;i++)n[i]=min(tt[i],up(t0[i]+mul(tt,i)));tt=n;}
  Q.duM.resize(N);for(int i=0;i<N;i++)Q.duM[i]=I(du[i])+sym(tt[i]);
  I u[4];for(int i=0;i<4;i++)u[i]=I(U[i])+I(du[i])*sym(tau)+sym(Q.e[i]); Q.Pc=expi(u[0]);Q.Tc=expi(u[1]);Q.R=expi(u[2]);Q.L=expi(u[3]);{I T4=expi(u[1]*I(4.0));Q.rho=(Q.Pc-C.a3*T4)*C.cR/Q.Tc;} return Q; }

static const double RIN[]={.03,.045,.06,.075,.09,.105,.12,.135,.15,.165}; // r/Rsun, the last one is the switch to ln T
static double DTN=.05,DTI=.035; static int RSK=1; 
static void nodes(const double u[4],double M,Prob&P,Vec&U){ P.xi.clear();P.xo.clear(); double tf=15.55; P.xf=tf; { // nodes keep a distance from the edge of a convective core (found by a thin run)
    double rc=-1; { Set s;s.np=2;s.nz=0;I g; MODE=0; double x=centre(s,u[0],u[1],&g);int rg=CREG;Path p; advance(s,x,.02,rg,x*.2,p,false); for(auto&e:p.ev)if(e.from==1)rc=sqrt(e.x.mid()); }
    int nr=sizeof(RIN)/sizeof(double);double last=0;for(int i=0;i<nr;i++)if((nr-1-i)%RSK==0){double r=RIN[i]; if(rc>0&&fabs(r-rc)<.005)r=rc+.0055; if(r<last+.004)continue; last=r;P.xi.push_back(r*r);} } P.nx=P.xi.size(); std::vector<double> Yi,Yo,de; double g0;
  { Set s;s.np=2;s.nz=0;I g; MODE=0; double x=centre(s,u[0],u[1],&g);int rg=CREG;Path p; for(int k=0;k<P.nx;k++){advance(s,x,P.xi[k],rg,x*.2,p,false);x=P.xi[k];for(int i=0;i<4;i++)Yi.push_back(s.m[i]);} g0=x;
    MODE=1; double t=s.m[1]; I y[4]; for(int i=0;i<4;i++)y[i]=I(s.m[i]); y[1]=I(g0); I V[4][4]; Set q;q.nz=0; thinfrom(q,y);finishset(q,0,V); double tn=floor((t-.05)/.01)*.01; while(tn>tf+.03){ advance(q,t,tn,rg,.02,p,false); t=tn; P.xi.push_back(tn); for(int i=0;i<4;i++)Yi.push_back(q.m[i]); tn-=DTI; } }
  { Path pa; Set s;s.np=3;s.nz=0;I g; double x=surface(s,u[2],u[3],M,g); Set s2=s; int rg=0; advance(s2,x,13.5,rg,1e-2,pa,false); for(auto&e:pa.ev)de.push_back(log(e.T.mid())); rg=0; Path p; double t=x, tn=ceil((x+.04)/.01)*.01; while(tn<tf-.03){ bool ok=true; for(double e:de)if(fabs(tn-e)<.035)ok=false; if(ok){ advance(s,t,tn,rg,1e-2,p,false); t=tn; P.xo.push_back(tn); for(int i=0;i<4;i++)Yo.push_back(s.m[i]); tn+=DTN; } else tn+=.02; } }
  P.set(); U.assign(P.N_,0); for(int i=0;i<4;i++)U[i]=u[i]; for(size_t i=0;i<Yi.size();i++)U[4+i]=Yi[i]; for(size_t i=0;i<Yo.size();i++)U[4+Yi.size()+i]=Yo[i]; }
static double newton(const Prob&P,Vec&U,double M,Vec&du,int it){ int N=P.N_; Vec z(N,0.0); double e=0; du.assign(N,0.0); for(int k=0;k<=it;k++){ Sys S;evalsys(P,U,M,z,0,z,S); std::vector<double> &Ci=CINV;makeC(S,N,Ci); Vec d(N,0.0);du.assign(N,0.0);for(int i=0;i<N;i++)for(int j=0;j<N;j++){d[i]-=Ci[i*N+j]*S.F[j].mid();du[i]-=Ci[i*N+j]*S.FM[j].mid();} Vec w;scales(P,U,w);e=0;for(int i=0;i<N;i++)e=max(e,fabs(d[i])/w[i]); if(VERB)printf("  newton %d correction %.2e steps %d N=%d\n",k,e,S.steps,N); if(k<it||e>1e-11)for(int i=0;i<N;i++)U[i]+=d[i]; } return e; }
static void show(const Cell&Q){ pr("L",Q.L);pr("R",Q.R);printf("\n");pr("Tc",Q.Tc);pr("rhoc",Q.rho);pr("Pc",Q.Pc);printf("\n");pr("Teff",Q.S.Teff);pr("gradrad_c",Q.S.grc);printf("\n"); pr("dlnL/dM",Q.duM[3]);pr("dlnR/dM",Q.duM[2]);pr("dlnTc/dM",Q.duM[1]);printf("\n"); for(auto&k:Q.S.ev){printf("event %s ",k.from?"conv->rad":"rad->conv");pr("r",sqrti(k.x));pr("T",k.T);pr("m",k.m);printf("dg/dx=[%.4g,%.4g]\n",k.gp.lo,k.gp.hi);} }
// the solution at the exact mass Me inside the uniqueness box vb of a cell (centre U at mass Mu, tangent du): sharp enclosure of its 4 parameters
static void sharp(const Prob&P,const Vec&U,const Vec&du,double Mu,const Vec&vb,double Me,I enc[4]){ int N=P.N_; Vec X(N),d;for(int i=0;i<N;i++)X[i]=U[i]+du[i]*(Me-Mu); newton(P,X,Me,d,1); Vec w;scales(P,X,w);for(double&q:w)q*=1e-9; Cell Q=kraw(P,X,Me,d,0,w); if(!Q.ok)throw std::runtime_error("sharp"); for(int i=0;i<N;i++){I a=I(X[i])+sym(Q.e[i]),b=I(U[i])+I(du[i])*(I(Me)-I(Mu))+sym(vb[i]);if(!subset(a,b))throw std::runtime_error("sharp: not in the cell"); if(i<4)enc[i]=a;} }
// single shooting: is there exactly one solution with parameters in a box that contains both enclosures?
static bool same(double Me,const I a[4],const I b[4]){ double uu[4],z4[4]={0,0,0,0},J[4][4],Ci[4][4]; for(int i=0;i<4;i++)uu[i]=.5*(a[i].mid()+b[i].mid()); for(double rb=3e-9;rb<1e-7;rb*=2){ double rr[4]={rb,rb,rb,rb}; MODE=0; Res B=shoot(uu,Me,z4,0,rr,.09); for(int i=0;i<4;i++)for(int j=0;j<4;j++)J[i][j]=B.J[i][j].mid(); inv4(J,Ci); bool good=true; for(int i=0;i<4;i++){I s(0.0);for(int k=0;k<4;k++)s=s-I(Ci[i][k])*B.F[k];for(int j=0;j<4;j++){I q(i==j?1.0:0.0);for(int k=0;k<4;k++)q=q-I(Ci[i][k])*B.J[k][j];s=s+q*sym(rb);}if(!(s.mag()<rb))good=false; I bx=I(uu[i])+sym(rb); if(!subset(a[i],bx)||!subset(b[i],bx))good=false;} if(good)return true; } return false; }
static void edgeout(double M,const I e[4]){printf("EDGE M=%.17g",M);for(int i=0;i<4;i++)printf(" [%.17g,%.17g]",e[i].lo,e[i].hi);printf("\n");}
int main(int c,char**v){ // pieces X Z M lnPc lnTc lnR lnL [-d delta] [-t tau] [-curve Mend tau] [-v]
  double M=atof(v[3]),u[4];for(int i=0;i<4;i++)u[i]=atof(v[4+i]); double del=0,tau=0,Mend=0; int mode=0,nsub=1; for(int i=8;i<c;i++){ if(!strcmp(v[i],"-d"))del=atof(v[++i]);else if(!strcmp(v[i],"-t"))tau=atof(v[++i]);else if(!strcmp(v[i],"-curve")){Mend=atof(v[++i]);tau=atof(v[++i]);}else if(!strcmp(v[i],"-prof")){DXs=v[++i];Q0s=v[++i];}else if(!strcmp(v[i],"-sec")){mode=2;Mend=atof(v[++i]);tau=atof(v[++i]);}else if(!strcmp(v[i],"-walk")){mode=1;Mend=atof(v[++i]);tau=atof(v[++i]);nsub=atoi(v[++i]);}else if(!strcmp(v[i],"-nodes")){DTN=atof(v[++i]);DTI=atof(v[++i]);RSK=atoi(v[++i]);}else if(!strcmp(v[i],"-v"))VERB++;else if(!strcmp(v[i],"-tol"))TOL=atof(v[++i]);}
  if(DXs&&(tau>0||Mend>0)){printf("profile: only single stars\n");return 1;} setup(v[1],v[2]); try{
  if(Mend==0){ Prob P;Vec U,du,w; nodes(u,M,P,U); newton(P,U,M,du,2); scales(P,U,w); for(double&q:w)q*=del; clock_t t0=clock(); Cell Q=kraw(P,U,M,du,tau,w); printf("KRAWCZYK %d  N=%d delta=%.2e tau=%.2e  contraction %.3f  largest r/box %.2e  %.2fs\n",Q.ok,P.N_,del,tau,Q.emax,Q.over,double(clock()-t0)/CLOCKS_PER_SEC); if(Q.ok)show(Q); printf("u %.17g %.17g %.17g %.17g\n",U[0],U[1],U[2],U[3]); printf("RESULT %s pieces X=%s Z=%s M=%.6f delta=%g tau=%g\n",Q.ok?"True":"False",v[1],v[2],M,del,tau); return 0; }
  if(mode==1){ // walk: certified points at every mass M+k*dM
    double dM=tau; Vec U;Prob P;Vec du,w; double uu[4];for(int i=0;i<4;i++)uu[i]=u[i]; int n=(int)nearbyint(fabs((Mend-M)/dM)); double M0=M; double pre=M0; Vec dl(4,0.0); int sub=nsub;
    for(int k=0;k<=n;k++){ double Mk=M0+k*(Mend-M0)/n; Mk=nearbyint(Mk*1e6)/1e6; int ss=k?sub:1; double Ms=pre; for(int q=1;q<=ss;q++){ double Mq=q==ss?Mk:Ms+(Mk-Ms)*q/ss; for(int i=0;i<4;i++)uu[i]+=dl[i]*(Mq-pre); nodes(uu,Mq,P,U); newton(P,U,Mq,du,q==ss?3:2); for(int i=0;i<4;i++){uu[i]=U[i];dl[i]=du[i];} pre=Mq; }
      scales(P,U,w); for(double&q:w)q*=(del>0?del:1e-6); Cell Q=kraw(P,U,Mk,du,0,w); printf("POINT %s M=%.6f u %.17g %.17g %.17g %.17g\n",Q.ok?"True":"False",Mk,U[0],U[1],U[2],U[3]); if(Q.ok)show(Q); fflush(stdout); }
    printf("RESULT walk done\n"); return 0; }
  if(mode==2){ Prob P;Vec U,du,w; nodes(u,M,P,U); newton(P,U,M,du,2); scales(P,U,w); for(double&q:w)q*=1e-9; Cell B=kraw(P,U,M,du,0,w); if(!B.ok){printf("RESULT FAIL base\n");return 1;} Vec z0(P.N_,0.0); Vec bx=B.e; for(double&q:bx)q=max(q,1e-300);
    bool sneg=tau<0; double sa=0,ds=fabs(tau); int n=0; SEC=true; double det0=0; double dmin=1e300; while(sa<Mend){ double sb=min(Mend,sa+ds); SIG=sneg?I(-sb,-sa):I(sa,sb); Sys S; bool ok=true; std::vector<double> Ci; try{ evalsys(P,U,M,z0,0,bx,S); makeC(S,P.N_,Ci); }catch(std::exception&e){ok=false;if(VERB)printf("  %s\n",e.what());}
      int N=P.N_; double em=9; if(ok){ std::vector<I> E(N*N);for(int i=0;i<N;i++)E[i*N+i]=I(1.0);for(int k=0;k<N;k++)for(int i=0;i<N;i++){double cc=Ci[i*N+k];if(cc!=0)for(auto&q:S.J[k])E[i*N+q.first]=E[i*N+q.first]-I(cc)*q.second;} Vec r(N);for(int i=0;i<N;i++)r[i]=w[i]*1e9; ok=false; for(int it=0;it<200;it++){Vec m(N);em=0;for(int i=0;i<N;i++){double q=0;for(int j=0;j<N;j++)q=up(q+up(E[i*N+j].mag()*r[j]));m[i]=q;em=max(em,q/r[i]);} if(em<.999){ok=true;break;} double mx=0;for(int i=0;i<N;i++)mx=max(mx,m[i]);if(!(mx<1e200)||mx==0)break;for(int i=0;i<N;i++)r[i]=.5*r[i]/1.0+.5*m[i]+1e-12*mx;} }
      if(!ok){ ds*=.5; if(ds<1e-4*max(sa,1e-18)||ds<1e-40){printf("RESULT STOP sigma=%s%.6e after %d cells (nonsingular up to here)\n",sneg?"-":"",sa,n);return 1;} continue; }
      n++; if(VERB||n%20==0){printf("SIGMA [%.6e,%.6e] 1/s nonsingular, contraction %.3f\n",sa,sb,em);fflush(stdout);} sa=sb; ds*=em<.4?1.5:em>.8?.8:1.0; }
    printf("RESULT True no thermal mode with real growth rate in %s[0,%.6e] 1/s, cells %d, M=%g Z=%s\n",sneg?"-":"",Mend,n,M,v[2]); return 0; }
  // curve
  double dir=Mend>M?1:-1,edge=M,t=tau; Prob P;Vec U,du; int cells=0,tries=0; bool have=false; Vec pe,pv; double tprev=1; std::vector<double> lu(u,u+4); double Mu=M; double nodeM=1e9; bool newnodes=true; Vec dprev(4,0.0); int bad=0; double Lmin=1e9,Lmax=0; I sl(1e9,-1e9); 
  { Prob P0;Vec U0,d0;nodes(u,M,P0,U0);newton(P0,U0,M,d0,2);for(int i=0;i<4;i++){lu[i]=U0[i];dprev[i]=d0[i];} }
  while((Mend-edge)*dir>1e-12){ double e2=edge+2*t*dir; if((Mend-e2)*dir<0)e2=Mend; double Mc=.5*(edge+e2),tt=up(.5*fabs(e2-edge)*(1+1e-12)); 
    bool relink=false; Prob Pn=P;Vec Un,dn; 
    try{ if(newnodes||fabs(Mc-nodeM)>.004){ double uu[4];for(int i=0;i<4;i++)uu[i]=lu[i]+dprev[i]*(Mc-Mu); nodes(uu,Mc,Pn,Un); newton(Pn,Un,Mc,dn,2); relink=true; } else { Un=U;for(int i=0;i<P.N_;i++)Un[i]+=du[i]*(Mc-Mu); newton(Pn,Un,Mc,dn,0); }
      Vec w;scales(Pn,Un,w); Vec r=w; if(have&&!relink){double f=(tt/tprev)*(tt/tprev);for(int i=0;i<Pn.N_;i++)r[i]=1.6*f*pe[i]+1e-10*w[i];} else for(int i=0;i<Pn.N_;i++)r[i]=(0.45*fabs(dn[i])+0.1*w[i])*tt+1e-10*w[i]; Cell Q; bool ok=false; for(int tr=0;tr<3;tr++){ Q=kraw(Pn,Un,Mc,dn,tt,r); if(VERB>1)printf("   try %d tau %.2e ok %d over %.2f contraction %.2f r/w %.2e\n",tr,tt,Q.ok,Q.over,Q.emax,r[2]); if(Q.ok){ok=true;break;} if(!(Q.over<4))break; for(int i=0;i<Pn.N_;i++)r[i]=max(r[i]*1.05,Q.e[i]*1.35); }
      if(!ok)throw std::runtime_error("krawczyk");
      // link to the previous cell at the common mass "edge"
      const char*lk="start"; if(have){ if(!relink){ for(int i=0;i<P.N_;i++){ I a=I(U[i])+I(du[i])*(I(edge)-I(Mu))+sym(pe[i]); I b=I(Un[i])+I(dn[i])*(I(edge)-I(Mc))+sym(r[i]); if(!subset(a,b))throw std::runtime_error("link"); } lk="nodes"; }
        else { I ea[4],eb[4]; std::vector<double> Ck=CINV; CINV.clear(); sharp(P,U,du,Mu,pv,edge,ea); CINV.clear(); sharp(Pn,Un,dn,Mc,r,edge,eb); CINV=Ck; if(!same(edge,ea,eb))throw std::runtime_error("relink"); lk="single"; } }
      else { I eb[4]; std::vector<double> Ck=CINV; sharp(Pn,Un,dn,Mc,r,edge,eb); CINV=Ck; edgeout(edge,eb); }
      tprev=tt;P=Pn;U=Un;du=dn;pe=Q.e;pv=r;Mu=Mc;have=true;if(relink){nodeM=Mc;newnodes=false;} for(int i=0;i<4;i++){lu[i]=U[i];dprev[i]=du[i];} double tf=Q.S.Teff.mid(); I dl=Q.duM[3]*I(min(edge,e2),max(edge,e2)); sl=hull(sl,dl);
      printf("CELL %d M=[%.17g,%.17g] L=[%.8f,%.8f] R=[%.8f,%.8f] Tc=[%.7g,%.7g] Teff=%.2f s=[%.4f,%.4f] dlnR=[%.4f,%.4f] dTc=[%.4f,%.4f] ev=%d reg=%s rho=[%.6g,%.6g] gc=%.4f em=%.2f\n",cells,min(edge,e2),max(edge,e2),Q.L.lo,Q.L.hi,Q.R.lo,Q.R.hi,Q.Tc.lo,Q.Tc.hi,tf,dl.lo,dl.hi,Q.duM[2].lo,Q.duM[2].hi,Q.duM[1].lo,Q.duM[1].hi,(int)Q.S.ev.size(),lk,Q.rho.lo,Q.rho.hi,Q.S.grc.hi,Q.emax); fflush(stdout);
      cells++;edge=e2;bad=0;t*=Q.emax<.2?1.1:Q.emax>.27?.9:1.0; HF=1; tries++;
    }catch(std::exception&e){ if(VERB)printf("  retry M=%.7f t=%.2e: %s\n",Mc,t,e.what()); {static const double hf[5]={.93,.81,.88,.74,.97};HF=hf[bad%5];} if(strncmp(e.what(),"sign",4)&&strncmp(e.what(),"event",5))t*=.7;else if(bad%3==2)t*=.8; bad++; if(bad%6==5)newnodes=true; if(bad>30||t<1e-9){printf("RESULT STOP at M=%.8f after %d cells: %s\n",edge,cells,e.what());return 1;} } }
  { I ee[4]; sharp(P,U,du,Mu,pv,edge,ee); edgeout(edge,ee); }
  printf("RESULT True curve X=%s Z=%s from M=%.6f to M=%.6f cells=%d slope dlnL/dlnM in [%.5f,%.5f]\n",v[1],v[2],M,edge,cells,sl.lo,sl.hi);
  }catch(std::exception&e){printf("RESULT FAIL %s\n",e.what());return 1;} }
