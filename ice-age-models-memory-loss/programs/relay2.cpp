// Program 2 for the oscillator model, written separately: affine arithmetic on the SWITCHING TIMES.
// D(t;x) = sum_j m_j (H0 + (x_j - H0) e^{-lam_j t}) + E(t) + p(t) + sum_i s_i Phi(t - tau_i), Phi(u) = sum_j m_j (1 - e^{-lam_j u}), Phi'(0) = 0.
// tau_i = tc_i + delta_i, delta_i = affine form in xi_1..xi_3 (initial state) and one noise symbol per switch, |delta_i| <= om_i; second-order remainders are bounded.
// Same tasks as program 1: the trap (box of half width rho at age T1, followed to age 0), then the boxes of the cube at age T0.
// usage: relay2 PREFIX K0 M T0 T1 rho eta Lp depth      (depth -1: trap only)     environment: PART, NPART share out the 512 boxes of depth 9; NOFORCE=e replaces E by the constant e (control); CENTRE=a,b,c sets the centre of the trap (default: a floating-point orbit)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <cstring>
#include <algorithm>
using namespace std; static const double TINY=1e-9; static const int ME=60;
static double lam[3],mm[3],VH[3],K3,K2,h,eta,Lp,F2,F3,S2,S3,ql[3]; /* S2,S3: sup over u>=0 of |Phi''|,|Phi'''| */ static vector<double> T; static long N,K0; static int M;
static double age(double i){return K0-i*h;}
struct Ev{double tc,om; int s; double a[ME+3]; long lo,hi; double ex[3];};
struct Run{ double c[3],w[3]; int H0; long i0; vector<Ev> ev; 
};
static double tab(long i,int k){return i<N?T[6*i+2*k]:T[6*(i-1)+2*k+1];}
static double Phi1(double u){double s=0;for(int j=0;j<3;j++)s+=ql[j]*exp(-lam[j]*u);return s;} static double Phi2(double u){double s=0;for(int j=0;j<3;j++)s-=ql[j]*lam[j]*exp(-lam[j]*u);return s;}
struct Val{double d,dp,r,rp;};
// centre value, derivative and radii of D and D' over the box at grid point i (all switches in ev have happened)
static Val eval(const Run&R,double ti,double E,double E1,double*coef=0){ int n=R.ev.size(); double u0=ti-R.i0*h; Val v; v.d=E;v.dp=E1; double z[3]; for(int j=0;j<3;j++){double e=exp(-lam[j]*u0); z[j]=R.H0+(R.c[j]-R.H0)*e; for(int k=0;k<n;k++) z[j]+=R.ev[k].s*(1-exp(-lam[j]*(ti-R.ev[k].tc)));} for(int j=0;j<3;j++){v.d+=mm[j]*z[j];} double H=R.H0; for(int k=0;k<n;k++)H+=R.ev[k].s; for(int j=0;j<3;j++)v.dp+=ql[j]*(H-z[j]);
  double rem=0,remp=0; static double A[ME+3],B[ME+3]; for(int l=0;l<3+n;l++)A[l]=B[l]=0; for(int l=0;l<3;l++){double e=mm[l]*exp(-lam[l]*u0)*R.w[l];A[l]=e;B[l]=-lam[l]*e;}
  for(int k=0;k<n;k++){ const Ev&q=R.ev[k]; double u=ti-q.tc,p1=-q.s*Phi1(u),p2=-q.s*Phi2(u); for(int l=0;l<4+k;l++){A[l]+=p1*q.a[l];B[l]+=p2*q.a[l];} rem+=.5*S2*q.om*q.om; remp+=.5*S3*q.om*q.om; }
  v.r=rem+eta+TINY;v.rp=remp+Lp+TINY; for(int l=0;l<3+n;l++){v.r+=fabs(A[l]);v.rp+=fabs(B[l]);} if(coef)for(int l=0;l<3+n;l++)coef[l]=A[l]; if(coef)coef[ME+3]=rem; return v; }
// spread of D'' over the set at time ti (affine in the noise symbols), and the jumps of E'' at the table nodes inside a window (the interpolant has no continuous second derivative)
static double dev2(const Run&R,double ti){ int n=R.ev.size(); double u0=ti-R.i0*h,A[ME+3],r=0; for(int l=0;l<3+n;l++)A[l]=0; for(int l=0;l<3;l++)A[l]=mm[l]*lam[l]*lam[l]*exp(-lam[l]*u0)*R.w[l];
  for(int k=0;k<n;k++){const Ev&q=R.ev[k]; double p3=0;for(int j=0;j<3;j++)p3+=ql[j]*lam[j]*lam[j]*exp(-lam[j]*(ti-q.tc)); for(int l=0;l<4+k;l++)A[l]-=q.s*p3*q.a[l]; r+=.5*F3*lam[2]*q.om*q.om;} for(int l=0;l<3+n;l++)r+=fabs(A[l]); return r; }
static double jumps(double a,double b){ double s=0; for(long i=(long)floor(a/h)-1;i<=(long)ceil(b/h)+1;i++) if(i>0&&i<N) s+=fabs(T[6*i+4]-T[6*(i-1)+5]); return s; }
static double last_try=0;
// 0 ok, 2 undecided, 3 empty ; follows the box until grid index i1
static int follow(Run&R,long i1,bool strict){ double pad2=h*h/8*(K2+F2),pad3=h*h/8*(K3+F3); long i=R.i0; int H=R.H0; for(size_t k=0;k<R.ev.size();k++){H+=R.ev[k].s;i=max(i,R.ev[k].hi);}
  Val v=eval(R,i*h,tab(i,0),tab(i,1)); double sg=H?-1:1; 
  while(i<i1){ if((H?-1:1)*v.d+v.r<0)return 3; /* true states have G >= 0 */ Val w=eval(R,(i+1)*h,tab(i+1,0),tab(i+1,1)); sg=H?-1:1; double lo=sg*v.d-v.r,l1=sg*w.d-w.r;
    if(lo>pad2&&l1>pad2){i++;v=w;continue;} if(min(sg*v.dp-v.rp,sg*w.dp-w.rp)-pad3>0){i++;v=w;continue;}
    last_try=age(i); double ext=0; if(sg*v.dp+v.rp>=0)return 2; if(lo<=0){ double g=-(sg*v.dp+v.rp); ext=1.5*(-lo+pad2)/g+1e-6; if(ext>.5||(K2+F2)*ext>.3*g)return 2; }
    long a=i; double tc=-1; double ge=(K2+F2)*ext; double gmax=sg*v.dp+v.rp+ge+pad3; Val pv=v; if(sg*v.d<=0){tc=a*h+(sg*v.d)/(-(sg*v.dp));} // centre already beyond the plane: linear extrapolation backwards, error below
    double exc=tc>=0?.5*(K2+F2)*(a*h-tc)*(a*h-tc):0; bool done=false;
    for(long k=a;k<N;k++){ if((k-a)*h>7)return 2; if(strict&&k>=i1)return 2; Val q=(k==a)?w:eval(R,(k+1)*h,tab(k+1,0),tab(k+1,1)); gmax=max(gmax,sg*q.dp+q.rp+pad3); if(gmax>=-1e-6)return 2;
      if(tc<0&&sg*q.d<=0){ double x=0,y=1; for(int it=0;it<55;it++){double s=(x+y)/2; double f=sg*(pv.d*(1+2*s)*(1-s)*(1-s)+pv.dp*h*s*(1-s)*(1-s)+q.d*s*s*(3-2*s)+q.dp*h*s*s*(s-1)); if(f>0)x=s;else y=s;} tc=(k+(x+y)/2)*h; }
      if(sg*q.d+q.r<-pad2){ // everything has crossed (label kept): build the new switch
        Ev n; n.lo=a;n.hi=k+1;n.s=H?-1:1; n.tc=tc; double om=max(tc-(a*h-ext),(k+1)*h-tc); 
        long g=min((long)floor(tc/h),N-1); double s=tc/h-g; double E0=T[6*g],Ee=T[6*g+1],D0=T[6*g+2],De=T[6*g+3]; double e=E0*(1+2*s)*(1-s)*(1-s)+D0*h*s*(1-s)*(1-s)+Ee*s*s*(3-2*s)+De*h*s*s*(s-1),e1=(E0*(6*s*s-6*s)+Ee*(6*s-6*s*s))/h+D0*(3*s*s-4*s+1)+De*(3*s*s-2*s);
        double co[ME+4]; Val c=eval(R,tc,e,e1,co); int nn=R.ev.size(); double sl=c.dp; if(sg*sl>=-1e-6)return 2; double rad1=c.rp-Lp-TINY; // radius of the affine part of D'
        for(int l=0;l<ME+3;l++)n.a[l]=0; for(int l=0;l<3+nn;l++)n.a[l]=-co[l]/sl; double sum=0;for(int l=0;l<3+nn;l++)sum+=fabs(n.a[l]);
        double r0=co[ME+3]+eta+TINY+exc+fabs(c.d), C2=0; { double u0=tc-R.i0*h; for(int j=0;j<3;j++){double z=R.H0+(R.c[j]-R.H0)*exp(-lam[j]*u0); for(int k2=0;k2<nn;k2++)z+=R.ev[k2].s*(1-exp(-lam[j]*(tc-R.ev[k2].tc))); C2-=ql[j]*lam[j]*(H-z);} C2+=T[6*g+4]*(1-s)+T[6*g+5]*s; C2=fabs(C2)+K3*h+dev2(R,tc)+jumps(tc-om,tc+om); } double o=om; for(int it=0;it<8;it++){double er=(r0+.5*(C2+(K3+F3)*o)*o*o+rad1*o)/fabs(sl); o=min(o,sum+er);} double er=(r0+.5*(C2+(K3+F3)*o)*o*o+rad1*o)/fabs(sl); n.a[3+nn]=er; n.om=o; if((int)R.ev.size()>=ME-1)return 2;
        R.ev.push_back(n); Val z=eval(R,(k+1)*h,tab(k+1,0),tab(k+1,1)); if(-sg*z.d-z.r>pad2||-sg*z.dp-z.rp>pad3){H+=n.s;i=k+1;v=z;done=true;break;} R.ev.pop_back(); }
      pv=q; }
    if(!done)return 2; }
  return 0; }
static void zrange(const Run&R,double ti,int j,double&c,double&r){ int n=R.ev.size(); double u0=ti-R.i0*h,e=exp(-lam[j]*u0); c=R.H0+(R.c[j]-R.H0)*e; double A[ME+3]; for(int l=0;l<ME+3;l++)A[l]=0; A[j]=R.w[j]*e; r=1e-11; for(int k=0;k<n;k++){const Ev&q=R.ev[k];double f=exp(-lam[j]*(ti-q.tc));c+=q.s*(1-f);for(int l=0;l<4+k;l++)A[l]-=q.s*lam[j]*f*q.a[l]; r+=.5*lam[j]*lam[j]*f*exp(lam[j]*q.om)*q.om*q.om;} for(int l=0;l<3+n;l++)r+=fabs(A[l]); }
int main(int ac,char**av){ char f[400]; K0=atol(av[2]);M=atoi(av[3]);double T0=atof(av[4]),T1=atof(av[5]),rho=atof(av[6]);eta=atof(av[7]);Lp=atof(av[8]);int maxd=atoi(av[9]); h=1./M;N=K0*M; double p[11]; snprintf(f,400,"%s.par",av[1]);FILE*fp=fopen(f,"rb");if(fread(p,8,11,fp)!=11)return 1;fclose(fp); for(int j=0;j<3;j++){lam[j]=p[j];mm[j]=p[3+j];VH[j]=p[8+j];ql[j]=lam[j]*mm[j];} K3=p[6];K2=p[7]; T.resize(6*N); snprintf(f,400,"%s.bin",av[1]);fp=fopen(f,"rb");if(fread(T.data(),8,6*N,fp)!=(size_t)6*N)return 1;fclose(fp); if(getenv("NOFORCE")){double o=atof(getenv("NOFORCE"));for(long i=0;i<N;i++){T[6*i]=T[6*i+1]=o;for(int k=2;k<6;k++)T[6*i+k]=0;}} F2=F3=0;for(int j=0;j<3;j++){F2+=fabs(ql[j])*lam[j];F3+=fabs(ql[j])*lam[j]*lam[j];} F2*=1.05;F3*=1.05; /* |H-z|<=1.05 */
  S2=S3=0; for(double u=0;u<400;u+=.01){double a=fabs(Phi2(u)),b=0;for(int j=0;j<3;j++)b+=ql[j]*lam[j]*lam[j]*exp(-lam[j]*u);S2=max(S2,a);S3=max(S3,fabs(b));} S2+=.01*F3;S3+=.01*F3*lam[2]*1.0;
  // Lemma "one switch": kap = -Phi' > 0 on (0,7.5]: kap' = -Phi'' > 0 on [0,1], then kap itself on a grid; both with a Lipschitz bound
  for(double u=0;u<=1;u+=.02)if(Phi2(u)+.02*F3>=0){printf("RESULT FAIL sign of the relay term\n");return 1;} for(double u=1;u<=7.5;u+=.02)if(Phi1(u)+.02*F2>=0){printf("RESULT FAIL sign of the relay term\n");return 1;}
  long i0=lround((K0-T0)*M),i1=lround((K0-T1)*M); double z[3]={.5,.5,.5}; for(long i=max(0L,i0-1000L*M);i<i1;i++){double D=T[6*i];for(int j=0;j<3;j++)D+=mm[j]*z[j];double H=D<0;for(int j=0;j<3;j++)z[j]=H+(z[j]-H)*exp(-lam[j]*h);} if(getenv("CENTRE"))sscanf(getenv("CENTRE"),"%lf,%lf,%lf",z,z+1,z+2); double D=T[6*i1];for(int j=0;j<3;j++)D+=mm[j]*z[j];
  Run t; for(int j=0;j<3;j++){t.c[j]=z[j];t.w[j]=rho;} t.H0=D<0;t.i0=i1; int rc=follow(t,N,false); printf("trap at %.0f ka: centre %.6f %.6f %.6f label %d half width %g, eta %g, Lp %g\n",T1,z[0],z[1],z[2],t.H0,rho,eta,Lp); if(rc){printf("RESULT trap FAIL, last switch tried at %.2f ka\n",last_try);return 1;}
  int no=0; for(auto&e:t.ev){if(e.s>0){no++;printf("  onset [%.3f,%.3f]",age(e.tc/h+e.om/h),age(e.tc/h-e.om/h));}else printf("  end [%.3f,%.3f]\n",age(e.tc/h+e.om/h),age(e.tc/h-e.om/h));} double r[3],c;for(int j=0;j<3;j++)zrange(t,N*h,j,c,r[j]); printf("RESULT trap PASS, %d onsets, radius of the set at age 0: %.3g, spread of V %.3g\n",no,max(r[0],max(r[1],r[2])),2*(fabs(VH[0])*r[0]+fabs(VH[1])*r[1]+fabs(VH[2])*r[2])); fflush(stdout); if(maxd<0)return 0;
  struct Bx{double c[3],w[3];int d;}; vector<Bx> st; st.push_back({{.5,.5,.5},{.5,.5,.5},0}); double ok=0,bad=0;long runs=0,nok=0,nb=0;
  int part=getenv("PART")?atoi(getenv("PART")):0,npart=getenv("NPART")?atoi(getenv("NPART")):1; long idx=0;
  while(!st.empty()){ Bx b=st.back();st.pop_back(); if(b.d==9&&(idx++)%npart!=part)continue; bool good=b.d>=9; if(good){runs++; double dc=T[6*i0],dr=eta+TINY;for(int j=0;j<3;j++){dc+=mm[j]*b.c[j];dr+=fabs(mm[j])*b.w[j];} for(int H=0;H<2&&good;H++){ if((H?-dc:dc)+dr<0)continue; Run R;memcpy(R.c,b.c,24);memcpy(R.w,b.w,24);R.H0=H;R.i0=i0; int q=follow(R,i1,true); if(q==3)continue; if(q){good=false;break;} int He=H;for(auto&e:R.ev)He+=e.s; if(He!=t.H0){good=false;break;} for(int j=0;j<3&&good;j++){double c,r;zrange(R,i1*h,j,c,r);if(fabs(c-z[j])+r>rho)good=false;} } }
    double vol=ldexp(1.,-b.d); if(good){ok+=vol;nok++;continue;} if(b.d>=maxd){bad+=vol;nb++;continue;} int k=0;double g=0,wt[3]={2.5,1.7,1};for(int j=0;j<3;j++)if(b.w[j]*wt[j]>g){g=b.w[j]*wt[j];k=j;} for(int s=-1;s<2;s+=2){Bx n=b;n.w[k]/=2;n.c[k]+=s*n.w[k];n.d++;st.push_back(n);} }
  printf("RESULT boxes part %d of %d depth %d in the trap %ld volume %.10f ; undecided %ld volume %.10f ; runs %ld\n",part,npart,maxd,nok,ok,nb,bad,runs); return 0; }
