// Hard-core bosons on the square and the cubic lattice, V = 0, density 1/2, t = 1: density structure factor S(k) and
// condensate density a_0/V from the same Monte Carlo run (stochastic series, loops, every loop turned with chance 1/2).
// Each vertex has weight t; the two allowed pairings of its four legs have chance 1/2 each. <b*_x b_y> = (chance that x and y
// lie in one loop)/2 at equal time. Upper limit tested: a_0/V <= 1/mean(1/S(k)) for an infinite lattice.
// Near k = 0, S = a|k| with a from the smallest k. The sum over k != 0 then misses c/(S_min n), c = 3.9003 in d = 2 and 2.8373 in d = 3
// (the regularized lattice sums of 1/|m|, with opposite sign), up to smaller terms.
// Usage: ./structure      (fixed seeds, a few minutes, below 50 MB)
#include <cstdio>
#include <cmath>
#include <vector>
#include <cstdint>
#include <sys/resource.h>
using namespace std; typedef uint64_t u64;
struct R{u64 s; u64 nx(){u64 z=(s+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);} double u(){return (nx()>>11)*0x1.0p-53;}};
struct Out{double a0,a0e,inv,inve,sum,smin,en,ene;};
Out run(int d,int L,double be,int warm,int meas,u64 seed){
  int n=1; for(int i=0;i<d;i++)n*=L; int nb=d*n; vector<int> A(nb),B(nb); vector<int> co(n*d);
  for(int x=0;x<n;x++){int y=x; for(int i=0;i<d;i++){co[x*d+i]=y%L;y/=L;} int st=1; for(int i=0;i<d;i++){int c=co[x*d+i]; A[i*n+x]=x; B[i*n+x]=x+(c==L-1?-(L-1)*st:st); st*=L;}}
  R r{seed}; vector<signed char> s(n); for(int x=0;x<n;x++){int p=0;for(int i=0;i<d;i++)p+=co[x*d+i]; s[x]=p&1;}
  vector<int> op(64,-1); int no=0; vector<int> nxt,first(n),last(n),lab; vector<char> fl;
  vector<double> cs(L),sn(L); for(int i=0;i<L;i++){cs[i]=cos(2*M_PI*i/L);sn[i]=sin(2*M_PI*i/L);}
  const int nbin=20; vector<vector<double>> Sk(nbin,vector<double>(n,0.)); vector<double> a0(nbin,0.); vector<double> cnt(nbin,0.),eb(nbin,0.);
  vector<double> re(n),im(n),r2(n),i2(n);
  for(int sw=-warm;sw<meas;sw++){
    int M=op.size();
    for(int p=0;p<M;p++){ if(op[p]<0){int b=r.nx()%nb; if(r.u()*(M-no)<nb*be){op[p]=2*b;no++;}} else if(op[p]%2==0){ if(r.u()*nb*be<M-no+1){op[p]=-1;no--;}} else {int b=op[p]/2; s[A[b]]^=1; s[B[b]]^=1;} }
    if(no*4>M*3){ op.resize(no*3/2+16,-1); M=op.size(); }
    // legs 4p+0,1 below (A,B), 4p+2,3 above; lk = link in time, pr = pairing inside the vertex
    nxt.assign(4*M,-1); static vector<int> pr; pr.assign(4*M,-1); for(int x=0;x<n;x++)first[x]=last[x]=-1;
    for(int p=0;p<M;p++) if(op[p]>=0){ int b=op[p]/2; int v=4*p; int x[2]={A[b],B[b]};
      int lo0=s[x[0]],lo1=s[x[1]]; bool offd=op[p]&1; if(offd){s[x[0]]^=1;s[x[1]]^=1;}
      for(int j=0;j<2;j++){ if(last[x[j]]<0) first[x[j]]=v+j; else {nxt[v+j]=last[x[j]]; nxt[last[x[j]]]=v+j;} last[x[j]]=v+2+j; }
      bool c=r.nx()>>63; int k; // 0 straight, 1 cross, 2 horizontal
      if(offd) k=c?1:2; else if(lo0==lo1) k=c?0:1; else k=c?0:2;
      if(k==0){pr[v]=v+2;pr[v+2]=v;pr[v+1]=v+3;pr[v+3]=v+1;} else if(k==1){pr[v]=v+3;pr[v+3]=v;pr[v+1]=v+2;pr[v+2]=v+1;} else {pr[v]=v+1;pr[v+1]=v;pr[v+2]=v+3;pr[v+3]=v+2;} }
    for(int x=0;x<n;x++) if(first[x]>=0){nxt[first[x]]=last[x];nxt[last[x]]=first[x];}
    lab.assign(4*M,-1); fl.clear();
    for(int v0=0;v0<4*M;v0++) if(pr[v0]>=0&&lab[v0]<0){ int l=fl.size(); fl.push_back(r.nx()>>63); int v=v0; do{ lab[v]=l; int w=pr[v]; lab[w]=l; v=nxt[w]; }while(v!=v0); }
    int nl=fl.size(); static vector<double> sz; sz.assign(nl,0.); double q=0;
    for(int x=0;x<n;x++){ if(first[x]<0){q+=1; if(r.nx()>>63)s[x]^=1;} else {int l=lab[first[x]]; sz[l]+=1; if(fl[l])s[x]^=1;} }
    for(int l=0;l<nl;l++)q+=sz[l]*sz[l];
    for(int p=0;p<M;p++) if(op[p]>=0){ int v=4*p; if(fl[lab[v]]!=fl[lab[v+2]]) op[p]^=1; else if(fl[lab[v+1]]!=fl[lab[v+3]]) op[p]^=1; }
    if(sw>=0){ int bi=(long)sw*nbin/meas; a0[bi]+=.5*q/n/n; cnt[bi]+=1; eb[bi]+=d-no/be/n;
      for(int x=0;x<n;x++){re[x]=s[x]-.5;im[x]=0;}
      for(int i=0,st=1;i<d;i++,st*=L){ for(int x=0;x<n;x++){ if((x/st)%L) continue; for(int k=0;k<L;k++){double a=0,b=0; for(int y=0;y<L;y++){int e=(k*y)%L; a+=re[x+y*st]*cs[e]-im[x+y*st]*sn[e]; b+=re[x+y*st]*sn[e]+im[x+y*st]*cs[e];} r2[x+k*st]=a;i2[x+k*st]=b;} } swap(re,r2);swap(im,i2); }
      for(int k=0;k<n;k++) Sk[bi][k]+=(re[k]*re[k]+im[k]*im[k])/n; } }
  auto est=[&](int skip,double&inv,double&smin,double&sum){ vector<double> c(n,0.); double w=0; for(int b=0;b<nbin;b++) if(b!=skip){w+=cnt[b]; for(int k=0;k<n;k++)c[k]+=Sk[b][k];}
    vector<double> g(n); for(int k=0;k<n;k++){ // average over the symmetric copies: reflections and permutations of the axes
      int v[3]={0,0,0}; for(int i=0;i<d;i++)v[i]=co[k*d+i]; double t=0;int m=0; int P[6][3]={{0,1,2},{1,0,2},{2,1,0},{0,2,1},{1,2,0},{2,0,1}};
      for(int z=0;z<(d==2?2:6);z++) for(int f=0;f<(1<<d);f++){int y=0,st=1; for(int i=0;i<d;i++){int a=v[P[z][i]]; if(f>>i&1)a=(L-a)%L; y+=a*st;st*=L;} t+=c[y];m++;} g[k]=t/m/w; }
    sum=0; for(int k=0;k<n;k++)sum+=g[k]/n; smin=g[1]; double t=(d==2?3.9003:2.8373)/smin; for(int k=1;k<n;k++)t+=1/g[k]; inv=n/t; };
  Out o; double x1,x2; est(-1,o.inv,o.smin,o.sum); double m=0,v=0,vi=0; for(int b=0;b<nbin;b++)m+=a0[b]/cnt[b]/nbin; for(int b=0;b<nbin;b++){double z=a0[b]/cnt[b]-m; v+=z*z; double y; est(b,y,x1,x2); vi+=(y-o.inv)*(y-o.inv);}
  double em=0,ev=0; for(int b=0;b<nbin;b++)em+=eb[b]/cnt[b]/nbin; for(int b=0;b<nbin;b++){double z=eb[b]/cnt[b]-em;ev+=z*z;} o.en=em;o.ene=sqrt(ev/nbin/(nbin-1)); o.a0=m;o.a0e=sqrt(v/nbin/(nbin-1)); o.inve=sqrt(vi*(nbin-1)/nbin); return o; }
int main(){ printf("d  L  beta   a_0/V (error)        1/mean(1/S) (error)   mean of S (must be .25)  S at smallest k   energy per site (error)\n");
  struct{int d,L;double b;int w,m;} J[]={{2,4,24,5000,500000},{2,8,10,5000,240000},{2,12,14,5000,110000},{2,16,18,5000,60000},{2,24,26,4000,16000},{3,4,8,4000,160000},{3,6,8,3000,45000},{3,8,10,3000,18000},{3,10,12,2000,7000}};
  double T[4][3][4]={}; // normal equations of the fits, one per dimension
  for(auto&j:J){Out o=run(j.d,j.L,j.b,j.w,j.m,20270101+j.L*10+j.d); printf("%d %2d %5.0f   %.5f (%.5f)   %.5f (%.5f)   %.5f   %.5f   %.5f (%.5f)\n",j.d,j.L,j.b,o.a0,o.a0e,o.inv,o.inve,o.sum,o.smin,o.en,o.ene); fflush(stdout);
    if(j.d==2&&j.L==4) printf("      exact (16 sites, 8 particles, from one_site.py): a_0/V = .26563, energy per site -1.12497\n");
    else { double x=1./j.L,f[3]={1,j.d==2?x:x*x,j.d==2?x*x:x*x*x},w=1/(o.a0e*o.a0e); for(int a=0;a<3;a++){for(int b=0;b<3;b++)T[j.d][a][b]+=w*f[a]*f[b]; T[j.d][a][3]+=w*f[a]*o.a0;} } }
  for(int d=2;d<=3;d++){ auto&A=T[d]; auto det=[](double a,double b,double c,double e,double f,double g,double h,double i,double k){return a*(f*k-g*i)-b*(e*k-g*h)+c*(e*i-f*h);};
    double D=det(A[0][0],A[0][1],A[0][2],A[1][0],A[1][1],A[1][2],A[2][0],A[2][1],A[2][2]),X=det(A[0][3],A[0][1],A[0][2],A[1][3],A[1][1],A[1][2],A[2][3],A[2][1],A[2][2]);
    printf("d=%d: a_0/V for an infinite lattice, fit 1, %s: %.4f (%.4f)\n",d,d==2?"1/L, 1/L^2 (L = 8 to 24)":"1/L^2, 1/L^3 (L = 4 to 10)",X/D,sqrt((A[1][1]*A[2][2]-A[1][2]*A[2][1])/D)); }
  rusage u; getrusage(RUSAGE_SELF,&u); 
#ifdef __APPLE__
  printf("peak %.0f MB\n",u.ru_maxrss/1048576.);
#else
  printf("peak %.0f MB\n",u.ru_maxrss/1024.);
#endif
  // linear spin waves, S(k) = sqrt(1-g)/4, g = mean of cos k_i: an estimate, not a limit
  for(int d=2;d<=3;d++){int m=d==2?2000:200; double a=0,b=0; long c=0; for(int i=0;i<m;i++)for(int j=0;j<m;j++)for(int l=0;l<(d==2?1:m);l++){double g=(cos(2*M_PI*(i+.5)/m)+cos(2*M_PI*(j+.5)/m)+(d==3?cos(2*M_PI*(l+.5)/m):0))/d; double s=.25*sqrt(1-g); a+=s;b+=1/s;c++;} printf("spin waves d=%d: mean S %.4f, 1/mean(1/S) %.4f\n",d,a/c,c/b);} }
