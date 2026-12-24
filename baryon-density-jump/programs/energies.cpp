// Energies E_N = -ln(largest eigenvalue of the signed slice operator with baryon number N) at N_t = infinity, 8 space sites, by the Lanczos method,
// double precision with vectors in single precision.   usage: energies ring|cube M      (cube: torus 2x2x2, every bond double)
// Prints M^2 (E_N - E_0 - N P0) for N = 1..7, to be compared with (3/2) s(N) for large M. The program stops itself above 95 MB.
#include "slice.h"
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <sys/resource.h>
int main(int c,char**v){ bool cube=!strcmp(v[1],"cube"); double m=atof(v[2]); vector<int>a,b;vector<double>e,e0; int n=8;
  if(!cube){for(int x=0;x<n;x++){a.push_back(x);b.push_back((x+1)%n);e.push_back(x==n-1?-1:1);e0.push_back(x%2?-1:1);}}
  else for(int x=0;x<8;x++){int p=0;for(int k=0;k<3;k++){a.push_back(x);b.push_back(x^(1<<k)); double s=p%2?-1:1; e.push_back((x>>k&1)?-s:s); p+=x>>k&1;} e0.push_back(p%2?-1:1);}
  double nr=m>1?m*m*m:1; setup(n,a.size(),a.data(),b.data(),e.data(),e0.data(),m,nr); double E[9];
  for(int N=0;N<=8;N++){ vector<int> ix; vector<float> sc; for(long i=0;i<pw[n];i++){long j=i;int q=0;bool ok=true;double s=1;for(int k=0;k<n;k++){int d=j%7;j/=7;if(d==6){ok=false;break;}q+=(d==4)-(d==5);if(d<4)s*=al[d];}if(ok&&q==N){ix.push_back(i);sc.push_back(sqrt(s));}}
    size_t K=ix.size(); vector<vector<float>> Q; vector<double> A,Bt; vector<float> q(K),w(K); srand(7+N); double nn=0; for(size_t i=0;i<K;i++){q[i]=(rand()/(double)RAND_MAX+0.2)*sc[i];nn+=q[i]*(double)q[i];} for(auto&z:q)z/=sqrt(nn);
    auto T=[&](vector<float>&in,vector<float>&out){fill(F.begin(),F.end(),0.);for(size_t i=0;i<K;i++)F[ix[i]]=in[i]*sc[i];apply();for(size_t i=0;i<K;i++)out[i]=F[ix[i]]/sc[i];};
    double best=0; int mm=min<size_t>(K,14); 
    // two power steps, then Lanczos with full reorthogonalisation
    for(int r=0;r<2&&K>2;r++){T(q,w);nn=0;for(float z:w)nn+=z*(double)z;for(size_t i=0;i<K;i++)q[i]=w[i]/sqrt(nn);}
    double asym=0; for(int j=0;j<mm;j++){Q.push_back(q);T(q,w); if(j==1){double h01=0;for(size_t i=0;i<K;i++)h01+=w[i]*(double)Q[0][i];asym=fabs(h01-Bt[0]);}
      double al_=0;for(size_t i=0;i<K;i++)al_+=w[i]*(double)q[i];A.push_back(al_); for(int rep=0;rep<2;rep++)for(auto&u:Q){double d=0;for(size_t i=0;i<K;i++)d+=w[i]*(double)u[i];for(size_t i=0;i<K;i++)w[i]-=d*u[i];}
      nn=0;for(float z:w)nn+=z*(double)z;nn=sqrt(nn);Bt.push_back(nn);
      // largest |eig| of the tridiagonal matrix by bisection (Sturm) on both ends
      int k=A.size();double hi=0;for(int i=0;i<k;i++)hi=max(hi,fabs(A[i])+(i?Bt[i-1]:0)+(i<k-1?Bt[i]:0)); auto cnt=[&](double x){int ct=0;double d=1;for(int i=0;i<k;i++){d=A[i]-x-(i?Bt[i-1]*Bt[i-1]/d:0);if(d==0)d=1e-300;if(d<0)ct++;}return ct;};
      double lo=-hi*1.01,up=hi*1.01;for(int s=0;s<80;s++){double md=(lo+up)/2;if(cnt(md)>=k)up=md;else lo=md;} double top=up; lo=-hi*1.01;up=hi*1.01;for(int s=0;s<80;s++){double md=(lo+up)/2;if(cnt(md)>=1)up=md;else lo=md;} double nb=max(top,-up); bool stop=fabs(nb-best)<1e-8*nb||nn<1e-9*nb;best=nb; if(stop)break; for(size_t i=0;i<K;i++)q[i]=w[i]/nn;}
    E[N]=-log(best)-n*log(nr); fprintf(stderr,"N=%d dim %zu steps %zu asym/lam %.1e\n",N,K,A.size(),asym/best);
    rusage ru;getrusage(RUSAGE_SELF,&ru); if(ru.ru_maxrss>95e6){puts("over 95 MB, stop");return 1;} }
  double P0=-E[0]/n; printf("%s, 8 sites, M=%g: P0=%.7f, E_8=%.1e, M^2(E_N-E_0-N P0) for N=1..7:",v[1],m,P0,E[8]); double f=m>0?m*m:1; bool ok=fabs(E[8])<1e-6; for(int N=1;N<8;N++){printf(" %.4f",f*(E[N]-E[0]-N*P0));ok=ok&&E[N]-E[0]-N*P0>0;} rusage ru;getrusage(RUSAGE_SELF,&ru);printf("\nM^2(E_2-2E_1+E_0)=%.4f\nRESULT energies %s\n",f*(E[2]-2*E[1]+E[0]),ok?"PASS":"FAIL"); return !ok;}
