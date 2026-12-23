// Monte Carlo illustration (Swendsen-Wang), not part of the proof: q-state Potts model on the torus of side L, for each beta one run from a
// random start (dis) and one from a one-coloured start (ord). Prints the share of the most frequent colour, bonds between equal colours per site,
// sigma = P(one end has this colour, the other not) and C = mean of Psi for this colour, and the forbidden interval of Proposition 3.5.
// usage: montecarlo q L sweeps warmup beta ...
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <cstdint>
using namespace std; static uint64_t s[2]={88172645463325252ull,362436069123456789ull}; inline uint64_t nx(){uint64_t a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;} inline double U(){return (nx()>>11)*0x1.0p-53;}
vector<int> p; int fd(int x){while(p[x]!=x){p[x]=p[p[x]];x=p[x];}return x;}
int main(int c,char**v){int q=atoi(v[1]),L=atoi(v[2]),n=atoi(v[3]),th=atoi(v[4]),N=L*L*L;vector<int>S(N),nb(3*N),nc(N);p.resize(N);for(int z=0;z<L;z++)for(int y=0;y<L;y++)for(int x=0;x<L;x++){int i=(z*L+y)*L+x;nb[3*i]=(z*L+y)*L+(x+1)%L;nb[3*i+1]=(z*L+(y+1)%L)*L+x;nb[3*i+2]=((z+1)%L*L+y)*L+x;}
 for(int a=5;a<c;a++)for(int st=0;st<2;st++){double be=atof(v[a]),w=exp(be)-1,P=1-exp(-be),k1=(w+q-1)/(w*(w+q));for(int i=0;i<N;i++)S[i]=st?0:(int)(U()*q);double m=0,m2=0,e=0,sg=0,C=0;int ct=0;
  for(int t=0;t<n+th;t++){for(int i=0;i<N;i++)p[i]=i;for(int i=0;i<N;i++)for(int d=0;d<3;d++){int j=nb[3*i+d];if(S[i]==S[j]&&U()<P){int x=fd(i),y=fd(j);if(x!=y)p[x]=y;}}for(int i=0;i<N;i++)nc[i]=-1;for(int i=0;i<N;i++){int r=fd(i);if(nc[r]<0)nc[r]=(int)(U()*q);S[i]=nc[r];}
   if(t>=th&&t%4==0){int h[64]={0};for(int x:S)h[x]++;int b=0;for(int k=0;k<q;k++)if(h[k]>h[b])b=k;long E=0,mx=0,o=0,sm=0;for(int i=0;i<N;i++)for(int d=0;d<3;d++){int A=S[i],B=S[nb[3*i+d]];E+=A==B;mx+=(A==b)!=(B==b);o+=A==b&&B==b;sm+=A==B&&A!=b;}double T=3.*N,D=T-mx-o-sm;double f=double(h[b])/N;m+=f;m2+=f*f;e+=E/double(N);sg+=mx/T/2;C+=(o*(k1*(1+w)-1)+mx*k1*(1+w)+sm*k1/(1+w)+D*k1)/T;ct++;}}
  m/=ct;e/=ct;sg/=ct;C/=ct;double K=1.5*0.25273101*(q-1)/(w*(q+w));printf("q %d L %d beta %.4f w %.4f start %s theta_max %.4f (sd %.4f) bonds/site %.4f sigma %.4f C %.4f C/6-sigma %.4f J0*C-th(1-th) %.4f K(w) %.4f",q,L,be,w,st?"ord":"dis",m,sqrt(fabs(m2/ct-m*m)),e,sg,C,C/6-sg,0.25273101*C-m*(1-m),K);if(K<.25)printf(" forbidden (%.3f,%.3f)",.5-sqrt(.25-K),.5+sqrt(.25-K));puts("");fflush(stdout);}}
