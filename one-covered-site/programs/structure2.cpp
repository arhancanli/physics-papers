// structure2.cpp: a second Monte Carlo, written independently of structure.cpp. Hard-core bosons, hop t = 1, no interaction,
// half filling, torus Z_L^d, stochastic series expansion with loops.   structure2   or   structure2 d L beta sweeps seed
// Measured at four fixed imaginary times, averaged over all loop flips: a_0/L^d and S(k) (occupation numbers, connected, per site, k != 0).
// Near k = 0, S = alpha|k| with alpha from the smallest k; the sum of 1/S over k != 0 then misses c_d/(alpha L^(d-1)), with the
// lattice constants c_2 = 3.9002649/2pi and c_3 = 2.8372975/2pi.
// For d = 2 also [sum over window contents w of sqrt(pi(1,w) pi(0,w))]^2 for 4, 8, 12 and 20 sites around a covered one. The printed
// value uses weights learned on one half of the sweeps and applied to the other half, so that it is not too small by lack of data; raw = without this.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <random>
#include <sys/resource.h>
using namespace std; typedef long long ll;
int run(int d,int L,double beta,ll sw,int seed){
 mt19937_64 R(seed);
 auto U=[](mt19937_64&g){return (double)(g()>>11)*0x1p-53;};int N=1;for(int i=0;i<d;i++)N*=L;int B=d*N;
 auto X=[&](int s,int*x){for(int i=0;i<d;i++){x[i]=s%L;s/=L;}};
 auto I=[&](int*x){int s=0;for(int i=d-1;i>=0;i--)s=s*L+((x[i]%L)+L)%L;return s;};
 vector<int>b1(B),b2(B);for(int s=0;s<N;s++)for(int i=0;i<d;i++){int x[3];X(s,x);x[i]++;b1[s*d+i]=s;b2[s*d+i]=I(x);}
 vector<int>df((size_t)N*N);for(int s=0;s<N;s++)for(int r=0;r<N;r++){int x[3],y[3];X(s,x);X(r,y);for(int i=0;i<d;i++)y[i]-=x[i];df[(size_t)s*N+r]=I(y);}
 vector<int>sp(N);for(int s=0;s<N;s++){int x[3];X(s,x);int p=0;for(int i=0;i<d;i++)p+=x[i];sp[s]=p&1;}
 vector<int>op(1000,-1);ll n=0;                      // op = 2*bond (diagonal) or 2*bond+1 (hop)
 vector<int>vf(N),vl(N),lk,lo;vector<char>br;
 const int nb=20;vector<vector<double>>C(nb,vector<double>(N,0.));vector<double>A(nb,0.),En(nb,0.),cnt(nb,0.);
 int wx[20][2]={{1,0},{-1,0},{0,1},{0,-1},{1,1},{-1,-1},{1,-1},{-1,1},{2,0},{-2,0},{0,2},{0,-2},{1,2},{-1,-2},{1,-2},{-1,2},{2,1},{-2,-1},{2,-1},{-2,1}};
 vector<float>H;if(d==2)H.assign(4u<<20,0.f);     // half, contents, covered
 ll th=sw/5;
 for(ll it=-th;it<sw;it++){
  double bB=beta*B;
  for(size_t p=0;p<op.size();p++){                 // diagonal update: every diagonal vertex has weight 1
   int M=op.size();
   if(op[p]<0){if(U(R)*(M-n)<bB){op[p]=2*(int)(R()%B);n++;}}
   else if(!(op[p]&1)){if(U(R)*bB<(M-n+1)){op[p]=-1;n--;}}}
  if(it<0&&n*5>(ll)op.size()*4)op.resize(n*3/2+100,-1);
  // legs 0,1 below and 2,3 above; join the legs by the time line, then by a random graph of each vertex
  int M=op.size();lk.assign(4*M,-1);br.assign(M,0);fill(vf.begin(),vf.end(),-1);fill(vl.begin(),vl.end(),-1);
  vector<int>s=sp;
  for(int p=0;p<M;p++)if(op[p]>=0){int b=op[p]/2,o=op[p]&1,i=b1[b],j=b2[b];
   for(int e=0;e<2;e++){int q=e?j:i;if(vl[q]>=0){lk[4*p+e]=vl[q];lk[vl[q]]=4*p+e;}else vf[q]=4*p+e;vl[q]=4*p+2+e;}
   int h=R()&1;  // 0 vertical, 1 diagonal, 2 horizontal
   br[p]=o?(h?1:2):(s[i]==s[j]?(h?1:0):(h?2:0));if(o){s[i]^=1;s[j]^=1;}}
  for(int q=0;q<N;q++)if(vf[q]>=0){lk[vf[q]]=vl[q];lk[vl[q]]=vf[q];}
  lo.assign(4*M,-1);int nl=0;vector<char>fl;
  static const int mate[3][4]={{2,3,0,1},{3,2,1,0},{1,0,3,2}};
  for(int p=0;p<M;p++)if(op[p]>=0)for(int e=0;e<4;e++)if(lo[4*p+e]<0){int z=4*p+e;do{lo[z]=nl;int y=4*(z/4)+mate[(int)br[z/4]][z%4];lo[y]=nl;z=lk[y];}while(lo[z]<0);nl++;fl.push_back(R()&1);}
  // measurement at four times, before the flips, averaged over all flips
  if(it>=0){int k=it*nb/sw;s=sp;vector<int>cur(N);for(int q=0;q<N;q++)cur[q]=vf[q]>=0?lo[vf[q]]:nl+q;
   int nx=0;double w=1.0/4;
   for(int p=0;p<=M&&nx<4;p++){
    if(p>=(ll)nx*M/4){nx++;vector<vector<int>>G(nl+N);for(int q=0;q<N;q++)G[cur[q]].push_back(q);
     for(auto&g:G)if(g.size()){A[k]+=w*.5*g.size()*g.size()/((double)N*N);
      for(int x:g)for(int y:g)C[k][df[(size_t)x*N+y]]+=w*(s[x]==s[y]?.25:-.25)/N;}
     cnt[k]+=w;
     if(d==2&&nx==1)for(int q=0;q<N;q++){int x[2];X(q,x);unsigned m[8]={0};
       static const int T[8][4]={{1,0,0,1},{-1,0,0,1},{1,0,0,-1},{-1,0,0,-1},{0,1,1,0},{0,-1,1,0},{0,1,-1,0},{0,-1,-1,0}};
       for(int g=0;g<8;g++){for(int e=0;e<20;e++){int y[2]={x[0]+T[g][0]*wx[e][0]+T[g][1]*wx[e][1],x[1]+T[g][2]*wx[e][0]+T[g][3]*wx[e][1]};m[g]|=s[I(y)]<<e;}
        H[((size_t)(it&1)<<21)|(m[g]<<1)|s[q]]+=1;H[((size_t)(it&1)<<21)|((~m[g]&0xFFFFF)<<1)|(1-s[q])]+=1;}}}
    if(p<M&&op[p]>=0){int b=op[p]/2;for(int e=0;e<2;e++){int q=e?b2[b]:b1[b];cur[q]=lo[4*p+2+e];if(op[p]&1)s[q]^=1;}}}
   En[k]+=-(n/beta-B)/N;}
  // flip
  for(int q=0;q<N;q++)if(vf[q]>=0?fl[lo[vf[q]]]:(R()&1))sp[q]^=1;
  for(int p=0;p<M;p++)if(op[p]>=0){ // a hop appears or disappears if exactly one leg of a time line at the vertex is flipped
   int a=fl[lo[4*p]]^fl[lo[4*p+2]];op[p]^=a;}
  if((it&255)==0){rusage r;getrusage(RUSAGE_SELF,&r);double u=r.ru_maxrss;
#ifndef __APPLE__
   u*=1024;
#endif
   if(u>280e6){puts("memory limit");exit(3);}}
 }
 double cd=(d==2?3.9002649:2.8372975)/(2*M_PI);vector<double>q1,q2,q3,e;vector<double>al;
 auto F=[&](vector<double>&D,double n0,double*out){double T=0,mS=0,a=0;for(int k=1;k<N;k++){int kk[3];X(k,kk);double S=0;
   for(int r=0;r<N;r++){int x[3];X(r,x);int ph=0;for(int i=0;i<d;i++)ph+=x[i]*kk[i];S+=D[r]/n0*cos(2*M_PI*(ph%L)/L);}
   T+=1/S;mS+=S;if(k<L&&k==1)a+=S;}
  a/=2*sin(M_PI/L);out[0]=1/(T/N);out[1]=1/(T/N+cd/(a*pow(L,d-1)));out[2]=a;out[3]=mS/N;};
 double o[4],m[6]={0},z[6]={0};vector<double>tot(N,0.);double tn=0;
 for(int k=0;k<nb;k++){F(C[k],cnt[k],o);double w[6]={o[0],o[1],o[2],o[3],A[k]/cnt[k],En[k]/cnt[k]};for(int i=0;i<6;i++){m[i]+=w[i]/nb;z[i]+=w[i]*w[i]/nb;}for(int r=0;r<N;r++)tot[r]+=C[k][r];tn+=cnt[k];}
 F(tot,tn,o);for(int i=0;i<6;i++)z[i]=sqrt(fabs(z[i]-m[i]*m[i])/(nb-1));
 printf("d %d L %d beta %g sweeps %lld: a0/L^d %.5f(%.5f) 1/<1/S> with cusp %.5f(%.5f) without %.5f alpha %.4f(%.4f) mean S %.4f energy %.5f(%.5f)\n",d,L,beta,sw,m[4],z[4],o[1],z[1],o[0],o[2],z[2],o[3],m[5],z[5]);
 if(d==2){int ws[4]={4,8,12,20};printf("   windows:");for(int i=0;i<4;i++){size_t sz=(size_t)1<<ws[i];vector<double>h[2];for(int f=0;f<2;f++){h[f].assign(2*sz,0.);for(size_t j=0;j<(2u<<20);j++)h[f][j&(2*sz-1)]+=H[((size_t)f<<21)|j];}
   double up=0,pl=0,t=0;for(int f=0;f<2;f++)for(size_t w=0;w<sz;w++){double g=sqrt((h[f][2*w+1]+.5)/(h[f][2*w]+.5));up+=.5*(h[1-f][2*w]*g+h[1-f][2*w+1]/g);t+=h[1-f][2*w]+h[1-f][2*w+1];}
   for(size_t w=0;w<sz;w++)pl+=sqrt((h[0][2*w]+h[1][2*w])*(h[0][2*w+1]+h[1][2*w+1]));printf(" %d sites %.5f (raw %.5f);",ws[i],up/t*up/t,pl/t*pl/t);}puts("");}
 return 0;
}
int main(int c,char**v){
 if(c==6)return run(atoi(v[1]),atoi(v[2]),atof(v[3]),atoll(v[4]),atoi(v[5]));
 run(2,8,16,60000,11);run(2,16,24,60000,21);run(2,24,30,9000,13);run(3,6,10,20000,14);run(3,8,12,9000,15);run(3,10,14,4000,16);return 0;
}
