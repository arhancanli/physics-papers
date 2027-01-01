// window24.cpp: exact ground state of 12 hard-core bosons on the 4 x 6 torus, hop t = 1, repulsion V between neighbours (Lanczos, 2704156 states).
// One site is covered and the n nearest other sites are seen: [sum over contents w of sqrt(pi(1,w) pi(0,w))]^2. With all 23 others seen it is 0,
// since the number of particles is fixed; only windows much smaller than the torus have a meaning for the infinite lattice. About 200 MB.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <algorithm>
#include <random>
using namespace std;typedef unsigned u;
int run(double V){int Lx=4,Ly=6,N=24;vector<u>st;for(u s=0;s<(1u<<24);s++)if(__builtin_popcount(s)==12)st.push_back(s);
 size_t D=st.size();vector<int>hi(4096,-1),lo(4096);{vector<int>k(13,0);for(int l=0;l<4096;l++)lo[l]=k[__builtin_popcount(l)]++;for(size_t i=0;i<D;i++)if(hi[st[i]>>12]<0)hi[st[i]>>12]=i;}
 auto id=[&](u s){return hi[s>>12]+lo[s&4095];};
 vector<u>bm;for(int y=0;y<Ly;y++)for(int x=0;x<Lx;x++){int a=x+Lx*y;bm.push_back((1u<<a)|(1u<<((x+1)%Lx+Lx*y)));bm.push_back((1u<<a)|(1u<<(x+Lx*((y+1)%Ly))));}
 auto H=[&](vector<double>&x,vector<double>&y){for(size_t i=0;i<D;i++){double a=0;int k=0;u s=st[i];for(u b:bm){u z=s&b;if(z==b)k++;else if(z)a-=x[id(s^b)];}y[i]=a+V*k*x[i];}};
 for(size_t i=0;i<D;i+=99991)if(id(st[i])!=(int)i){puts("bad index");return 1;}
 vector<double>x(D),y(D),z(D),f;int K=V>1?40:48;vector<double>al,be;
 for(int pass=0;pass<2;pass++){double nn=0;for(size_t i=0;i<D;i++){int k=0;for(u b:bm)if((st[i]&b)==b)k++;x[i]=exp(-.25*(V>1?1:0)*k);nn+=x[i]*x[i];}for(auto&q:x)q/=sqrt(nn);fill(z.begin(),z.end(),0.);
  vector<double>ev;if(pass){ // lowest eigenvector of the tridiagonal matrix by inverse iteration with bisection value
   int n=al.size();double a=-200,b=200;for(int t=0;t<100;t++){double m=(a+b)/2,q=al[0]-m;int neg=q<0;for(int i=1;i<n;i++){q=al[i]-m-be[i-1]*be[i-1]/(fabs(q)<1e-300?1e-300:q);neg+=q<0;}if(neg>0)b=m;else a=m;}
   double e=b-1e-9;printf("V %g energy per site %.8f\n",V,b/N);ev.assign(n,1.);for(int r=0;r<4;r++){vector<double>dd(n),rr=ev;dd[0]=al[0]-e;for(int i=1;i<n;i++){double w=be[i-1]/dd[i-1];dd[i]=al[i]-e-w*be[i-1];rr[i]-=w*rr[i-1];}ev[n-1]=rr[n-1]/dd[n-1];for(int i=n-2;i>=0;i--)ev[i]=(rr[i]-be[i]*ev[i+1])/dd[i];double s=0;for(double q:ev)s+=q*q;for(double&q:ev)q/=sqrt(s);}
   f.assign(D,0.);}
  int n=pass?al.size():K;double bo=0;for(int k=0;k<n;k++){if(pass){for(size_t i=0;i<D;i++)f[i]+=ev[k]*x[i];}H(x,y);double a=0;for(size_t i=0;i<D;i++)a+=x[i]*y[i];double b=0;for(size_t i=0;i<D;i++){y[i]-=a*x[i]+bo*z[i];b+=y[i]*y[i];}b=sqrt(b);if(!pass){al.push_back(a);be.push_back(b);}bo=b;for(size_t i=0;i<D;i++){z[i]=x[i];x[i]=y[i]/b;}}
 }
 double s=0,mn=1e9;double sg=0;for(double q:f)sg+=q;if(sg<0)for(auto&q:f)q=-q;for(double q:f){s+=q*q;mn=min(mn,q);}H(f,y);double e=0,r=0;for(size_t i=0;i<D;i++)e+=f[i]*y[i];e/=s;for(size_t i=0;i<D;i++)r+=pow(y[i]-e*f[i],2);
 double ord=0;for(size_t i=0;i<D;i++)for(int a=1;a<N;a++)if((st[i]>>a&1)&&!(st[i]&1))ord+=f[i]*f[id(st[i]^(1u<<a)^1u)];
 printf(" residual below 1e-6: %s, amplitudes below -1e-8 (the exact ones are positive, rounding allowed): %s, a_0/24 = %.5f\n sites seen: (sum of roots)^2, error of the best guess |",sqrt(r/s)<1e-6?"yes":"no",mn<-1e-8*sqrt(s)?"some":"none",(ord/s+.5)/N);
 vector<pair<double,int>>o;for(int a=1;a<N;a++){int dx=a%Lx,dy=a/Lx;dx=min(dx,Lx-dx);dy=min(dy,Ly-dy);o.push_back({dx*dx+dy*dy+1e-3*a,a});}sort(o.begin(),o.end());
 u W=0;for(int k=0;k<23;k++){W|=1u<<o[k].second;int n=k+1;if(n!=4&&n!=7&&n!=8&&n!=10&&n!=12&&n!=14&&n!=16&&n!=18&&n!=20&&n!=22&&n!=23)continue;
  vector<pair<u,float>>h;static vector<float>T;T.assign((size_t)1<<(n+1),0.f);vector<int>p;for(int a=0;a<N;a++)if(W>>a&1)p.push_back(a);
  for(size_t i=0;i<D;i++){u w=0;for(size_t j=0;j<p.size();j++)w|=(st[i]>>p[j]&1)<<j;T[2*(size_t)w+(st[i]&1)]+=f[i]*f[i]/s;}
  double S=0,g=0;for(size_t w=0;w<T.size();w+=2){S+=sqrt((double)T[w]*T[w+1]);g+=min(T[w],T[w+1]);}printf(" %d: %.5f, %.4f |",n,S*S,g);}
 puts("");return 0;}
int main(){run(0);run(10);return 0;}
