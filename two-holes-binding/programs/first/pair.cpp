// FIRST PROGRAM, two holes. Upper bounds from trial states with integer amplitudes; the four sums are exact integers.
// Output per J:  N,T,B,A  with   E(2)-E(0) <= ( -T + J B/2 + J (1+g)/4 (8N-A) )/N   for EVERY J and g (t = 1), equation (4.4) of the paper.
// Configuration: two holes and the set of flipped electrons relative to a fixed Neel pattern, up to translations.
// Broken bond: J/2. Bond that touches a hole: J(1+g)/4. Hop amplitude -1, exchange of the two holes -1 (Section 4).
// Translations by r have the sign (-1)^(r1+r2) for type d and +1 for type p.
// usage: pair d|p hops g J1 J2 ...     (d: made exactly d_{x^2-y^2} symmetric about a site; p: made exactly p_x symmetric)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <string>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <sys/resource.h>
using namespace std;
typedef pair<int,int> P; typedef __int128 LL;
struct C{P h[2];vector<P> s;};                      // the two holes; the flipped sites, sorted
static const int DX[4]={1,0,-1,0},DY[4]={0,1,0,-1};
static double rssMB(){rusage r;getrusage(RUSAGE_SELF,&r);
#ifdef __APPLE__
  return r.ru_maxrss/1048576.0;
#else
  return r.ru_maxrss/1024.0;
#endif
}
static string key(const C&c){string k;auto f=[&](P p){k+=(char)(p.first+64);k+=(char)(p.second+64);};f(c.h[0]);f(c.h[1]);for(auto&p:c.s)f(p);return k;}
static C dec(const string&k){C c;auto f=[&](size_t i){return P(k[2*i]-64,k[2*i+1]-64);};c.h[0]=f(0);c.h[1]=f(1);for(size_t i=2;i<k.size()/2;i++)c.s.push_back(f(i));return c;}
static bool has(const vector<P>&v,P p){return binary_search(v.begin(),v.end(),p);}
static void put(vector<P>&v,P p,bool on){auto it=lower_bound(v.begin(),v.end(),p);bool is=(it!=v.end()&&*it==p);if(on&&!is)v.insert(it,p);if(!on&&is)v.erase(it);}
// normal form: smaller hole first and at the origin; returns the sign of the exchange, gives the shift
static int norm(C&c,int&sx,int&sy){int sg=1;if(c.h[1]<c.h[0]){swap(c.h[0],c.h[1]);sg=-1;}sx=c.h[0].first;sy=c.h[0].second;
  for(auto&p:c.h){p.first-=sx;p.second-=sy;}for(auto&p:c.s){p.first-=sx;p.second-=sy;}return sg;}
static string str(LL z){string s;bool neg=z<0;if(neg)z=-z;if(z==0)s="0";while(z){s+=char('0'+(int)(z%10));z/=10;}if(neg)s+='-';reverse(s.begin(),s.end());return s;}
int main(int a,char**v){
  if(a<5||(v[1][0]!='d'&&v[1][0]!='p')){printf("usage: pair d|p hops g J1 J2 ...\n");return 1;}
  bool dw=v[1][0]=='d';int hops=atoi(v[2]);int g=atoi(v[3]);
  unordered_map<string,int> id;vector<string> ks;vector<int> br;vector<char> adj;vector<int> I,J;vector<signed char> S;int ext=0;
  auto add=[&](const C&c){string k=key(c);auto it=id.find(k);if(it!=id.end())return it->second;int n=ks.size();id[k]=n;ks.push_back(k);
    int b=0;for(auto&p:c.s){ext=max(ext,max(abs(p.first),abs(p.second)));for(int d=0;d<4;d++){P q(p.first+DX[d],p.second+DY[d]);if(q!=c.h[0]&&q!=c.h[1]&&!has(c.s,q))b++;}}
    ext=max(ext,max(abs(c.h[1].first),abs(c.h[1].second)));br.push_back(b);adj.push_back(abs(c.h[1].first)+abs(c.h[1].second)==1);return n;};
  C c0;c0.h[0]=P(0,0);c0.h[1]=P(1,0);add(c0);c0.h[1]=P(0,1);add(c0);
  size_t lo=0;for(int dep=0;dep<=hops;dep++){size_t hi=ks.size();for(size_t n=lo;n<hi;n++){C c=dec(ks[n]);
      for(int i=0;i<2;i++)for(int d=0;d<4;d++){P x=c.h[i],y(x.first+DX[d],x.second+DY[d]);if(y==c.h[1-i])continue;
        C e=c;bool dy=has(c.s,y);put(e.s,y,false);put(e.s,x,!dy);e.h[i]=y;int sx,sy;int sg=norm(e,sx,sy);if(dw&&((sx+sy)&1))sg=-sg;
        int m;if(dep==hops){auto it=id.find(key(e));if(it==id.end())continue;m=it->second;}else m=add(e);
        I.push_back(n);J.push_back(m);S.push_back(sg);}
      if((n&4095)==0&&rssMB()>560){printf("STOP: memory %.0f MB\n",rssMB());return 1;}}
    lo=hi;}
  size_t n=ks.size();int bad=ext>18;
  {unsigned long long z=88172645463325252ULL;auto rnd=[&](){z^=z<<13;z^=z>>7;z^=z<<17;return (long long)(z%2001)-1000;};  // S symmetric: x.Sy = y.Sx for random integer vectors
   for(int t=0;t<3;t++){vector<long long> x(n),y(n);for(auto&q:x)q=rnd();for(auto&q:y)q=rnd();LL p=0;for(size_t r=0;r<I.size();r++)p+=S[r]*((LL)x[I[r]]*y[J[r]]-(LL)y[I[r]]*x[J[r]]);if(p!=0)bad++;}}
  vector<vector<int>> im;vector<vector<signed char>> sg8;                          // d: the 8 symmetries about a site with the character of d_{x^2-y^2}; p: x->-x and y->-y with the character of p_x
  for(int s=0;s<8;s++){if(!dw&&(s&1))continue;vector<int> m(n);vector<signed char> q(n);for(size_t i=0;i<n;i++){C c=dec(ks[i]),e;
      auto f=[&](P p){if(s&4)p.first=-p.first;for(int k=0;k<(s&3);k++)p=P(-p.second,p.first);return p;};
      e.h[0]=f(c.h[0]);e.h[1]=f(c.h[1]);for(auto&p:c.s)e.s.push_back(f(p));sort(e.s.begin(),e.s.end());int sx,sy;int sn=norm(e,sx,sy);if(dw&&((sx+sy)&1))sn=-sn;if(dw?(s&1):((s&2)!=0)!=((s&4)!=0))sn=-sn;
      auto it=id.find(key(e));if(it==id.end()){printf("symmetry leaves the space\n");return 1;}m[i]=it->second;q[i]=sn;}im.push_back(m);sg8.push_back(q);}
  for(int q=4;q<a;q++){double Jz=atof(v[q]);vector<double> D(n);for(size_t i=0;i<n;i++)D[i]=Jz*(br[i]/2.0+(8-adj[i])*(1+g)/4.0);
    // Lanczos twice: first the lowest eigenvalue, then the vector (floating point, proposal only)
    vector<double> u0(n,0),u,w(n),old(n),al,be,x(n,0),y;u0[0]=dw?sqrt(.5):1;u0[1]=dw?-sqrt(.5):0;int M=140;double e0=0;
    for(int pass=0;pass<2;pass++){u=u0;fill(old.begin(),old.end(),0);
      for(int it=0;it<M;it++){if(pass)for(size_t i=0;i<n;i++)x[i]+=y[it]*u[i];
        for(size_t i=0;i<n;i++)w[i]=D[i]*u[i];for(size_t r=0;r<I.size();r++)w[I[r]]-=S[r]*u[J[r]];
        if(it)for(size_t i=0;i<n;i++)w[i]-=be[it-1]*old[i];double A=0,B=0;for(size_t i=0;i<n;i++)A+=w[i]*u[i];for(size_t i=0;i<n;i++){w[i]-=A*u[i];B+=w[i]*w[i];}B=sqrt(B);
        if(!pass){al.push_back(A);be.push_back(B);if(B<1e-10){M=it+1;break;}}
        for(size_t i=0;i<n;i++){old[i]=u[i];u[i]=w[i]/B;}}
      if(!pass){double l=-20,h=60;for(int z=0;z<80;z++){double m=(l+h)/2,p=1;int c=0;for(int i=0;i<M;i++){p=al[i]-m-(i?be[i-1]*be[i-1]/p:0);if(p==0)p=1e-300;if(p<0)c++;}if(c>0)h=m;else l=m;}e0=(l+h)/2;
        y.assign(M,1.0);for(int k=0;k<4;k++){vector<double> c(M),d(M);double s0=e0-1e-7;c[0]=be[0]/(al[0]-s0);d[0]=y[0]/(al[0]-s0);for(int i=1;i<M;i++){double m=al[i]-s0-be[i-1]*c[i-1];c[i]=be[i]/m;d[i]=(y[i]-be[i-1]*d[i-1])/m;}
          y[M-1]=d[M-1];for(int i=M-2;i>=0;i--)y[i]=d[i]-c[i]*y[i+1];double q=0;for(double z:y)q+=z*z;for(double&z:y)z/=sqrt(q);}}}
    double mx=0;for(double z:x)mx=max(mx,fabs(z));vector<long long> X(n);for(size_t i=0;i<n;i++)X[i]=llround(x[i]/mx*(1<<19));
    int bd=bad;
    {int ns=im.size();vector<long long> Z(n,0);for(int s=0;s<ns;s++)for(size_t i=0;i<n;i++)Z[im[s][i]]+=sg8[s][i]*X[i];X=Z;
      for(int s=0;s<ns;s++)for(size_t i=0;i<n;i++)if(X[im[s][i]]!=sg8[s][i]*X[i])bd++;
      if(X[0]==0||X[1]!=(dw?-X[0]:0))bd++;}
    LL N=0,T=0,B=0,A=0;for(size_t i=0;i<n;i++){LL q=(LL)X[i]*X[i];N+=q;B+=q*br[i];A+=q*adj[i];}for(size_t r=0;r<I.size();r++)T+=(LL)S[r]*X[I[r]]*X[J[r]];
    double E=((double)(-T)+Jz*(double)B/2)/(double)N+Jz*(1+g)/4.0*(8-(double)A/(double)N);
    printf("PAIR %c g %d J %s hops %d states %zu extent %d energy %.6f bad %d X %lld Y %lld N %s T %s B %s A %s\n",dw?'d':'p',g,v[q],hops,n,ext,E,bd,X[0],X[1],str(N).c_str(),str(T).c_str(),str(B).c_str(),str(A).c_str());fflush(stdout);}
  printf("RESULT done (memory %.0f MB)\n",rssMB());return bad?2:0;}
