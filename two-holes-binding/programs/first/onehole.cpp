// FIRST PROGRAM, one hole. Lower bound for one hole in the t-J_z model over all spin states (t = 1, density term g = 1).
// Checks in integers the inequality   phi(c1)+...+phi(c4) <= (V(c)-E) phi(c)   of Section 3 of the paper, for every configuration c.
//   phi = u on a finite set I of flip sets,   phi = G(b) outside I,   b = number of broken bonds,   V = 2J + J b/2.
// Flip sets are bit fields on a 33x33 window centred at the hole. All flip sets with at most 10 broken bonds inside the 15x15 window
// around the hole are listed row by row; components are never used. Floating point proposes u and G, integers decide.
// usage: onehole J*1000:E*10000 ...        last line RESULT True only if every bound is proved
#include <bitset>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <set>
#include <array>
#include <cmath>
#include <algorithm>
#include <unordered_map>
#include <functional>
using namespace std; typedef __int128 LL;
const int W=33,H0=W*W/2,R=7,BE=10,BMAX=60; typedef bitset<W*W> S; const int off[4]={1,-1,W,-W};
// broken bonds; bonds that end at the hole are left out
int brk(const S&s){S a=(s^(s>>1)),b=(s^(s>>W));a.reset(H0);a.reset(H0-1);b.reset(H0);b.reset(H0-W);return a.count()+b.count();}
// the hole goes to its k-th neighbour y; the spin of y lands on the old place of the hole, there flipped <-> unflipped; new centre y
S move(const S&s,int k){int y=H0+off[k];S t=s;bool d=t[y];t.reset(y);t[H0]=!d;int o=off[k];return o>0?(t>>o):(t<<-o);}
typedef array<int,4> A4;
A4 deltas(const S&s){A4 q;int b=brk(s);for(int k=0;k<4;k++)q[k]=brk(move(s,k))-b;sort(q.begin(),q.end());return q;}
set<pair<A4,int>> cons;set<A4> pats;unordered_map<S,int> id;vector<S> I;long long nlist=0;int pass=1;S within,near12;vector<S> roots;
void visit(const S&s,int b){nlist++;
  if(pass==1){if(b<=8&&(s&near12).any()&&(s&~within).none())roots.push_back(s);return;}
  A4 q=deltas(s);if(!id.count(s))cons.insert({q,b});for(int e=b+4;e<=BE;e+=2)cons.insert({q,e});}
void rec(int pos,S&s,int b){ // sites of the window one after the other; bonds to the left and upwards are counted when a site is decided
  const int n=2*R+1;int c=W/2;
  if(pos==n*n){int e=s[(c+R)*W+c+R];for(int i=0;i<n;i++)if(s[(c+R)*W+c-R+i])e++;
    if(b+e<=BE){if(brk(s)!=b+e){printf("COUNT ERROR\n");exit(1);}visit(s,b+e);}return;}
  int r=c-R+pos/n,q=c-R+pos%n,i=r*W+q;if(i==H0){rec(pos+1,s,b);return;}
  int e0=0;if(pos%n==0&&pos>=n)e0+=s[(r-1)*W+c+R];
  for(int v=0;v<2;v++){int e=e0;if(i-1!=H0)e+=(s[i-1]!=(bool)v);if(i-W!=H0)e+=(s[i-W]!=(bool)v);
    if(b+e<=BE){s[i]=v;rec(pos+1,s,b+e);s[i]=0;}}}
struct Out{int b;vector<int> in,out;};   // state outside I with a neighbour in I: its b, its neighbours inside (index) and outside (their b)
int main(int ac,char**av){
  auto ball=[&](vector<S> lev,int dep){for(int k=0;k<dep;k++){vector<S> nw;for(auto&s:lev)for(int j=0;j<4;j++){S t=move(s,j);if(!id.count(t)){id[t]=I.size();I.push_back(t);nw.push_back(t);}}lev=nw;}};
  S z;id[z]=0;I.push_back(z);ball({z},9);size_t n1=I.size();
  {S s0;pass=1;for(int a=-6;a<=6;a++)for(int b=-6;b<=6;b++){if(abs(a)+abs(b)<=6)within[H0+a*W+b]=1;if(abs(a)+abs(b)<=2&&(a||b))near12[H0+a*W+b]=1;}
   rec(0,s0,0);vector<S> rt;for(auto&t:roots)if(!id.count(t)){id[t]=I.size();I.push_back(t);rt.push_back(t);}ball(rt,3);pass=2;nlist=0;}
  S s;rec(0,s,0);
  int P[12],np=0;for(int a=-2;a<=2;a++)for(int b=-2;b<=2;b++)if(abs(a)+abs(b)<=2&&(a||b))P[np++]=H0+a*W+b;
  if(np!=12)return 1;
  for(int m=0;m<4096;m++){S t;for(int k=0;k<12;k++)t[P[k]]=(m>>k)&1;int bl=0;
    for(int k=0;k<4;k++)for(int l=0;l<4;l++){int y=H0+off[k],x=y+off[l];if(x!=H0)bl+=(t[y]!=t[x]);}
    A4 q=deltas(t);pats.insert(q);for(int b=max(BE+1,bl);b<=BMAX;b++)cons.insert({q,b});}
  int N=I.size(),ext=0;vector<int> bi(N);vector<A4> nn(N);vector<Out> os;unordered_map<S,int> oid;vector<vector<int>> oe(N);
  for(int i=0;i<N;i++){bi[i]=brk(I[i]);for(int x=0;x<W*W;x++)if(I[i][x])ext=max(ext,max(abs(x/W-W/2),abs(x%W-W/2)));
    for(int k=0;k<4;k++){S t=move(I[i],k);auto it=id.find(t);nn[i][k]=it!=id.end()?it->second:-1;if(it!=id.end())continue;
      auto jt=oid.find(t);int o;
      if(jt==oid.end()){Out w;w.b=brk(t);for(int l=0;l<4;l++){S g=move(t,l);auto gt=id.find(g);if(gt!=id.end())w.in.push_back(gt->second);else w.out.push_back(brk(g));}o=os.size();oid[t]=o;os.push_back(w);}
      else o=jt->second;oe[i].push_back(o);}}
  printf("flip sets with b<=10 in the 15x15 window: %lld   set I: %d (ball around the Neel state %zu)   extent of I: %d   rules (pattern,b): %zu   states next to I: %zu\n",nlist,N,n1,ext,cons.size(),os.size());fflush(stdout);
  bool all=ext<=W/2-3&&ac>1;
  for(int a=1;a<ac;a++){long j,e;if(sscanf(av[a],"%ld:%ld",&j,&e)!=2){all=false;continue;}
    auto w=[&](int b){return (long long)20*j+5*j*b-e;};   // 10^4 (V-E)
    // proposal for G
    vector<double> G(BMAX+12,1.0);
    for(int it=0;it<6000;it++){vector<double> K(G.size(),0.0);for(auto&c:cons){double q=0;for(int x:c.first)q+=G[c.second+x];K[c.second]=max(K[c.second],q*1e4/w(c.second));}
      double mx=0;for(int b=0;b<=BMAX;b++){if(K[b]>0)K[b]=.5*(K[b]+G[b]);mx=max(mx,K[b]);}for(int b=0;b<=BMAX;b++)G[b]=K[b]/mx;for(size_t b=BMAX+1;b<G.size();b++)G[b]=G[BMAX];}
    // proposal for u: (V-E) u - sum of u over the neighbours in I = sum of G over the neighbours outside I (+ a small surplus), conjugate gradients
    auto mul=[&](const vector<double>&x,vector<double>&y){for(int i=0;i<N;i++){double q=w(bi[i])/1e4*x[i];for(int k=0;k<4;k++)if(nn[i][k]>=0)q-=x[nn[i][k]];y[i]=q;}};
    vector<double> u(N,0.0),f(N),r,p,Ap(N);for(int i=0;i<N;i++){double q=0;for(int o:oe[i])q+=G[os[o].b];f[i]=q;}
    for(int round=0;round<2;round++){if(round)for(int i=0;i<N;i++)f[i]+=1e-6*fabs(u[i]);
      mul(u,Ap);r=f;double rr=0,ff=0;for(int i=0;i<N;i++){r[i]-=Ap[i];rr+=r[i]*r[i];ff+=f[i]*f[i];}p=r;
      for(int it=0;it<30000&&rr>1e-26*ff;it++){mul(p,Ap);double q=0;for(int i=0;i<N;i++)q+=p[i]*Ap[i];if(!(q>0))break;double al=rr/q,r2=0;for(int i=0;i<N;i++){u[i]+=al*p[i];r[i]-=al*Ap[i];r2+=r[i]*r[i];}double be=r2/rr;rr=r2;for(int i=0;i<N;i++)p[i]=r[i]+be*p[i];}
      double ch=1;for(int it=0;it<20000&&ch>1e-10;it++){ch=0;for(int i=0;i<N;i++){double q=f[i];for(int k=0;k<4;k++)if(nn[i][k]>=0)q+=u[nn[i][k]];q/=w(bi[i])/1e4;ch=max(ch,fabs(q-u[i])/fabs(q));u[i]=q;}}} // sweeps: small components get full relative accuracy
    // integers
    const double SC=pow(2,84);vector<LL> g(G.size()),v(N);for(size_t b=0;b<g.size();b++)g[b]=max((LL)1,(LL)(G[min((int)b,BMAX)]*SC));
    bool fin=true;for(int i=0;i<N;i++){if(!(fabs(u[i])<1e4))fin=false;else v[i]=(LL)(u[i]*SC);}
    bool t1=true,t2=true,t3=fin,t4=fin;
    for(auto&c:cons){LL q=0;for(int x:c.first)q+=g[c.second+x];if(q*10000>(LL)w(c.second)*g[c.second])t1=false;}                          // outside I, b<=60
    for(auto&q:pats)for(int b=BMAX+1;b<=BMAX+3;b++){LL y=0;for(int x:q)y+=g[b+x];if(y*10000>(LL)w(b)*g[b])t2=false;}if(w(BMAX+4)<40000)t2=false; // b>60
    for(int i=0;i<N&&t3;i++){LL q=0;for(int k=0;k<4;k++)if(nn[i][k]>=0)q+=v[nn[i][k]];for(int o:oe[i])q+=g[os[o].b];if(v[i]<=0||q*10000>(LL)w(bi[i])*v[i])t3=false;} // in I
    long bad=0;if(t4)for(auto&o:os){LL q=0;for(int i:o.in)q+=v[i];for(int b:o.out)q+=g[b];if(q*10000>(LL)w(o.b)*g[o.b])bad++;}t4=t4&&bad==0;               // next to I
    bool ok=t1&&t2&&t3&&t4;all&=ok;
    printf("J=%.3f E=%.4f  outside %d  large b %d  in I %d  next to I %d (%ld bad)  => %s\n",j/1e3,e/1e4,t1,t2,t3,t4,bad,ok?"PROVED":"NOT PROVED");fflush(stdout);}
  printf("RESULT %s\n",all?"True":"False");return all?0:2;}
