// blocks_two.cpp : second, separately written program for the closing ratio on the patch of three hexagons.
// Differences to blocks_one.cpp: own list of the patch; whole matchings on the 24 sites are compared directly (no reduced diagrams); Young's orthogonal form instead of polytabloids;
// orthonormal label basis from the eigenvectors of the overlap matrix of each leg pattern instead of a subset of vectors; flux carried by one outer edge.
// usage: blocks_two d lambda flux hi lo     (hi, lo decimal numbers). lambda like 3,1 or 0
#include <iostream>
#include <iomanip>
#include <vector>
#include <map>
#include <string>
#include <sstream>
#include <cmath>
#include <cstring>
#include <algorithm>
#include <numeric>
extern "C"{ void dsyev_(const char*,const char*,const int*,double*,const int*,double*,double*,const int*,int*); void dpotrf_(const char*,const int*,double*,const int*,int*); }
using std::vector; using std::cout; typedef vector<int> Vi;
int d; double sd; bool anti;
// ---------- patch: 13 triangles; inner vertex w = 0, its neighbours 1 (= n), 2, 3; faces: (0,1,2), (0,2,3), (0,3,1)
// sites: every triangle has three sites listed anticlockwise. built from coordinates below
struct Tri{int s[3];}; vector<Tri> tri; int nsite=0,nleg=0; Vi legsite; int gsite=-1;
struct P3{int t,x,y; bool operator<(const P3&o)const{return t!=o.t?t<o.t:x!=o.x?x<o.x:y<o.y;}};
static P3 nbr(P3 v,int k){ if(v.t==0)return k==0?P3{1,v.x,v.y}:k==1?P3{1,v.x-1,v.y}:P3{1,v.x,v.y-1}; return k==0?P3{0,v.x,v.y}:k==1?P3{0,v.x+1,v.y}:P3{0,v.x,v.y+1}; } // k = 0,1,2 anticlockwise for both types
static void build(){ vector<P3> v={{0,1,0},{1,1,0},{1,0,0},{1,1,-1}}; std::map<P3,int> id; for(int i=0;i<4;i++)id[v[i]]=i; // centre and neighbours, then the third shell: close the three faces
  for(int i=1;i<4;i++)for(int k=0;k<3;k++){P3 q=nbr(v[i],k); if(!id.count(q)){id[q]=v.size();v.push_back(q);}} // 6 vertices at distance 2
  int n2=v.size(); std::map<P3,int> cnt; for(int i=4;i<n2;i++)for(int k=0;k<3;k++){P3 q=nbr(v[i],k); if(!id.count(q))cnt[q]++;} for(auto&c:cnt)if(c.second==2){id[c.first]=v.size();v.push_back(c.first);} // opposite vertices of the three faces
  std::map<std::pair<int,int>,int> es; tri.resize(v.size()); for(size_t i=0;i<v.size();i++)for(int k=0;k<3;k++){auto it=id.find(nbr(v[i],k)); if(it==id.end()){tri[i].s[k]=nsite;legsite.push_back(nsite++);} else {std::pair<int,int> key=std::minmax((int)i,it->second); auto e=es.find(key); if(e==es.end()){es[key]=nsite;tri[i].s[k]=nsite++;} else tri[i].s[k]=e->second;}} nleg=legsite.size();
  // face of w opposite to n = 1: contains 2, 3; its opposite vertex o: adjacent to one neighbour of 2 and one of 3. flux edge = edge from o to the neighbour of 2
  for(size_t o=n2;o<v.size();o++){ bool near1=false; int e2=-1; for(int k=0;k<3;k++){auto it=id.find(nbr(v[o],k)); if(it==id.end())continue; int q=it->second; for(int j=0;j<3;j++){auto z=id.find(nbr(v[q],j)); if(z==id.end())continue; if(z->second==1)near1=true; if(z->second==2)e2=es[std::minmax((int)o,q)];}} if(!near1&&e2>=0)gsite=e2; } }
struct Cov{ Vi mate; vector<signed char> sg; Vi own; }; // own[site] = triangle that uses it (or -1 = free leg)
static void covs(size_t t,Cov&c,vector<char>&used,vector<Cov>&out){ if(t==tri.size()){ for(int s=0;s<nsite;s++)if(c.mate[s]<0){bool leg=std::find(legsite.begin(),legsite.end(),s)!=legsite.end(); if(!leg)return;} out.push_back(c); return; }
  covs(t+1,c,used,out); for(int k=0;k<3;k++){int a=tri[t].s[k],b=tri[t].s[(k+1)%3]; if(c.mate[a]>=0||c.mate[b]>=0)continue; c.mate[a]=b;c.mate[b]=a;c.sg[a]=1;c.sg[b]=-1;c.own[a]=c.own[b]=t; covs(t+1,c,used,out); c.mate[a]=c.mate[b]=-1;c.own[a]=c.own[b]=-1;} }
// ---------- Young's orthogonal form
int p,F; Vi lam; vector<Vi> tab; std::map<Vi,vector<double>> rep; vector<vector<double>> gen;
static void tabs(Vi&w,Vi&c,int k){ if(k==p){tab.push_back(w);return;} for(size_t r=0;r<lam.size();r++)if(c[r]<lam[r]&&(r==0||c[r]<c[r-1])){w[k]=r;c[r]++;tabs(w,c,k+1);c[r]--;} }
static void young(){ if(p==0){F=1;return;} Vi w(p),c(lam.size(),0); tabs(w,c,0); F=tab.size(); auto cont=[&](const Vi&t,int k){int col=0; for(int i=0;i<k;i++)col+=t[i]==t[k]; return col-t[k];}; for(int i=0;i+1<p;i++){ vector<double> G(F*F,0.); for(int a=0;a<F;a++){int r=cont(tab[a],i+1)-cont(tab[a],i); G[a*F+a]=1./r; Vi t=tab[a]; std::swap(t[i],t[i+1]); auto it=std::find(tab.begin(),tab.end(),t); if(it!=tab.end()&&abs(r)>1)G[a*F+(it-tab.begin())]=sqrt(1.-1./((double)r*r));} gen.push_back(G);} }
static const vector<double>& rho(const Vi&pi){ auto it=rep.find(pi); if(it!=rep.end())return it->second; vector<double> R(F*F,0.); for(int i=0;i<F;i++)R[i*F+i]=1; Vi q=pi; bool ch=true; vector<int> word; while(ch){ch=false; for(int i=0;i+1<p;i++)if(q[i]>q[i+1]){std::swap(q[i],q[i+1]);word.push_back(i);ch=true;}} // pi = product of adjacent transpositions
  for(int i=(int)word.size()-1;i>=0;i--){ vector<double> T(F*F,0.); auto&G=gen[word[i]]; for(int a=0;a<F;a++)for(int b=0;b<F;b++)if(G[a*F+b]!=0)for(int c=0;c<F;c++)T[a*F+c]+=G[a*F+b]*R[b*F+c]; R=T; } return rep[pi]=R; }
struct Half{ Vi mate; Vi fr; }; static void halves(const Vi&o,size_t i,int need,Half&h,vector<Half>&out){ while(i<o.size()&&h.mate[o[i]]!=-2)i++; if(i==o.size()){ if(need==0){Half g=h; g.fr.clear(); for(int s:o)if(h.mate[s]==-1)g.fr.push_back(s); out.push_back(g);} return; } if(need>0){h.mate[o[i]]=-1;halves(o,i+1,need-1,h,out);h.mate[o[i]]=-2;} for(size_t j=i+1;j<o.size();j++)if(h.mate[o[j]]==-2){h.mate[o[i]]=o[j];h.mate[o[j]]=o[i];halves(o,i+1,need,h,out);h.mate[o[i]]=h.mate[o[j]]=-2;} }
// overlap of two full matchings (covering + half matching). orientation of a half-matching pair: lower site first
static double overlap(const Cov*c1,const Half&h1,const Cov*c2,const Half&h2,Vi&pi,vector<char>&seen){ std::fill(seen.begin(),seen.end(),0); double v=1; auto step=[&](const Cov*c,const Half&h,int s,int&sg)->int{ int m=c?c->mate[s]:-1; if(m>=0){if(anti)sg*=c->sg[s];return m;} m=h.mate[s]; if(m<0)return -1; if(anti)sg*=(s<m)?1:-1; return m; };
  // norm of the pairs: covering pairs carry 1/sqrt d each
  int sgn=1; for(size_t i=0;i<h1.fr.size();i++){ int s=h1.fr[i]; seen[s]=1; int k=0; while(true){ int t=step(c2,h2,s,sgn); if(t<0)break; k++; seen[t]=1; int u=step(c1,h1,t,sgn); if(u<0)return 0; k++; seen[u]=1; s=u; } if(anti&&(k/2)%2)sgn=-sgn; int j=std::find(h2.fr.begin(),h2.fr.end(),s)-h2.fr.begin(); if(j==(int)h2.fr.size())return 0; pi[i]=j; }
  for(int s0=0;s0<nsite;s0++)if(!seen[s0]){ if(!c1&&h1.mate[s0]==-3)continue; int s=s0,k=0; do{ int t=step(c2,h2,s,sgn); if(t<0)return 0; k++; seen[t]=1; s=step(c1,h1,t,sgn); if(s<0)return 0; k++; seen[s]=1; }while(s!=s0); if(anti&&(k/2)%2)sgn=-sgn; v*=d; } return v*sgn; }
int main(int argc,char**argv){ d=atoi(argv[1]); anti=d%2==0; sd=sqrt((double)d); std::stringstream f(argv[2]); std::string q; while(std::getline(f,q,','))if(atoi(q.c_str())>0)lam.push_back(atoi(q.c_str())); p=std::accumulate(lam.begin(),lam.end(),0); int flux=atoi(argv[3]); double hi=atof(argv[4]),lo=atof(argv[5]); build(); if(tri.size()!=13||nsite!=24||nleg!=9||gsite<0){cout<<"RESULT patch FAIL\n";return 1;} young();
  vector<Cov> all; {Cov c; c.mate.assign(nsite,-1);c.sg.assign(nsite,0);c.own.assign(nsite,-1); vector<char> u; covs(0,c,u,all);} if(all.size()!=2048){cout<<"RESULT coverings "<<all.size()<<" FAIL\n";return 1;}
  std::map<Vi,vector<Cov*>> by; for(auto&c:all){Vi o; for(int s:legsite)if(c.mate[s]<0)o.push_back(s); by[o].push_back(&c);} // free legs
  struct Blk{Vi o; vector<Cov*> cs; vector<Half> h; int off,n; int kind;}; std::map<size_t,vector<double>> tr; std::map<size_t,int> rk; vector<Blk> B; int N=0; Vi pi(p); vector<char> seen(nsite);
  for(auto&z:by){ size_t k=z.first.size(); if((int)k<p||(k-p)%2)continue; Blk b; b.o=z.first;b.cs=z.second; Half h; h.mate.assign(nsite,-3); for(int s:b.o)h.mate[s]=-2; halves(b.o,0,p,h,b.h); if(!rk.count(k)){ int M=b.h.size()*F; vector<double> G((size_t)M*M,0.),ev(M),wk(1); for(size_t x=0;x<b.h.size();x++)for(size_t y=0;y<b.h.size();y++){ // overlap without covering: only the free legs exist
            std::fill(seen.begin(),seen.end(),0); for(int s=0;s<nsite;s++)if(b.h[x].mate[s]==-3)seen[s]=1; double v=1; int sgn=1; bool zero=false; const Half&h1=b.h[x],&h2=b.h[y]; auto st=[&](const Half&h,int s){int m=h.mate[s]; if(anti&&m>=0&&s>m)sgn=-sgn; return m;}; for(size_t i=0;i<h1.fr.size()&&!zero;i++){int s=h1.fr[i];seen[s]=1;int kk=0; while(true){int t=st(h2,s); if(t<0)break; kk++;seen[t]=1; int u=st(h1,t); if(u<0){zero=true;break;} kk++;seen[u]=1;s=u;} if(zero)break; if(anti&&(kk/2)%2)sgn=-sgn; pi[i]=std::find(h2.fr.begin(),h2.fr.end(),s)-h2.fr.begin();} if(zero)continue; for(int s0=0;s0<nsite&&!zero;s0++)if(!seen[s0]){int s=s0,kk=0; do{int t=st(h2,s); if(t<0){zero=true;break;} kk++;seen[t]=1;s=st(h1,t); if(s<0){zero=true;break;} kk++;seen[s]=1;}while(s!=s0); if(anti&&(kk/2)%2)sgn=-sgn; v*=d;} if(zero)continue; auto&R=rho(pi); for(int i=0;i<F;i++)for(int j=0;j<F;j++)G[(x*F+i)*(size_t)M+y*F+j]=v*sgn*R[i*F+j]; }
          int lw=-1,inf; dsyev_("V","L",&M,G.data(),&M,ev.data(),wk.data(),&lw,&inf); lw=wk[0]; wk.resize(lw); dsyev_("V","L",&M,G.data(),&M,ev.data(),wk.data(),&lw,&inf); int r=0; double top=ev[M-1]; if(ev[0]<-1e-9*top){cout<<"RESULT overlap not positive FAIL\n";return 1;} vector<double> T; for(int j=0;j<M;j++)if(ev[j]>1e-9*top){r++; for(int i=0;i<M;i++)T.push_back(G[(size_t)j*M+i]/sqrt(ev[j]));} rk[k]=r; tr[k]=T; cout<<"free legs "<<k<<" vectors "<<M<<" rank "<<r<<"\n"; }
    b.n=rk[k]; b.off=N; N+=b.n; B.push_back(b); }
  if(N==0){cout<<"RESULT d "<<d<<" lambda "<<argv[2]<<" empty OK\n";return 0;}
  vector<double> A((size_t)N*N,0.),C((size_t)N*N,0.); auto same=[&](const Cov&x,const Cov&y,int t){for(int k=0;k<3;k++){int s=tri[t].s[k]; if((x.own[s]==t)!=(y.own[s]==t))return false;}return true;};
  for(size_t a=0;a<B.size();a++)for(size_t b=0;b<=a;b++){ auto&X=B[a];auto&Y=B[b]; int M=X.h.size()*F,L=Y.h.size()*F; vector<double> U((size_t)M*L,0.),W((size_t)M*L,0.); bool any=false; for(Cov*c1:X.cs)for(Cov*c2:Y.cs){ if(!same(*c1,*c2,1))continue; bool cw=same(*c1,*c2,0); double sg=1; if(flux){ // sign if the arrow on the flux edge differs
          if(c1->own[gsite]!=c2->own[gsite])sg=-1; } int np=0; for(int s=0;s<nsite;s++)np+=(c1->mate[s]>=0)+(c2->mate[s]>=0); double nm=sg*pow(sd,-(np/2)); any=true;
        for(size_t x=0;x<X.h.size();x++)for(size_t y=0;y<Y.h.size();y++){ double v=overlap(c1,X.h[x],c2,Y.h[y],pi,seen); if(v==0)continue; v*=nm; auto&R=rho(pi); for(int i=0;i<F;i++)for(int j=0;j<F;j++){double r=v*R[i*F+j]; U[(x*F+i)*(size_t)L+y*F+j]+=r; if(cw)W[(x*F+i)*(size_t)L+y*F+j]+=r;} } }
    if(!any)continue; auto&T1=tr[X.o.size()],&T2=tr[Y.o.size()]; for(int s=0;s<2;s++){ auto&Z=s?W:U; auto&O=s?A:C; vector<double> H((size_t)X.n*L,0.); for(int i=0;i<X.n;i++)for(int m=0;m<M;m++){double t=T1[(size_t)i*M+m]; if(t!=0)for(int l=0;l<L;l++)H[(size_t)i*L+l]+=t*Z[(size_t)m*L+l];} for(int i=0;i<X.n;i++)for(int j=0;j<Y.n;j++){double t=0; for(int l=0;l<L;l++)t+=H[(size_t)i*L+l]*T2[(size_t)j*L+l]; O[(size_t)(X.off+i)*N+Y.off+j]=t; O[(size_t)(Y.off+j)*N+X.off+i]=t;} } }
  // certificate: hi*C - A and A - lo*C, shift for rounding: entries are sums of at most 64*M terms, relative error 1e-13 of the absolute sums (all diagonal entries are about 8)
  double tC=0; for(int i=0;i<N;i++)tC+=C[(size_t)i*N+i]; double sh=1e-15*(N+100)*(tC/N)*sqrt((double)N)*4; bool good=true; for(int s=0;s<2;s++){ vector<double> M((size_t)N*N); for(size_t i=0;i<M.size();i++)M[i]=s?A[i]-lo*C[i]:hi*C[i]-A[i]; for(int i=0;i<N;i++)M[(size_t)i*N+i]-=sh; int inf; dpotrf_("U",&N,M.data(),&N,&inf); double mn=1e9; for(int i=0;i<N;i++)mn=std::min(mn,M[(size_t)i*N+i]); cout<<(s?" A-lo*C":" hi*C-A")<<" shift "<<sh<<" smallest pivot "<<mn<<(inf?" FAIL":" positive")<<"\n"; good=good&&!inf; }
  cout<<"RESULT d "<<d<<" lambda "<<argv[2]<<" flux "<<flux<<" size "<<N<<" mean diagonal "<<tC/N<<" in ["<<lo<<","<<hi<<"] "<<(good?"OK":"FAIL")<<"\n"; return good?0:1; }
