// blocks_one.cpp - program one. One total spin J = p/2 at a time. The labels with total spin J and the largest S_z are described by
// a pattern of the legs, non-crossing arcs (singlets) between free outer end spins, and p free outer end spins that point up.
// The spins inside a chain or a side are integrated out by hand: a strand is a product of factors 2^(-bonds/2) and of the matrix eps, eps^2 = -1.
//
// Lattice L(l,k): every edge of the honeycomb lattice carries a chain of l spins 1/2, every side of a triangle 2k additional spins.
// L(2,0) is the star lattice, L(1,0) the kagome lattice. Patches: 13 (three hexagons at w), 19 (five hexagons at w and the two neighbours of w other than n), hex.
//
//   blocks_one PATCH l k CLOSED FLUX p cert HI LO DEN    LO rho <= rho^{w closed} <= HI rho (divided by DEN) for total spin p/2; two Cholesky factorisations
//   blocks_one PATCH l k CLOSED FLUX p ratio             smallest and largest closing ratio (small patches, floating point, not rigorous)
// CLOSED = n: the neighbour n of w is closed; CLOSED = -: nothing is closed. FLUX = -, or a list of faces such as 3,4 that carry a sign -1.
// Faces: 0 = the face at w that does not contain n, 1 and 2 = the faces at w and n, 3 and 4 = the two outer faces of the patch 19.
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <sstream>
#include <string>
#include <vector>
#include <sys/resource.h>
using namespace std; typedef uint64_t U; typedef array<int,3> V3;
extern "C" {
void dtrsm_(const char*,const char*,const char*,const char*,int*,int*,double*,double*,int*,double*,int*);
void dgemm_(const char*,const char*,int*,int*,int*,double*,double*,int*,double*,int*,double*,double*,int*);
void dpotrf_(const char*,int*,double*,int*,int*);
void dsygv_(int*,const char*,const char*,int*,double*,int*,double*,int*,double*,double*,int*,int*);
}
// honeycomb lattice: (0,x,y) = A(x,y) is joined to (1,x,y), (1,x-1,y), (1,x,y-1)
static vector<V3> neighbours(V3 v){ int x=v[1],y=v[2]; if(v[0]==0)return {{1,x,y},{1,x-1,y},{1,x,y-1}}; return {{0,x,y},{0,x+1,y},{0,x,y+1}}; }
static void position(V3 v,double&X,double&Y){ X=v[1]+.5*v[2]; Y=v[2]*sqrt(3)/2; if(v[0]==1){ X+=.5; Y+=sqrt(3)/6; } }
static vector<V3> face(int x,int y){ return {{0,x+1,y},{1,x,y},{0,x,y+1},{1,x,y+1},{0,x+1,y+1},{1,x+1,y}}; }
struct Edge{ int u,su,w,sw; };                                                 // vertex u with its slot su, vertex w with its slot sw; w = -1: a leg
struct Link{ array<signed char,24> m; int arcs; };                             // m[i]: other end of the arc at leg i, -1: spin up, -2: the leg has no free outer spin
struct Term{ signed char mate[24],g[24]; double w; bool cl; };                 // one difference: mate[i] = other end of the strand at leg i, g[i] = its phase (power of eps), w = weight, cl = closed at w

int main(int argc,char**a){
  if(argc<8){ puts("blocks_one PATCH l k CLOSED FLUX p MODE ..."); return 2; }
  auto T0=chrono::steady_clock::now(); auto seconds=[&]{ return chrono::duration<double>(chrono::steady_clock::now()-T0).count(); };
  string name=a[1]; int l=atoi(a[2]),k=atoi(a[3]); bool closed=string(a[4])=="n"; int P=atoi(a[6]); string mode=a[7];
  vector<vector<V3>> F; V3 w,nn; if(name=="19"){ F={face(0,0),face(0,1),face(1,0),face(-1,1),face(1,-1)}; w={0,1,1}; nn={1,1,1}; } else if(name=="13"){ F={face(-1,0),face(0,0),face(0,-1)}; w={1,0,0}; nn={0,1,0}; } else if(name=="hex"){ F={face(0,0)}; w={0,1,0}; nn={1,0,0}; } else return 2;
  vector<V3> Q; for(auto&f:F)for(auto v:f)if(find(Q.begin(),Q.end(),v)==Q.end())Q.push_back(v); int n=Q.size(); auto id=[&](V3 v){ auto i=find(Q.begin(),Q.end(),v); return i==Q.end()?-1:int(i-Q.begin()); }; int W=id(w),N=id(nn); if(W<0||N<0)return 2;
  // edges, slots anticlockwise around each vertex
  vector<Edge> E; vector<array<int,3>> inc(n); vector<vector<V3>> nbs(n);
  for(int i=0;i<n;i++){ double x0,y0; position(Q[i],x0,y0); auto Z=neighbours(Q[i]); sort(Z.begin(),Z.end(),[&](V3 p,V3 q){ double x,y,X,Y; position(p,x,y); position(q,X,Y); return atan2(y-y0,x-x0)<atan2(Y-y0,X-x0); }); nbs[i]=Z; }
  for(int i=0;i<n;i++)for(int s=0;s<3;s++){ int j=id(nbs[i][s]); if(j<0||i<j){ int sw=-1; if(j>=0)for(int q=0;q<3;q++)if(id(nbs[j][q])==i)sw=q; inc[i][s]=E.size(); if(j>=0)inc[j][sw]=E.size(); E.push_back({i,s,j,sw}); } }
  int ne=E.size(); vector<int> legs; for(int e=0;e<ne;e++)if(E[e].w<0)legs.push_back(e);
  { double cx=0,cy=0; for(auto&v:Q){ double x,y; position(v,x,y); cx+=x/n; cy+=y/n; } auto angle=[&](int e){ double x,y,X,Y; position(Q[E[e].u],x,y); position(nbs[E[e].u][E[e].su],X,Y); return atan2((y+Y)/2-cy,(x+X)/2-cx); }; sort(legs.begin(),legs.end(),[&](int p,int q){ return angle(p)<angle(q); }); }
  int L=legs.size(); vector<int> legix(ne,-1); for(int i=0;i<L;i++)legix[legs[i]]=i;
  // coverings: bit e = 1 if the end spin at u is paired inside the triangle u; at the other end the opposite (l odd) or the same (l even)
  vector<U> pat; { vector<int> last(n,0); for(int v=0;v<n;v++)for(int s=0;s<3;s++)last[v]=max(last[v],inc[v][s]); vector<vector<int>> done(ne); for(int v=0;v<n;v++)done[last[v]].push_back(v);
    function<void(int,U)> go=[&](int e,U p){ if(e==ne){ pat.push_back(p); return; } for(int b=0;b<2;b++){ U q=p|(U(b)<<e); bool ok=true; for(int v:done[e]){ int s=0; for(int t=0;t<3;t++){ int g=inc[v][t],u=(q>>g)&1; if(E[g].w==v)u=(l&1)?!u:u; s+=u; } if(s&1)ok=false; } if(ok)go(e+1,q); } }; go(0,0); }
  auto used=[&](U p,int v,int s){ int g=inc[v][s],u=(p>>g)&1; if(E[g].w==v)u=(l&1)?!u:u; return u; };
  auto nofree=[&](U p,int i){ int u=(p>>legs[i])&1; return (l&1)?u:!u; };      // the outer end spin of leg i is not free
  vector<vector<U>> by(1<<L); for(U p:pat){ U m=0; for(int i=0;i<L;i++)if(nofree(p,i))m|=U(1)<<i; by[m].push_back(p); } vector<U> ins; for(U m=0;m<(U(1)<<L);m++)if(by[m].size())ins.push_back(m); size_t cov=by[ins[0]].size(); for(U m:ins)if(by[m].size()!=cov)return 2;
  vector<U> cyc; for(U p:by[ins[0]])cyc.push_back(p^by[ins[0]][0]);           // the cycles inside the patch
  U sign=0; if(string(a[5])!="-"){ stringstream s(a[5]); string t; while(getline(s,t,',')){ size_t f=atoi(t.c_str()); if(f>=F.size())return 2; bool found=false; for(int e=0;e<ne&&!found;e++)if(E[e].w>=0){ int m=0; bool in=false; for(size_t g=0;g<F.size();g++)if(count(F[g].begin(),F[g].end(),Q[E[e].u])&&count(F[g].begin(),F[g].end(),Q[E[e].w])){ m++; in|=g==f; } if(in&&m==1){ sign^=U(1)<<e; found=true; } } } }
  U eN=0,eW=0; for(int s=0;s<3;s++){ if(closed)eN|=U(1)<<inc[N][s]; eW|=U(1)<<inc[W][s]; }
  // the basis for total spin P/2
  vector<vector<Link>> lk(1<<L); vector<long> off(1<<L,0); long dim=0;
  for(U m:ins){ array<signed char,24> c; c.fill(-2); vector<int> st; int up=0; function<void(int,int)> go=[&](int i,int arcs){ if(i==L){ if(st.empty()&&up==P)lk[m].push_back({c,arcs}); return; } if(m>>i&1){ c[i]=-2; go(i+1,arcs); return; }
      if(st.empty()&&up<P){ c[i]=-1; up++; go(i+1,arcs); up--; } st.push_back(i); go(i+1,arcs); st.pop_back(); if(!st.empty()){ int j=st.back(); st.pop_back(); c[i]=j; c[j]=i; go(i+1,arcs+1); st.push_back(j); } }; go(0,0); off[m]=dim; dim+=lk[m].size(); }
  { vector<double> t(2*L+3,0); t[L]=1; for(int i=0;i<L;i++){ vector<double> u(2*L+3,0); for(int j=0;j<2*L+1;j++){ u[j]+=t[j]; if(j)u[j]+=t[j-1]; u[j]+=t[j+1]; } t=u; } double want=t[L+P]-t[L+P+2];   // multiplicity of the total spin P/2 in (0 + 1/2)^L
    if(fabs(want-dim)>.5){ printf("RESULT size %ld instead of %.0f FAIL\n",dim,want); return 1; } }
  if(dim==0)return 2;
  auto bonds=[&](U p){ int b=0; for(int v=0;v<n;v++)b+=(used(p,v,0)+used(p,v,1)+used(p,v,2))?3*k+1:3*k; for(int e=0;e<ne;e++){ int u=(p>>e)&1; if(l&1)b+=(l-1)/2; else b+=u?(l-2)/2:l/2; } return b; };   // number of singlets
  vector<int> par(1<<L,0); for(U m:ins){ par[m]=bonds(by[m][0])&1; for(U p:by[m])if((bonds(p)&1)!=par[m])return 2; }     // patterns with an odd number are scaled by sqrt 2: all numbers become dyadic
  long bad=0; vector<double> p2(200); for(int i=0;i<200;i++)p2[i]=pow(2.,-i);
  // all differences between the patterns I and J, averaged over the coverings with pattern I
  auto terms=[&](U I,U J){ U p0=by[I][0],q0=by[J][0]; vector<Term> TT;
    for(U z:cyc){ U d=p0^q0^z; if(d&eN)continue; Term t; memset(t.mate,-1,24); memset(t.g,0,24); t.w=0; t.cl=!(d&eW); bool first=true;
      for(U zz:cyc){ U p=p0^zz,q=p^d; int Lb=0; double x=__builtin_popcountll(d&sign)&1?-1:1; U rest=d; signed char g2[24];
        auto walk=[&](int e0,int lg)->int{ int g=0,e=e0,v=E[e].u; if(lg>=0){ Lb+=l-1; if(!(l&1))g+=Q[v][0]==0?3:1; } rest&=~(U(1)<<e);
          while(true){ int i=-1,j=-1; for(int s=0;s<3;s++)if(d>>inc[v][s]&1){ if(inc[v][s]==e)i=s; else j=s; } int sp=used(p,v,0)+used(p,v,1)+used(p,v,2),sq=used(q,v,0)+used(q,v,1)+used(q,v,2);
            if(sp+sq==2){ Lb+=2*k+1; g+=((j-i+3)%3==1)?1:3; }                                                               // one layer uses the side from i to j, the other none
            else if(sp+sq==4){ int h=3-i-j; Lb+=2*(2*k+1); int oi=((h-i+3)%3==1)?1:-1,oj=((h-j+3)%3==1)?1:-1; if(oi*oj<0)g+=2; }   // the two layers use two sides that meet in the slot h
            else { bad++; return 0; }
            int f=inc[v][j]; Lb+=l-1; if(!(l&1))g+=Q[v][0]==0?1:3;
            if(E[f].w<0){ rest&=~(U(1)<<f); if(first){ t.mate[lg]=legix[f]; t.mate[legix[f]]=lg; } g2[lg]=g&3; g2[legix[f]]=(4-(g&3))&3; return 0; }
            if(lg<0&&f==e0)return g&3; rest&=~(U(1)<<f); v=E[f].u==v?E[f].w:E[f].u; e=f; } };
        for(int i=0;i<L;i++)if(rest>>legs[i]&1)walk(legs[i],i);
        while(rest){ int g=walk(__builtin_ctzll(rest),-1); if(g==0)x*=2; else if(g==2)x*=-2; else x=0; }
        if(first){ for(int i=0;i<L;i++)if(t.mate[i]>=0)t.g[i]=g2[i]; first=false; } else for(int i=0;i<L;i++)if(t.mate[i]>i){ int df=(g2[i]-t.g[i])&3; if(df==2)x=-x; else if(df)bad++; }
        int ex=Lb-(par[I]+par[J]); if(ex&1)bad++; t.w+=x*(ex>=0?p2[ex/2]:2.); }
      t.w/=cov; if(t.w!=0)TT.push_back(t); }
    return TT; };
  // value of one difference between two basis vectors: closed loops of strands and arcs give 2 or -2, the up spins of both sides have to be joined
  auto value=[&](const Term&t,U I,const Link&al,const Link&be){ U seen[2]={0,0}; double v=t.w;
    auto run=[&](int s,int i,bool line)->int{ int g=0,s0=s,i0=i; while(true){ seen[s]|=U(1)<<i; int j=t.mate[i]; if(j<0)s=1-s; else { g+=t.g[i]; i=j; s=(I>>i&1)?1:0; } seen[s]|=U(1)<<i; const Link&K=s?be:al; int m=K.m[i];
        if(m==-1){ if(!line||s==s0)return -1; return g&3; } if(m<0){ bad++; return -1; } g+=i<m?1:3; i=m; if(!line&&s==s0&&i==i0)return g&3; } };
    for(int i=0;i<L&&v!=0;i++)if(al.m[i]==-1){ int g=run(0,i,true); if(g<0||(g&1))v=0; else if(g==2)v=-v; }
    for(int i=0;i<L&&v!=0;i++)if(al.m[i]>=0&&!(seen[0]>>i&1)){ int g=run(0,i,false); if(g<0||(g&1))v=0; else v*=g==2?-2:2; }
    for(int i=0;i<L&&v!=0;i++)if(be.m[i]>=0&&!(seen[1]>>i&1)){ int g=run(1,i,false); if(g<0||(g&1))v=0; else v*=g==2?-2:2; }
    if(v!=0)for(int i=0;i<L;i++)if(be.m[i]==-1&&!(seen[1]>>i&1))v=0; return v; };
  auto fill=[&](auto put){ for(size_t ii=0;ii<ins.size();ii++){ U I=ins[ii]; if(lk[I].empty())continue; for(size_t jj=0;jj<=ii;jj++){ U J=ins[jj]; if(lk[J].empty())continue; auto TT=terms(I,J);
      for(size_t x=0;x<lk[I].size();x++)for(size_t y=0;y<lk[J].size();y++){ size_t r=off[I]+x,c=off[J]+y; if(r<c)continue; double sa=0,sb=0; for(auto&t:TT){ double v=value(t,I,lk[I][x],lk[J][y]); sa+=v; if(t.cl)sb+=v; } double sc=ldexp(1.,-(lk[I][x].arcs/2)-(lk[J][y].arcs/2)); put(r,c,sa*sc,sb*sc); } } } };   // r >= c: entries of rho and of rho^w
  size_t D=dim;
  if(mode=="ratio"){ if(D>3000)return 2; vector<double> A(D*D,0.),B(D*D,0.),ev(D),wk(70*D); fill([&](size_t r,size_t c,double x,double y){ A[c*D+r]=x; B[c*D+r]=y; }); if(bad){ puts("RESULT inconsistencies FAIL"); return 1; } int it=1,nd=D,lw=70*D,info; dsygv_(&it,"N","L",&nd,B.data(),&nd,A.data(),&nd,ev.data(),wk.data(),&lw,&info); if(info){ puts("RESULT eigenvalues FAIL"); return 1; }
    printf("RESULT ratio patch %s l %d k %d closed %s flux %s p %d size %zu: %.6f .. %.6f\n",a[1],l,k,a[4],a[5],P,D,ev[0],ev[D-1]); return 0; }
  if(mode!="cert"||argc<11)return 2;
  double hi=atof(a[8]),lo=atof(a[9]),den=atof(a[10]); if(hi>16384||lo>16384||den>16384||hi!=floor(hi)||lo!=floor(lo)||den!=floor(den))return 2; bool all=true;
  const size_t NB=384; size_t nb=(D+NB-1)/NB; vector<size_t> of(nb+1,0); for(size_t j=0;j<nb;j++)of[j+1]=of[j]+min(NB,D-j*NB)*(D-j*NB);        // lower triangle in block columns
  if(of[nb]*8e-6>(getenv("MAXMB")?atof(getenv("MAXMB")):4000)){ puts("RESULT memory limit FAIL"); return 1; }
  for(int test=0;test<2;test++){ double t0=seconds(),cR=test?-lo:hi,cW=test?den:-den; vector<double> M(of[nb],0.); double big=0;                 // test 0: HI rho - DEN rho^w > 0, test 1: DEN rho^w - LO rho > 0
    auto entry=[&](size_t r,size_t c)->double&{ size_t j=c/NB; return M[of[j]+(c-j*NB)*(D-j*NB)+(r-j*NB)]; };
    fill([&](size_t r,size_t c,double x,double y){ entry(r,c)=cR*x+cW*y; big=max(big,fabs(x)); }); if(bad){ printf("RESULT inconsistencies %ld FAIL\n",bad); return 1; }
    double trace=0; for(size_t c=0;c<D;c++)trace+=fabs(entry(c,c)); double shift=2.3e-16*(8.*(D+20)*trace+256.*D*big*(hi+den)); for(size_t c=0;c<D;c++)entry(c,c)-=shift;   // more than 16 times the bound (D+1) 2^-53 trace for the factorisation, and a term for the entries
    bool good=true; double one=1,minus=-1,pivot=1e300;
    for(size_t j=0;j<nb&&good;j++){ int h=D-j*NB,b=min(NB,D-j*NB),info; double*C=M.data()+of[j]; dpotrf_("L",&b,C,&h,&info); if(info){ good=false; break; } for(int i=0;i<b;i++)pivot=min(pivot,C[(size_t)i*h+i]*C[(size_t)i*h+i]);
      int below=h-b; if(below>0){ dtrsm_("R","L","T","N",&below,&b,&one,C,&h,C+b,&h); for(size_t i=j+1;i<nb;i++){ int hh=D-i*NB,wd=min(NB,D-i*NB); double*s=C+(i-j)*NB; dgemm_("N","T",&hh,&wd,&b,&minus,s,&h,s,&h,&one,M.data()+of[i],&hh); } } }
    struct rusage ru; getrusage(RUSAGE_SELF,&ru); double mb=ru.ru_maxrss/
#ifdef __APPLE__
      1e6;
#else
      1e3;
#endif
    printf("RESULT cert patch %s l %d k %d closed %s flux %s p %d %s [%g/%g, %g/%g] size %zu shift %.2e smallest pivot %.3g time %.0f s memory %.0f MB %s\n",a[1],l,k,a[4],a[5],P,test?"lo":"hi",lo,den,hi,den,D,shift,pivot,seconds()-t0,mb,good?"OK":"FAIL"); fflush(stdout); all=all&&good; }
  return all?0:1;
}
