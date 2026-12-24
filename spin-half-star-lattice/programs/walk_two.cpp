// walk_two.cpp - program two. Overlaps of coverings by walking along the singlets of both coverings; all labels with S_z = 0 at once.
//
// Lattice L(l,k): every edge of the honeycomb lattice carries a chain of l spins 1/2, every side of a triangle 2k additional spins.
// L(2,0) is the star lattice, L(1,0) the kagome lattice. Patches: tri, hex (one hexagon), 13 (three hexagons at w), 19 (five hexagons at w and the
// two neighbours of w other than n). The vertex w is the point (0,0), n the point (1,0) of the triangular lattice that contains vertices and centres.
//
//   walk_two PATCH l k CLOSED FLUX cert HI LO DEN     LO rho <= rho^{w closed} <= HI rho (divided by DEN); four Cholesky factorisations
//   walk_two PATCH l k CLOSED FLUX ratio STEPS        smallest and largest closing ratio, floating point, not rigorous
//   walk_two PATCH l k CLOSED FLUX spectrum           smallest and largest eigenvalue of rho (small patches, floating point)
//   walk_two PATCH l k CLOSED FLUX matrix FILE        writes labels and matrix (small patches)
// CLOSED = n: the neighbour n of w is closed; CLOSED = -: nothing is closed. FLUX = -, or a list of faces such as 3,4 that carry a sign -1.
// Faces: 0 = the face at w that does not contain n, 1 and 2 = the faces at w and n, 3 and 4 = the two outer faces of the patch 19.
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <sstream>
#include <string>
#include <vector>
#include <sys/resource.h>
using std::vector; using std::array; typedef uint64_t U; typedef uint32_t u32; typedef array<int,2> P;
extern "C" {
void dpotrf_(const char*,int*,double*,int*,int*);
void dtrsm_(const char*,const char*,const char*,const char*,int*,int*,double*,double*,int*,double*,int*);
void dgemm_(const char*,const char*,int*,int*,int*,double*,double*,int*,double*,int*,double*,double*,int*);
void dsyev_(const char*,const char*,int*,double*,int*,double*,double*,int*,int*);
}
static double seconds(){ static auto t0=std::chrono::steady_clock::now(); return std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count(); }
static double megabytes(){ struct rusage r; getrusage(RUSAGE_SELF,&r);
#ifdef __APPLE__
  return r.ru_maxrss/1e6;
#else
  return r.ru_maxrss/1e3;
#endif
}

// ---------------------------------------------------------------- the patch
static const P STEP[6]={{1,0},{0,1},{-1,1},{-1,0},{0,-1},{1,-1}};             // directions 0, 60, ..., 300 degrees
static P plus(P a,P b){ return {a[0]+b[0],a[1]+b[1]}; }
static int kind(P p){ return (((p[0]-p[1])%3)+3)%3; }                          // 0: vertex of type A, 1: vertex of type B, 2: centre of a hexagon
struct Edge{ int end[2]; };                                                    // index of the end of type A and of type B, -1 if outside of the patch
int nv,ne,L,l,k,W=-1,N=-1;
vector<int> isA; vector<array<int,3>> at; vector<Edge> edge; vector<int> leg,legindex,faceedge;   // at[v]: the three edges at v, anticlockwise

static void build(const std::string&name){
  vector<P> faces,v; P w={0,0},n={1,0};
  if(name=="hex")faces={{-1,0}};
  if(name=="13"||name=="19")faces={{-1,0},{0,1},{1,-1}};
  if(name=="19"){ faces.push_back({-2,2}); faces.push_back({0,-2}); }
  if(name=="tri")v={w};
  for(P c:faces)for(P s:STEP){ P p=plus(c,s); if(kind(c)!=2||kind(p)==2)exit(3); if(std::find(v.begin(),v.end(),p)==v.end())v.push_back(p); }
  if(v.empty()){ puts("unknown patch"); exit(3); }
  std::sort(v.begin(),v.end()); nv=v.size(); auto id=[&](P p){ auto i=std::find(v.begin(),v.end(),p); return i==v.end()?-1:int(i-v.begin()); };
  std::map<std::pair<P,P>,int> num; at.resize(nv); isA.resize(nv);
  for(int i=0;i<nv;i++){ isA[i]=kind(v[i])==0;
    for(int s=0;s<3;s++){ P u=plus(v[i],STEP[2*s+(isA[i]?0:1)]); P a=isA[i]?v[i]:u,b=isA[i]?u:v[i]; if(kind(a)!=0||kind(b)!=1)exit(3);
      auto r=num.insert({{a,b},(int)edge.size()}); if(r.second)edge.push_back({{id(a),id(b)}}); at[i][s]=r.first->second; } }
  ne=edge.size(); legindex.assign(ne,-1); for(int e=0;e<ne;e++)if(edge[e].end[0]<0||edge[e].end[1]<0){ legindex[e]=leg.size(); leg.push_back(e); } L=leg.size();
  if(name!="tri"){ W=id(w); N=id(n); }
  for(size_t f=0;f<faces.size();f++){ int found=-1;                            // an edge of this face that belongs to no other face of the patch
    for(int e=0;e<ne;e++)if(edge[e].end[0]>=0&&edge[e].end[1]>=0){ P a=v[edge[e].end[0]],b=v[edge[e].end[1]]; int m=0; bool in=false;
      for(size_t g=0;g<faces.size();g++){ auto on=[&](P p){ for(P s:STEP)if(plus(faces[g],s)==p)return true; return false; }; if(on(a)&&on(b)){ m++; in|=g==f; } }
      if(in&&m==1){ found=e; break; } }
    faceedge.push_back(found); }
}

// ---------------------------------------------------------------- coverings. Bit e of D is 1 if the end spin of edge e at its vertex of type A is paired inside this triangle.
static inline int used(U D,int e,int q){ int u=D>>e&1; return q==0?u:((l&1)?!u:u); }    // is the end spin at the end q paired inside its triangle?
static vector<U> solutions(bool coverings){                                              // all D with an even number of used ends at every vertex, or their differences
  vector<vector<int>> done(ne); for(int v=0;v<nv;v++)done[std::max(at[v][0],std::max(at[v][1],at[v][2]))].push_back(v); vector<U> cur{0};
  for(int e=0;e<ne;e++){ vector<U> next; for(U p:cur)for(U b=0;b<2;b++){ U q=p|(b<<e); bool ok=true;
      for(int v:done[e]){ int s=0; for(int g:at[v])s+=coverings?used(q,g,isA[v]?0:1):int(q>>g&1); if(s&1)ok=false; }
      if(ok)next.push_back(q); }
    cur.swap(next); }
  std::sort(cur.begin(),cur.end()); return cur; }
static u32 freelegs(U D){ u32 r=0; for(int i=0;i<L;i++)if(used(D,leg[i],edge[leg[i]].end[0]<0?0:1))r|=1u<<i; return r; }   // legs whose outer end spin is free
static u32 legbits(U X){ u32 r=0; for(int i=0;i<L;i++)if(X>>leg[i]&1)r|=1u<<i; return r; }
static int slot(int v,int e){ return at[v][0]==e?0:at[v][1]==e?1:2; }

// spins: chain spins e*l+p (p counted from the end A), then the 2k spins on the side from slot sd to slot sd+1 of the triangle v
static int endspin(int e,int q){ return e*l+(q?l-1:0); }
static int sidespin(int v,int sd,int p){ return ne*l+(v*3+sd)*2*k+p; }
// The partner of the spin s in the covering D, or -1 if s is free. sg changes its sign if the singlet is oriented towards s.
// Orientation: anticlockwise on the sides of the triangles, from the end A to the end B on the chains.
static int partner(U D,int s,int&sg){
  if(s<ne*l){ int e=s/l,p=s%l; bool a=used(D,e,0),b=used(D,e,1); int q=(p==0&&a)?0:(p==l-1&&b)?1:-1;
    if(q<0){ int first=a?1:0,t=first+((p-first)^1); if(t<p)sg=-sg; return e*l+t; }
    int v=edge[e].end[q]; if(v<0)return -1;
    int i=slot(v,e),j=(i+1)%3,h=(i+2)%3; bool uj=used(D,at[v][j],q),uh=used(D,at[v][h],q); if(uj==uh){ puts("RESULT not a covering FAIL"); exit(4); }
    if(uj)return k?sidespin(v,i,0):endspin(at[v][j],q);
    sg=-sg; return k?sidespin(v,h,2*k-1):endspin(at[v][h],q); }
  int t=s-ne*l,p=t%(2*k),sd=(t/(2*k))%3,v=t/(2*k)/3,q=isA[v]?0:1,ei=at[v][sd],ej=at[v][(sd+1)%3];
  if(!(used(D,ei,q)&&used(D,ej,q))){ int r=p^1; if(r<p)sg=-sg; return s-p+r; }
  if(p==0){ sg=-sg; return endspin(ei,q); } if(p==2*k-1)return endspin(ej,q);
  int r=1+((p-1)^1); if(r<p)sg=-sg; return s-p+r; }

// ---------------------------------------------------------------- strands
struct Strands{ int n; array<signed char,8> p,q; };                             // the open strands of a difference X, as pairs of legs
int main(int c,char**a){
  if(c<7){ puts("walk_two PATCH l k CLOSED FLUX MODE ..."); return 2; }
  seconds(); l=atoi(a[2]); k=atoi(a[3]); build(a[1]); bool closed=std::string(a[4])=="n"; std::string mode=a[6]; U eN=0,eW=0; if(W>=0)for(int s=0;s<3;s++){ eW|=U(1)<<at[W][s]; if(closed)eN|=U(1)<<at[N][s]; }
  U sign=0; if(std::string(a[5])!="-"){ std::stringstream s(a[5]); std::string t; while(getline(s,t,',')){ int e=faceedge.at(atoi(t.c_str())); if(e<0)return 3; sign^=U(1)<<e; } }
  vector<vector<U>> cov(1u<<L); for(U D:solutions(true))cov[freelegs(D)].push_back(D);
  vector<u32> pat; vector<int> index(1u<<L,-1); for(u32 m=0;m<(1u<<L);m++)if(cov[m].size()){ index[m]=pat.size(); pat.push_back(m); } int np=pat.size(),nc=cov[pat[0]].size(); for(u32 m:pat)if((int)cov[m].size()!=nc||__builtin_popcount(m)&1)return 3;
  vector<U> X; for(U x:solutions(false))if(!(x&eN))X.push_back(x); size_t nx=X.size();
  // coefficient of the difference X on the pattern pat[ia]: mean over the coverings D with this pattern of sign * 2^(closed strands - bonds/2). The labels with 2 modulo 4 free spins are scaled by sqrt 2, then all numbers are dyadic.
  auto half=[](u32 m){ return (__builtin_popcount(m)/2)&1; };
  vector<double> C(nx*np); vector<Strands> st(nx); int maxe=0; long bad=0; double bound=0;
  for(size_t x=0;x<nx;x++){ U d=X[x]; u32 lx=legbits(d); Strands o; o.n=0; double big=0; double fs=__builtin_popcountll(d&sign)&1?-1:1;
    for(int ia=0;ia<np;ia++){ u32 A=pat[ia],B=A^lx; double sum=0,mag=0;
      for(U D:cov[A]){ U E=D^d,rest=d; int bonds=0,loops=0,sg=1;
        for(int i=0;i<L;i++)if(rest>>leg[i]&1){ int e=leg[i],s=endspin(e,edge[e].end[0]<0?0:1),len=0; bool inE=A>>i&1;   // the outer end spin is free in D if A has bit i; then the walk begins with a singlet of E
            while(true){ if(s<ne*l)rest&=~(U(1)<<(s/l)); int t=partner(inE?E:D,s,sg); if(t<0)break; s=t; len++; inE=!inE; }
            int j=s<ne*l?legindex[s/l]:-1; if(j<0||j==i)bad++; if(ia==0&&D==cov[A][0]){ o.p[o.n]=i; o.q[o.n]=j; o.n++; }
            if((((A>>i)&1)==((A>>j)&1))!=(len&1))bad++; if((len/2)&1)sg=-sg; bonds+=len; }                                // product of len matrices eps: (-1)^(len/2) times 1 or eps
        while(rest){ int e=__builtin_ctzll(rest),s0=endspin(e,0),s=s0,len=0; bool inE=false; if(l==1&&!used(D,e,0)&&!used(D,e,1))bad++;
            do{ if(s<ne*l)rest&=~(U(1)<<(s/l)); int t=partner(inE?E:D,s,sg); if(t<0){ bad++; break; } s=t; len++; inE=!inE; }while(s!=s0||inE);
            if(len&1)bad++; if((len/2)&1)sg=-sg; loops++; bonds+=len; }
        int ex=bonds-half(A)-half(B); if(ex&1)bad++; ex=ex/2-loops; maxe=std::max(maxe,ex); sum+=sg*ldexp(1.,-ex); mag+=ldexp(1.,-ex); }
      C[x*np+ia]=fs*sum/nc; big=std::max(big,mag/nc); }
    st[x]=o; bound+=big; }
  if(bad){ printf("RESULT inconsistencies %ld FAIL\n",bad); return 1; }
  // labels with S_z = 0: a pattern and the set of its free legs with spin up
  vector<vector<u32>> up(np); vector<int> off(np+1,0); vector<vector<short>> pos(np);
  for(int i=0;i<np;i++){ u32 A=pat[i]; int f=__builtin_popcount(A); for(u32 m=A;;m=(m-1)&A){ if(2*__builtin_popcount(m)==f)up[i].push_back(m); if(!m)break; } off[i+1]=off[i]+up[i].size(); pos[i].assign(1u<<L,-1); for(size_t j=0;j<up[i].size();j++)pos[i][up[i][j]]=j; }
  int D=off[np]; int unit=maxe; for(int z=nc;z>1;z/=2)unit++;
  printf("patch %s l %d k %d: vertices %d edges %d legs %d patterns %d coverings per pattern %d differences %zu labels %d time %.0f s\n",a[1],l,k,nv,ne,L,np,nc,nx,D,seconds()); fflush(stdout);
  // calls fn(row, pattern of layer two, its up set, value) for all entries of the difference X[x], if layer one has the pattern pat[ia]
  auto each=[&](size_t x,int ia,auto fn){ double co=C[x*np+ia]; if(co==0)return; const Strands&o=st[x]; u32 A=pat[ia],lx=legbits(X[x]),common=A&~lx; int ib=index[A^lx],nk=0; u32 kp[8],kq[8];
    for(int i=0;i<o.n;i++)if(!(A>>o.p[i]&1)&&!(A>>o.q[i]&1)){ kp[nk]=1u<<o.p[i]; kq[nk++]=1u<<o.q[i]; }
    for(size_t r=0;r<up[ia].size();r++){ u32 m=up[ia][r],b=m&common; double v=co; bool ok=true;
      for(int i=0;i<o.n&&ok;i++){ int p=o.p[i],q=o.q[i]; bool ap=A>>p&1,aq=A>>q&1; u32 mp=m>>p&1,mq=m>>q&1; if(ap&&aq){ if(mp==mq)ok=false; else if(!mp)v=-v; } else if(ap)b|=mp<<q; else if(aq)b|=mq<<p; }
      if(!ok)continue;
      for(int z=0;z<(1<<nk);z++){ u32 bb=b; double vv=v; for(int i=0;i<nk;i++){ if(z>>i&1){ bb|=kq[i]; vv=-vv; } else bb|=kp[i]; } fn(r,ib,bb,vv); } } };
  if(mode=="matrix"||mode=="spectrum"){ if(D>2000)return 3; vector<double> G((size_t)D*D,0.);
    for(size_t x=0;x<nx;x++)for(int ia=0;ia<np;ia++)each(x,ia,[&](size_t r,int ib,u32 b,double v){ G[(size_t)(off[ia]+r)*D+off[ib]+pos[ib][b]]+=v*pow(2.,-.5*(half(pat[ia])+half(pat[ib]))); });   // the scaling is undone
    if(mode=="matrix"){ FILE*f=fopen(a[7],"wb"); if(!f)return 3; fwrite(&D,4,1,f); fwrite(&L,4,1,f); for(int i=0;i<np;i++)for(u32 m:up[i]){ fwrite(&pat[i],4,1,f); fwrite(&m,4,1,f); } fwrite(G.data(),8,G.size(),f); fclose(f); printf("RESULT matrix %d labels OK\n",D); return 0; }
    int lw=70*D,info; vector<double> ev(D),wk(lw); dsyev_("N","U",&D,G.data(),&D,ev.data(),wk.data(),&lw,&info); printf("RESULT spectrum patch %s l %d k %d flux %s: %.6f .. %.6f quotient %.5f OK\n",a[1],l,k,a[5],ev[0],ev[D-1],ev[D-1]/ev[0]); return info?1:0; }
  auto apply=[&](const vector<double>&x,vector<double>&y,vector<double>&z){ std::fill(y.begin(),y.end(),0.); std::fill(z.begin(),z.end(),0.);   // y = rho x, z = rho^w x
    for(size_t s=0;s<nx;s++){ bool w=!(X[s]&eW); for(int ia=0;ia<np;ia++)each(s,ia,[&](size_t r,int ib,u32 b,double v){ double t=v*x[off[ib]+pos[ib][b]]; y[off[ia]+r]+=t; if(w)z[off[ia]+r]+=t; }); } };
  if(mode=="ratio"){ double out[2]; int steps=atoi(a[7]);                       // locally optimal gradient method for rho^w x = r rho x, both ends
    for(int en=0;en<2;en++){ double s0=en?-1:1; std::mt19937_64 g(5+en); std::normal_distribution<double> nd; vector<double> v[3],Rv[3],Wv[3]; for(int i=0;i<3;i++){ v[i].assign(D,0.); Rv[i]=v[i]; Wv[i]=v[i]; } for(double&t:v[0])t=nd(g); apply(v[0],Rv[0],Wv[0]); double r=0; bool have=false;
      auto dot=[&](const vector<double>&x,const vector<double>&y){ double s=0; for(int i=0;i<D;i++)s+=x[i]*y[i]; return s; };
      for(int it=0;it<steps;it++){ double nn=dot(v[0],Rv[0]); r=dot(v[0],Wv[0])/nn; double q=1/sqrt(nn),res=0; for(int i=0;i<D;i++){ v[0][i]*=q; Rv[0][i]*=q; Wv[0][i]*=q; v[1][i]=Wv[0][i]-r*Rv[0][i]; res+=v[1][i]*v[1][i]; }
        res=sqrt(res); if(res<1e-7)break; for(double&t:v[1])t/=res; apply(v[1],Rv[1],Wv[1]); int m=have?3:2; if(have){ double pn=1/sqrt(dot(v[2],v[2])); for(int i=0;i<D;i++){ v[2][i]*=pn; Rv[2][i]*=pn; Wv[2][i]*=pn; } }
        // best combination: smallest y with (s0 W) y = t R y in the space of the m vectors
        double A[3][3],B[3][3],Q[3][3]={{0}}; for(int i=0;i<m;i++)for(int j=0;j<m;j++){ A[i][j]=dot(v[i],Rv[j]); B[i][j]=s0*dot(v[i],Wv[j]); }
        double K[3][3]={{0}}; for(int i=0;i<m;i++)for(int j=0;j<=i;j++){ double s=A[i][j]; for(int t=0;t<j;t++)s-=K[i][t]*K[j][t]; if(i==j)K[i][i]=sqrt(std::max(s,1e-30)); else K[i][j]=s/K[j][j]; }
        double T[3][3],H[3][3]; for(int j=0;j<m;j++)for(int i=0;i<m;i++){ double s=B[i][j]; for(int t=0;t<i;t++)s-=K[i][t]*T[t][j]; T[i][j]=s/K[i][i]; } for(int i=0;i<m;i++)for(int j=0;j<m;j++){ double s=T[i][j]; for(int t=0;t<j;t++)s-=K[j][t]*H[i][t]; H[i][j]=s/K[j][j]; }
        for(int i=0;i<3;i++)Q[i][i]=1; for(int sw=0;sw<60;sw++)for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)if(fabs(H[i][j])>1e-300){ double th=.5*atan2(2*H[i][j],H[j][j]-H[i][i]),cc=cos(th),ss=sin(th);
          for(int t=0;t<m;t++){ double y=H[t][i],z=H[t][j]; H[t][i]=cc*y-ss*z; H[t][j]=ss*y+cc*z; } for(int t=0;t<m;t++){ double y=H[i][t],z=H[j][t]; H[i][t]=cc*y-ss*z; H[j][t]=ss*y+cc*z; } for(int t=0;t<m;t++){ double y=Q[t][i],z=Q[t][j]; Q[t][i]=cc*y-ss*z; Q[t][j]=ss*y+cc*z; } }
        int b=0; for(int i=1;i<m;i++)if(H[i][i]<H[b][b])b=i; double y[3]={0,0,0}; for(int i=m-1;i>=0;i--){ double s=Q[i][b]; for(int t=i+1;t<m;t++)s-=K[t][i]*y[t]; y[i]=s/K[i][i]; }
        for(auto*f:{v,Rv,Wv})for(int i=0;i<D;i++){ double p=y[1]*f[1][i]+(m==3?y[2]*f[2][i]:0); f[2][i]=p; f[0][i]=y[0]*f[0][i]+p; } have=true; }
      out[en]=r; }
    printf("RESULT ratio patch %s l %d k %d closed %s flux %s: %.6f .. %.6f time %.0f s\n",a[1],l,k,a[4],a[5],out[0],out[1],seconds()); return 0; }
  if(mode!="cert"||c<10)return 2;
  double hi=atof(a[7]),lo=atof(a[8]),den=atof(a[9]); if(hi!=floor(hi)||lo!=floor(lo)||den!=floor(den)||hi>16384||lo>16384||den>16384)return 2; bool all=true;
  double big=bound*4*(hi+den); bool exact=ldexp(big,unit)<ldexp(1.,53);           // every partial sum of an entry is a multiple of 2^-unit and at most big: then there is no rounding in the entries.
  double wrong=exact?0:ldexp(big,-53)*(2.*nx+nc+8);                              // otherwise: a bound for the rounding error of one entry (at most 2 nx terms, each with a coefficient that is a sum of nc terms)
  // The rotation of all spins by 180 degrees maps the up set m to its complement, with the sign (-1)^(half the number of free spins). It commutes with the forms: two halves of the space.
  for(int half2=1;half2>=-1;half2-=2)for(int test=0;test<2;test++){ double cR=test?-lo:hi,cW=test?den:-den;       // test 0: HI rho - DEN rho^w > 0, test 1: DEN rho^w - LO rho > 0
    vector<int> rep(D,-1); vector<char> first(D,0); int n=0; for(int i=0;i<np;i++){ u32 A=pat[i]; for(size_t r=0;r<up[i].size();r++)if(A==0?half2>0:(up[i][r]&(A&-A))!=0){ rep[off[i]+r]=n++; first[off[i]+r]=1; } }
    for(int i=0;i<np;i++)if(pat[i])for(size_t r=0;r<up[i].size();r++)if(!first[off[i]+r])rep[off[i]+r]=rep[off[i]+pos[i][pat[i]^up[i][r]]];
    const int NB=256; int nb=(n+NB-1)/NB; vector<size_t> of(nb+1,0); for(int j=0;j<nb;j++)of[j+1]=of[j]+(size_t)std::min(NB,n-j*NB)*(n-j*NB);   // lower triangle in block columns
    if(of[nb]*8e-6>(getenv("MAXMB")?atof(getenv("MAXMB")):4000)){ puts("RESULT memory limit FAIL"); return 1; }
    vector<double> M(of[nb],0.); double t0=seconds(); auto entry=[&](size_t r,size_t q)->double&{ size_t j=q/NB; return M[of[j]+(q-j*NB)*(n-j*NB)+(r-j*NB)]; };
    for(size_t x=0;x<nx;x++){ double co=cR+((X[x]&eW)?0:cW); for(int ia=0;ia<np;ia++)each(x,ia,[&](size_t r,int ib,u32 b,double v){ if(!first[off[ia]+r])return; u32 B=pat[ib]; if(B==0&&half2<0)return; int cx=off[ib]+pos[ib][b],i=rep[off[ia]+r],j=rep[cx]; if(i<j)return; double f=B==0?2:(first[cx]?1:half2*(half(B)?-1:1)); entry(i,j)+=co*f*v; }); }
    double trace=0; for(int i=0;i<n;i++)trace+=fabs(entry(i,i)); double shift=std::ldexp(16.,-53)*1.05*(n+20.)*trace+2*n*wrong; for(int i=0;i<n;i++)entry(i,i)-=shift;   // more than 16 times the bound (n+1) 2^-53 trace for the rounding errors of the factorisation, and twice a bound for the norm of the errors of the entries
    bool good=true; double one=1,minus=-1,pivot=1e300;
    for(int j=0;j<nb&&good;j++){ int h=n-j*NB,b=std::min(NB,h),info; double*c0=&M[of[j]]; dpotrf_("L",&b,c0,&h,&info); if(info){ good=false; break; } for(int i=0;i<b;i++)pivot=std::min(pivot,c0[(size_t)i*h+i]*c0[(size_t)i*h+i]);
      int below=h-b; if(below>0){ dtrsm_("R","L","T","N",&below,&b,&one,c0,&h,c0+b,&h); for(int i=j+1;i<nb;i++){ int hh=n-i*NB,wd=std::min(NB,hh); double*s=c0+(size_t)(i-j)*NB; dgemm_("N","T",&hh,&wd,&b,&minus,s,&h,s,&h,&one,&M[of[i]],&hh); } } }
    printf("RESULT cert patch %s l %d k %d closed %s flux %s half %+d %s [%g/%g, %g/%g] size %d unit 2^-%d entries %s shift %.2e smallest pivot %.3g time %.0f s memory %.0f MB %s\n",a[1],l,k,a[4],a[5],half2,test?"lo":"hi",lo,den,hi,den,n,unit,exact?"exact":"rounded",shift,pivot,seconds()-t0,megabytes(),good?"OK":"FAIL"); fflush(stdout); all=all&&good; }
  return all?0:1;
}
