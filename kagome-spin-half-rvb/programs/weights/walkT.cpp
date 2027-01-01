// Third program walkT.cpp (30 Dec 2026): kill test of Lemma T (claims/20261230-planB.md). Own code after the text of versions 3, 4 and plan B; only the tables of dead nodes and shields (zones5.h, third program of version 5) are taken over.
// Coarse lattice, absolute coordinates. A chain C of cut rays with its front O, a plan F, one lost edge at O (step j). For EVERY legal start of a virtual plan on C separately: cheapest virtual plan (contacts with C ignored) against the
// cheapest LEGAL plan of all (no node and no tip of C). Lemma 3b with Lemma T says legal <= virtual, without allowance, for known arrival. New plans are cheapest legal ones or (NOISE) cheapest for randomly distorted costs,
// so that chains occur which the cheapest rule would never build. All arrivals are known here, so the classes that the claim lets pay are listed apart:
//  c0 all other starts (Lemma T: 0), c1 120 degree start one edge behind a right corner (claim: pays), c2 120 degree start whose first node is the tip of a NEWER right corner Z' = P_0 + u_(c_0+1) (x = -1, j = 1: not mentioned in the claim), c3 straight on at a tip.
// usage: walkT WEIGHTS96 RATE EDGES SEED [NOISE] ; env G0 (final direction of the plans, default random)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <random>
#include <algorithm>
#include <string>
#include <set>
#include "zones5.h"
using namespace std; const int INF=1<<30,B=70,S=2*B+1,LM=60,DM=26; static const int X6[6]={1,0,-1,-1,0,1},Y6[6]={0,1,1,0,-1,-1}; static inline int m6(int d){d%=6;return d<0?d+6:d;}
struct P{int x,y;}; static inline P go(P p,int d,int n=1){d=m6(d);return{p.x+n*X6[d],p.y+n*Y6[d]};} static inline bool in(P p,int r=1){return abs(p.x)<=B-r&&abs(p.y)<=B-r;} static inline int id(P p){return(p.x+B)*S+p.y+B;} static inline bool eq(P a,P b){return a.x==b.x&&a.y==b.y;}
static inline int crs(int d,int x,int y){d=m6(d);return X6[d]*y-Y6[d]*x;} static P rot(P p,int d){d=m6(d);while(d--)p={-p.y,p.x+p.y};return p;}
int W[96]; int R[3][LM+30],J[3][LM+30]; // 0 left start, 1 right corner, 2 straight on at a tip; J last ray
int Hh(int K,int t,int n,int k){return W[24*K+12*t+3*min(n,3)+min(k/2,2)];}
int run(int t,int n,int L){int m=L+1,c=0,K=n==0?(m%2?0:1):(m%2?3:2);while(m>0){c+=Hh(K,t,n,m-2);int e=K==0||K==3?1:2;m-=e;n+=e;K=2;}return c;}
int lst(int t,int n,int L){int c=0;if(n==0){c=Hh(0,t,0,99);n=1;L--;}while(L>1){c+=Hh(2,t,n,99);n+=2;L-=2;}return c+(L?Hh(2,t,n,99)/2:0);}
void tab(){for(int L=1;L<LM+30;L++){R[0][L]=run(0,0,L);R[1][L]=run(1,0,L);J[0][L]=lst(0,0,L);J[1][L]=lst(1,0,L);R[2][L]=J[2][L]=0;for(int t=0;t<2;t++)for(int n=2;n<4;n++){R[2][L]=max(R[2][L],run(t,n,L));J[2][L]=max(J[2][L],lst(t,n,L));}}}
// ---- state
vector<P> N; vector<int> D; // D[i]: counted direction N[i] -> N[i+1]
vector<pair<int,int>> F;    // rest of the plan: (direction, edges); the first ray may have 0 edges left (overshoot next)
P E; int g; mt19937_64 rng; double U01(){return uniform_real_distribution<double>(0,1)(rng);}
bool deadn[S*S],occ[S*S],onF[S*S]; bool line[DM]; P lp[DM]; int d0; bool isC[S*S];
bool LEGAL=false; int NOISE=0; unsigned nseed=0; vector<int> mv,mc,ms; int cur=0; bool boxhit=false;
int nz(int c,P p,int d,int L){ if(!NOISE)return c; unsigned h=nseed^(unsigned)(id(p)*2654435761u)^(unsigned)((d+50)*40503u*65537u)^(unsigned)(L*2246822519u);h^=h>>15;h*=2246822519u;h^=h>>13; double f=1+NOISE*.01*((h%1000)/500.-1); return (int)(c*max(.02,f)); }
bool nzon=false;
int plan(P p,int d,int T){ // cheapest cost from the node p with a first ray of direction d (T: type of its beginning)
 if(d<g||d-g>=DM)return INF; if(!in(p,6)){boxhit=true;return INF;} int k=(id(p)*DM+d-g)*3+T; if(ms[k]==cur)return mv[k]; int best=INF,ch=0; int q0=d0-d; bool ok=!(q0>=0&&q0<DM&&line[q0]&&crs(d,p.x-lp[q0].x,p.y-lp[q0].y)<0);
 if(ok){P q=p;for(int L=1;L<=LM;L++){q=go(q,d);if(!in(q,5)){boxhit=true;break;} if(deadn[id(q)]||(d>d0&&onF[id(q)])||(LEGAL&&occ[id(q)]))break;
  if(d==g){int s=crs(g+1,q.x-E.x,q.y-E.y);if(s==0){if(L>=3){best=nzon?nz(J[T][L],p,d,L):J[T][L];ch=L;}break;}if(s<0)break;continue;}
  if(T==1&&L<2)continue; P t=go(q,d);if(deadn[id(t)]||(LEGAL&&occ[id(t)]))continue; int c=nzon?nz(R[T][L],p,d,L):R[T][L]; if(c>=best)continue; int r=plan(q,d-1,1); if(r<INF&&c+r<best){best=c+r;ch=L;}}}
 ms[k]=cur;mv[k]=best;mc[k]=ch;return best;}
vector<int> lens(P p,int d,int T){vector<int> v;while(true){int L=mc[(id(p)*DM+d-g)*3+T];v.push_back(L);p=go(p,d,L);if(d==g)return v;d--;T=1;}}
bool simple(P p,int d,const vector<int>&l){set<pair<int,int>> s;s.insert({p.x,p.y});vector<P> tp;for(size_t a=0;a<l.size();a++){for(int i=0;i<l[a];i++){p=go(p,d);if(!s.insert({p.x,p.y}).second)return false;}if(a+1<l.size()){tp.push_back(go(p,d));d--;}else for(int i=1;i<25;i++){P q=go(p,d,i);if(s.count({q.x,q.y}))return false;}}for(P t:tp)if(s.count({t.x,t.y}))return false;return true;}
struct Start{P p;int d,T,at,cls;bool deadok;};
struct Tip{P t;int at;}; vector<Tip> tips; // right corners
void geometry(int j,int cls,P O){ // zone of step j of the lost edge at O (direction d0), class of the corner behind; F for (beta), (gamma)
 memset(deadn,0,sizeof deadn);for(auto q:DEAD[cls][j]){P r=rot({q.x,q.y},d0);r={r.x+O.x,r.y+O.y};if(in(r))deadn[id(r)]=true;}
 memset(onF,0,sizeof onF);memset(line,0,sizeof line);P p=O;int d=d0;for(auto&f:F){line[d0-d]=true;lp[d0-d]=p;for(int i=0;i<f.second;i++){p=go(p,d);if(in(p))onF[id(p)]=true;}d--;} E=p;
 memset(occ,0,sizeof occ);memset(isC,0,sizeof isC);tips.clear();for(auto q:N)if(in(q)){occ[id(q)]=true;isC[id(q)]=true;}
 for(size_t i=1;i<D.size();i++)if(D[i]!=D[i-1]){P t=go(N[i],D[i-1]);if(in(t))occ[id(t)]=true;if(D[i]==D[i-1]-1)tips.push_back({t,(int)i});}
 if(D.back()==d0+1){P t=go(O,D.back());occ[id(t)]=true;tips.push_back({t,(int)N.size()-1});} else if(D.back()!=d0){P t=go(O,D.back());occ[id(t)]=true;} }
void starts(vector<Start>&v,int cls,int j,bool legal){v.clear();int m=N.size()-1;P O=N[m];set<vector<int>> sh;for(auto q:SHST[cls][j]){P r=rot({q.x,q.y},d0);sh.insert({r.x+O.x,r.y+O.y,q.d+d0});}
 for(int i=1;i<=m;i++){P p=N[i];if(!in(p,8))continue;int c=D[i-1],nx=i<m?D[i]:d0; for(int w=1;w<=2;w++){int d=c+w;if(nx>c&&d<=nx)continue; bool s=sh.count({p.x,p.y,d});bool dead=deadn[id(p)]&&!s;
   if(dead){ // V1: start at the first node behind a right corner Z' on a ray that is finished (it ended with a right corner, so its line is cut on both sides), 60 degrees
     bool y1=legal&&w==1&&i>=2&&i<m&&D[i-2]==c+1; if(y1){int e=i;while(e<m&&D[e]==c)e++;y1=(e<m?D[e]:d0)==c-1&&(e<m||true)&&e>i-0;} if(!y1)continue; v.push_back({p,d,0,i,0,true});continue;}
   int cl=0;P f=go(p,d);if(w==2){if(i>=2&&D[i-2]==c+1)cl=1;for(auto&t:tips)if(t.at>i&&eq(t.t,f))cl=2;}v.push_back({p,d,0,i,cl,false});}
  if(nx==c-1){P t=go(p,c),t1=go(t,c);if(in(t1)&&!deadn[id(t)]&&!occ[id(t1)])v.push_back({t,c,2,i,3,false});}}}
long long cmp[4],touch[4],ex[4],nons=0,states=0,losses=0,nolegal=0,nl2=0,typed[8];int mx[4],minmx[4];int far1; string shown[4];int nshown[4];
int main(int c,char**v){FILE*f=fopen(v[1],"r");vector<int> w;static char ln[65536];while(fgets(ln,65536,f))if(ln[0]=='W'){w.clear();for(char*s=strtok(ln+1," |\n");s;s=strtok(0," |\n"))w.push_back(atoi(s));}fclose(f);if(w.size()!=96)return 2;for(int i=0;i<96;i++)W[i]=w[i];tab();far1=Hh(2,0,3,99)/2;
 double RATE=atof(v[2]);long long EDG=atoll(v[3]);rng.seed(atoi(v[4]));NOISE=c>5?atoi(v[5]):0;int NZ=NOISE;bool CRAFT=getenv("CRAFT");double PN=c>6?atof(v[6]):.5;mv.assign(S*S*DM*3,0);mc=mv;ms=mv;for(int&x:mx)x=-INF;long long edges=0,walks=0,meets=0;int maxdir=-99;
 while(edges<EDG){walks++;N.clear();D.clear();for(int i=0;i<=62;i++)N.push_back({-62+i,0});D.assign(62,0);g=getenv("G0")?atoi(getenv("G0")):-(int)(rng()%4);F.clear();if(g==0)F={{0,34}};else{F.push_back({0,1+(int)(rng()%6)});for(int a=1;a<-g;a++)F.push_back({-a,2+(int)(rng()%7)});F.push_back({g,34});}
  if(CRAFT){ // chains that contain the case c2: P_0 on the base ray, C comes back at distance one on the left (direction 3), right corner at Z' = P_0 + u_1, ray of q edges in direction 2, right corner, front on the ray of direction 1
   auto add=[&](int d,int n){while(n--){N.push_back(go(N.back(),d));D.push_back(d);}};N.resize(45);D.resize(44);add(2,1);add(3,1+rng()%4);add(2,2+rng()%5);g=1-(int)(rng()%3);F.clear();for(int d=1;d>g;d--)F.push_back({d,(d==1?1:2)+(int)(rng()%6)});F.push_back({g,34});}
   for(int it=0;it<(CRAFT?4:3000)&&edges<EDG;it++){ edges++; d0=F[0].first; P O=N.back(); if(!in(O,24))break; if(F.size()==1&&F[0].second<9)break; if(F.back().second<9)break;
   int m=N.size()-1,n=0;while(n<m&&D[m-1-n]==d0)n++;int cls=(n<m&&D[m-1-n]==d0+1&&n<=2)?n:3; {P p=O;int d=d0;for(auto&x:F){p=go(p,d,x.second);d--;}if(!in(p,7))break;}
   int lossj=-1;for(int j=0;j<3;j++)if(U01()<RATE){lossj=j;break;} vector<Start> vs,ls;
   for(int j=0;j<3;j++){if(lossj>=0&&j!=lossj)continue; if(lossj<0&&U01()>(CRAFT?1.:.2))continue; geometry(j,cls,O);{bool bad=false;P p=O;int d=d0;for(size_t a=0;a<F.size();a++){for(int i=1;i<=F[a].second;i++)if(in(go(p,d,i))&&occ[id(go(p,d,i))])bad=true;p=go(p,d,F[a].second);if(a+1<F.size()&&in(go(p,d))&&occ[id(go(p,d))])bad=true;d--;}for(auto q:N)if(crs(g+1,q.x-E.x,q.y-E.y)<=0)bad=true;if(bad){meets++;if(D.size()==62||it==0){it=1<<20;}lossj=-2;break;}}states++;
     // cheapest legal plan
     cur++;LEGAL=true;nzon=false;boxhit=false;starts(ls,cls,j,true);int Lb=INF;Start ba{};for(auto&s:ls){int c_=plan(s.p,s.d,s.T);if(c_<Lb){if(!simple(s.p,s.d,lens(s.p,s.d,s.T))){nl2++;continue;}Lb=c_;ba=s;}}
     bool lb=boxhit; cur++;LEGAL=false;starts(vs,cls,j,false);for(auto&s:vs){boxhit=false;int c_=plan(s.p,s.d,s.T);if(c_>=INF)continue;auto l=lens(s.p,s.d,s.T);if(!simple(s.p,s.d,l)){nons++;continue;}
       bool to=false;{P p=s.p;int d=s.d;for(size_t a=0;a<l.size();a++){for(int i=1;i<=l[a];i++)if(occ[id(go(p,d,i))])to=true;p=go(p,d,l[a]);if(a+1<l.size()&&occ[id(go(p,d))])to=true;d--;}}
       cmp[s.cls]++;touch[s.cls]+=to;int df=Lb>=INF?INF:Lb-c_; if(Lb>=INF){nolegal++;continue;} mx[s.cls]=max(mx[s.cls],df);if(df>0){ex[s.cls]++;if(nshown[s.cls]++<3){printf("  legal - virtual = %.3f far edges, class c%d, start (%d,%d) d%d T%d at %d of %d, lengths",(double)df/far1,s.cls,s.p.x-O.x,s.p.y-O.y,s.d-d0,s.T,s.at,m);for(int x:l)printf(" %d",x);printf(" | best legal: (%d,%d) d%d T%d | step %d class %d g %d | chain back:",ba.p.x-O.x,ba.p.y-O.y,ba.d-d0,ba.T,j,cls,g-d0);for(int i=m-1;i>=max(0,m-22);i--)printf(" %d",D[i]-d0);printf("%s\n",lb?" (box)":"");}}}
     if(lossj==j){losses++;Start st=ba;vector<int> l;if(NZ&&U01()<PN){nzon=true;nseed=(unsigned)rng();int bb=INF;cur++;LEGAL=true;for(auto&s:ls){int c_=plan(s.p,s.d,s.T);c_=c_<INF?(int)(c_*(1+.3*U01())):INF;if(c_<bb&&simple(s.p,s.d,lens(s.p,s.d,s.T))){bb=c_;st=s;}}if(bb>=INF)Lb=INF;else l=lens(st.p,st.d,st.T);nzon=false;}
       else if(Lb<INF){cur++;LEGAL=true;plan(st.p,st.d,st.T);l=lens(st.p,st.d,st.T);} if(Lb>=INF||st.at<6){it=1<<20;break;}
       N.resize(st.at+1);D.resize(st.at);if(st.T==2){int e=D[st.at-1];N.push_back(go(N.back(),e));D.push_back(e);}F.clear();int d=st.d;for(int x:l){F.push_back({d,x});d--;}maxdir=max(maxdir,st.d);} }
   if(lossj==-2)break; if(lossj>=0)continue; // success of the three steps
   if(F[0].second==0){F.erase(F.begin());continue;} // overshoot cut: turn right
   N.push_back(go(O,d0));D.push_back(d0);F[0].second--; }}
 printf("RESULT walkT %s rate %.2f seed %s noise %d: walks %lld edges %lld losses %lld states %lld | ",v[1]+max(0,(int)strlen(v[1])-16),RATE,v[4],NZ,walks,edges,losses,states);const char*nm[4]={"c0 no allowance","c1 120 behind right corner","c2 first node = newer tip","c3 at a tip"};for(int i=0;i<4;i++)printf("%s: plans %lld, touching C %lld, legal > virtual %lld, largest %.3f far edges | ",nm[i],cmp[i],touch[i],ex[i],cmp[i]?(double)mx[i]/far1:0.);printf("walks ended because plan or target line meets C %lld, not simple %lld, no legal plan %lld, largest direction of a new ray %d\n",meets,nons,nolegal,maxdir);}
