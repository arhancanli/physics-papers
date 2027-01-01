// Second mode (env LONGRAY=L0,L0LAST,X,Y): ONE LONG RAY of F, for the lemma on long rays. Written after the text of this lemma, separately from the long mode of s8.cpp (other tables, other recursion).
// The ray number LA of F has L0 or L0+1 edges (the last ray: L0LAST, L0LAST+1) and stands for all lengths of this parity. Coordinates along it: x = steps forward, y = height on its left side, s = x+y.
// Chains keep out of the strip X<=s<=L0, 1<=y<=Y; F counts for them only where x<L0 and s<L0; an undecided chain that comes to x>=L0 or s>=L0 is a failure. New plans have a ray parallel to the long ray; what comes before it stays at x<L0, s<L0;
// its cost is replaced by the largest value of cost(m+2i)-2i*far, i>=0. LONGRAY uses the refined beginnings of the tree up to KMAX, LMAX.
// The word COMPLETE is printed only if every length is in one of the two lists: first rays 1..KMAX+1 and next rays 2..LMAX in the tree, longer ones here; last rays from 7 edges, a first ray that is the last one from 8 (every node of C is at least 8 steps before the target line).
// A gap between the lists, a strip larger than that of the lemma on channels (s >= 7, heights 1..4) or a part of the tree is REFUSED before the run.
// w5T.cpp = w5.cpp  with the allowance only where Lemma T of plan B needs it . Allowance EL[L] by the length of the first ray, inside the search of the length.
// Pays: oldest known node (arrival unknown); 120 degree start with one known edge behind; starts in the shield. NOT ADMITTED: 120 degree start whose first node is a known tip of C (kind of the claim, and the kind x = -1 it forgot); env ALLOWTIP=1 admits them free of charge, TIPPAY=1 with allowance.
// Third program w5.cpp (30 Dec 2026), own code after the text of versions 3 to 5 (wB3s.py and shield.py had been read before). Exact check of
//   (I)  sum_i p_i (V_i + E - V) <= q (H - number of coarse edges)        (128-bit integers, weights in 1/1000, losses in 1/10000)
// for single steps, on ALL chains: the chain is searched backwards node by node (depth first) until (I) holds or it cannot go on. Dead nodes and shields: zones5.h (g5c.py).
// usage: w5 WEIGHTS fT0 fT1 fT2 fS [KMAX LMAX LASTMAX] ; env MULT (all weights times MULT), BUMP=i:delta (one weight changed), LOW=1 (forbid old rays of direction < g-1), PART=i/n, NOST2 (no start straight on at a tip)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <map>
#include <set>
#include <string>
#include <algorithm>
#include <functional>
#include "zones5.h"
using namespace std; typedef long long ll; typedef __int128 LL; const int INF=1000000000;
static const int DX[6]={1,0,-1,-1,0,1},DY[6]={0,1,1,0,-1,-1}; static inline int m6(int d){d%=6;return d<0?d+6:d;}
int W[96]; double MULT=1; int KMAX=9,LMAX=10,LASTMAX=8;
static inline int H(int K,int t,int n,int k){return W[24*K+12*t+3*min(n,3)+min(k/2,2)];}
const int NE[4]={1,2,2,1}; const int FAR=999;
// cost of a run with n edges behind, L coarse edges ahead and the overshoot
int run_(int t,int n,int L){int left=L+1,c=0,K; if(n==0)K=(left%2)?0:1; else K=(left%2)?3:2; if(K==3&&n<2)return INF; while(left>0){c+=H(K,t,n,left-2);left-=NE[K];n+=NE[K];K=2;} return c;}
int last_(int t,int n,int L){int c=0; if(n==0){c=H(0,t,0,FAR);n=1;L--;} while(L>=2){c+=H(2,t,n,FAR);n+=2;L-=2;} return c+(L?H(2,t,n,FAR)/2:0);}
int R[2][100],I_[2][100],C_[100],CI[100],E=0,EL[100],EI[100];
void tables(){for(int t=0;t<2;t++)for(int L=1;L<100;L++){R[t][L]=run_(t,0,L);I_[t][L]=last_(t,0,L);} for(int L=1;L<100;L++){C_[L]=CI[L]=0;for(int t=0;t<2;t++)for(int n=2;n<4;n++){C_[L]=max(C_[L],run_(t,n,L));CI[L]=max(CI[L],last_(t,n,L));}}
 E=0; for(int L=2;L<=24;L++)for(int i=1;i<L;i++)for(int M=2;M<=14;M++)E=max(E,R[0][L-i]+R[1][M+i]-R[0][L]-R[1][M]);
 for(int L=1;L<100;L++){int e=0;for(int i=1;i<L;i++)for(int M=2;M<=40&&M+i<100;M++){e=max(e,R[0][L-i]+R[1][M+i]-R[0][L]-R[1][M]);e=max(e,R[0][L-i]+I_[1][M+i]-R[0][L]-I_[1][M]);}for(int M=2;M+L<100&&M<=40;M++){e=max(e,R[0][M+L]-R[0][L]-R[1][M]);e=max(e,I_[0][M+L]-R[0][L]-I_[1][M]);}EL[L]=e;int f=0;for(int l=1;l<L;l++)f=max(f,I_[0][l]-I_[0][L]);EI[L]=f;}}
ll fT[3],fS; vector<ll> LS[4]; LL P[4][6],Q[4],QT[4];
void probs(){LS[0]={fT[0],fT[1],fT[2]};LS[1]={fT[0],fT[1],fT[2],fS,fS,fS};LS[2]={fS,fS,fS,fS,fS,fS};LS[3]={fS,fS,fS}; for(int K=0;K<4;K++){int s=LS[K].size();LL q=1;for(int i=0;i<s;i++){LL r=q*LS[K][i];for(int a=i+1;a<s;a++)r*=10000;P[K][i]=r;q*=10000-LS[K][i];}Q[K]=q;QT[K]=1;for(int i=0;i<s;i++)QT[K]*=10000;}}
#ifndef BOX
#define BOX 34
#endif
const int B=BOX,S=2*B+1; static inline int id(int x,int y){return (x+B)*S+y+B;}
bool dead[4][6][S*S];                        // class of the corner (0,1,2 = right corner n edges behind the unit; 3 = none), step of the unit
void zones(){memset(dead,0,sizeof dead);for(int c=0;c<4;c++)for(int e=0;e<2;e++)for(int j=0;j<3;j++){int cc=c+e;if(c==3||cc>2)cc=3;for(auto p:DEAD[cc][j])dead[c][3*e+j][id(p.x+e,p.y)]=true;}}
struct Pt{int x,y;}; bool LONG=false; int LA=0,LNG=0,LX=7,LY=4; bool nearA[S*S],stripA[S*S],FAR_=false; int SMAX=-99; int HT[4][64],HI[4][64]; static inline Pt go(Pt p,int d,int n=1){d=m6(d);return {p.x+n*DX[d],p.y+n*DY[d]};} static inline int cr(int d,int x,int y){d=m6(d);return DX[d]*y-DY[d]*x;}  // >0 left of direction d
// ---- plan ahead
struct Plan{int k;vector<int> l;bool cut;} F; int g; bool onF[S*S],tipF[S*S]; Pt Zc[12]; int nZ; Pt lineP[14]; bool hasline[14]; Pt endp; bool okplan;
void build(){memset(onF,0,sizeof onF);memset(tipF,0,sizeof tipF);okplan=true;Pt p{0,0};int d=0;nZ=0;for(int i=0;i<14;i++)hasline[i]=false;auto put=[&](Pt q){if(abs(q.x)>B||abs(q.y)>B)return;if(onF[id(q.x,q.y)]||(q.x==0&&q.y==0))okplan=false;onF[id(q.x,q.y)]=true;};
 vector<Pt> tp;hasline[0]=true;lineP[0]=p;for(int i=0;i<=F.k;i++){p=go(p,0);put(p);}Zc[nZ++]=p;
 for(size_t a=0;a<F.l.size();a++){tp.push_back(go(p,d));d--;hasline[-d]=true;lineP[-d]=p;for(int i=0;i<F.l[a];i++){p=go(p,d);put(p);}Zc[nZ++]=p;}
 if(F.cut){tp.push_back(go(p,d));for(int i=1;i<=2;i++)put(go(p,d-1,i));g=d-1;endp=p;} else {g=d;endp=p;for(int i=1;i<=30;i++)put(go(p,d,i));}
 for(Pt q:tp){if(onF[id(q.x,q.y)])okplan=false;tipF[id(q.x,q.y)]=true;}}
// ---- new plans: cheapest cost from node p, direction d, start type T (0 left start, 1 right corner, 2 straight on at a tip)
const int DM=22; int zc,zi;
// separate full memo for each (class,step)
struct Tab{vector<int> v,ch;vector<int> st;}; Tab TAB[4][6]; int cur=0; ll nonsimple=0;
#define PAYR(m) EL[m]
#define PAYI(m) EI[m]
int GG(Pt p,int d,int T){ // same recursion with table TAB[zc][zi]
 if(d<g||d-g>=DM-1||abs(p.x)>B-6||abs(p.y)>B-6)return INF; if(F.cut&&d==g)return (T==1&&p.x==endp.x&&p.y==endp.y)?0:INF;
 Tab&X=TAB[zc][zi]; int k=(id(p.x,p.y)*DM+(d-g))*3+T; if(X.st[k]==cur)return X.v[k]; int best=INF,ch=0; bool allowed=!(d<=0&&hasline[-d]&&cr(d,p.x-lineP[-d].x,p.y-lineP[-d].y)<0);
 if(allowed){Pt q=p;for(int L=1;L<=26;L++){q=go(q,d);if(abs(q.x)>B-4||abs(q.y)>B-4)break;int c=id(q.x,q.y);if(dead[zc][zi][c])break;if(LONG&&d>-LA&&!nearA[c])break;if(d>0&&onF[c])break;
   if(d==g){int s=cr(g+1,q.x-endp.x,q.y-endp.y);if(s==0){if(L>=3){int v=T==2?CI[L]:I_[T==1][L];if(LONG&&d==-LA)v=HI[T][L];if(v<best){best=v;ch=L;}}break;}if(s<0)break;continue;}
   if(T==1&&L<2)continue;Pt t=go(q,d);if(abs(t.x)>B-1||abs(t.y)>B-1)break;if(dead[zc][zi][id(t.x,t.y)])continue;int v=T==2?C_[L]:R[T==1][L];if(LONG&&d==-LA)v=HT[T][L];if(v>=best)continue;int r=GG(q,d-1,1);if(r<INF&&v+r<best){best=v+r;ch=L;}}}
 X.st[k]=cur;X.v[k]=best;X.ch[k]=ch;return best;}
int LFIRST=0;
int GP(Pt p,int d){ int best=INF;LFIRST=0; if(d<g||d-g>=DM-1||abs(p.x)>B-6||abs(p.y)>B-6)return INF; if(F.cut&&d==g)return INF; if(d<=0&&hasline[-d]&&cr(d,p.x-lineP[-d].x,p.y-lineP[-d].y)<0)return INF;
 Pt q=p;for(int L=1;L<=26;L++){q=go(q,d);if(abs(q.x)>B-4||abs(q.y)>B-4)break;int c=id(q.x,q.y);if(dead[zc][zi][c])break;if(LONG&&d>-LA&&!nearA[c])break;if(d>0&&onF[c])break;
  if(d==g){int s=cr(g+1,q.x-endp.x,q.y-endp.y);if(s==0){if(L>=3){int v=LONG&&d==-LA?HI[3][L]:I_[0][L]+EI[L];if(v<best){best=v;LFIRST=L;}}break;}if(s<0)break;continue;}
  Pt t=go(q,d);if(abs(t.x)>B-1||abs(t.y)>B-1)break;if(dead[zc][zi][id(t.x,t.y)])continue;int v=LONG&&d==-LA?HT[3][L]:R[0][L]+EL[L];if(v>=best)continue;int r=GG(q,d-1,1);if(r<INF&&v+r<best){best=v+r;LFIRST=L;}}
 return best;}
void hats(){int far=H(2,0,3,FAR)/2;for(int L=1;L<40;L++)for(int q=0;q<4;q++){HT[q][L]=HI[q][L]=-INF;for(int i=0;i<=5;i++){int m=L+2*i;int a=q==0?R[0][m]:q==1?R[1][m]:q==2?C_[m]:R[0][m]+PAYR(m),b=q==0?I_[0][m]:q==1?I_[1][m]:q==2?CI[m]:I_[0][m]+PAYI(m);HT[q][L]=max(HT[q][L],a-2*i*far);HI[q][L]=max(HI[q][L],b-2*i*far);}}}
void frame(){ // near zone and strip of the long ray: x = coordinate along the ray, y = height on the left; (x,y) solves p-start = x*u(dir)+y*u(dir+1)
 Pt p{0,0};int len=F.k+1;for(int i=0;i<LA;i++){p=go(p,-i,i==0?F.k+1:F.l[i-1]);len=F.l[i];} LNG=len;int ax=DX[m6(-LA)],ay=DY[m6(-LA)],bx=DX[m6(1-LA)],by=DY[m6(1-LA)],det=ax*by-ay*bx;
 {auto sof=[&](int X,int Y){int u=X-p.x,v=Y-p.y;return (u*by-v*bx)/det+(ax*v-ay*u)/det;}; // largest s of a dead node or of a node of F before the long ray
  for(int c=0;c<4;c++)for(int e=0;e<6;e++)for(int X=-9;X<=9;X++)for(int Y=-9;Y<=9;Y++)if(dead[c][e][id(X,Y)])SMAX=max(SMAX,sof(X,Y)); Pt q{0,0};for(int i=0;i<LA;i++)for(int a=0;a<(i==0?F.k+1:F.l[i-1]);a++){SMAX=max(SMAX,sof(q.x,q.y));q=go(q,-i);}}
 for(int X=-B;X<=B;X++)for(int Y=-B;Y<=B;Y++){int u=X-p.x,v=Y-p.y;int x=(u*by-v*bx)/det,y=(ax*v-ay*u)/det;nearA[id(X,Y)]=x<LNG&&x+y<LNG;stripA[id(X,Y)]=y>=1&&y<=LY&&x+y>=LX&&x+y<=LNG;}}
bool simpleT(int c,int i,Pt p,int d,int T,int L1=0){Tab&X=TAB[c][i];set<pair<int,int>> s;s.insert({p.x,p.y});vector<Pt> tp;while(true){if(F.cut&&d==g)break;int L=L1?L1:X.ch[(id(p.x,p.y)*DM+(d-g))*3+T];L1=0;for(int a=1;a<=L;a++){p=go(p,d);if(!s.insert({p.x,p.y}).second)return false;}if(d==g){for(int a=1;a<20;a++){Pt q=go(p,d,a);if(s.count({q.x,q.y}))return false;}break;}tp.push_back(go(p,d));d--;T=1;}for(Pt q:tp)if(s.count({q.x,q.y}))return false;return true;}
ll nadm=0;bool tipC[S*S];int ALLOWTIP=0,TIPPAY=0;
int start(int c,int i,Pt p,int d,int T,int pay,int w){zc=c;zi=i;if(LONG&&(d<-LA||!nearA[id(p.x,p.y)]))return INF;if(w==2){Pt f=go(p,d);if(tipC[id(f.x,f.y)]&&!ALLOWTIP){nadm++;if(!TIPPAY)return INF;pay=1;}}if(pay){int v=GP(p,d);if(v<INF&&!simpleT(c,i,p,d,0,LFIRST)){nonsimple++;return INF;}return v;}
 int v=GG(p,d,T);if(v<INF&&!simpleT(c,i,p,d,T)){nonsimple++;return INF;}return v;}
// ---- chains
ll pics=0,viol=0,stuck=0,expanded=0; LL worstS=0;double worst=-1e18;string worstat; int maxdepth=0; ll worstint=-(1LL<<60);
bool onC[S*S]; int LOWF=0,NOST2=0; vector<int> path; int VOLD[2][4];
struct St{int c;int v[6];};
string desc(int K,int t,int n){string s="K"+to_string(K)+" t"+to_string(t)+" n"+to_string(n)+" k"+to_string(F.k)+" l";for(int x:F.l)s+=" "+to_string(x);s+=F.cut?" cut":" last";s+=" | chain dirs";for(int d:path)s+=" "+to_string(d);return s;}
bool STOPV=false; int DCUT=40;
bool SOLVE=false; double HN[96]; bool raised=false; int DSOL=18; int curdepth=0; double OMEGA=1; double maxraise=0;
bool solveh(int K,int t,int n,const int*v,bool deepest){int s=LS[K].size();double sum=0;for(int i=0;i<s;i++)if(v[i]>=INF)return deepest?true:false;int nn=min(n,3);int hk=F.cut||!F.l.empty()?F.k:FAR;int ix=24*K+12*t+3*nn+min(hk/2,2);double h=W[ix];
 for(int i=0;i<s;i++)sum+=(double)P[K][i]/(double)QT[K]*(v[i]-(VOLD[t][nn]-h));double need=(double)Q[K]/(double)QT[K]*1000.*NE[K]+sum;if(need<=HN[ix]*(1+1e-9))return true;if(!deepest)return false;double nv=h+OMEGA*(need-h)+2;maxraise=max(maxraise,(need-h)/h);if(nv>HN[ix]){HN[ix]=nv;if(nn==3)HN[24*K+12*(1-t)+9+min(hk/2,2)]=nv;raised=true;}return true;}
bool holds(int K,int t,int n,const int*v,bool rec){if(SOLVE)return solveh(K,t,n,v,curdepth>=DSOL);int s=LS[K].size();LL sum=0;for(int i=0;i<s;i++){if(v[i]>=INF)return false;sum+=P[K][i]*(LL)(v[i]-VOLD[t][min(n,3)]);}
 int hk=F.cut||!F.l.empty()?F.k:FAR; LL rhs=Q[K]*(LL)(H(K,t,n,hk)-1000*NE[K]);LL df=sum-rhs; if(df>0)return false; if(rec){pics++;double r=(double)df/(double)Q[K]/1000;if(r>worst){worst=r;worstat=desc(K,t,n);}}return true;}
int unitof(int n,int k,bool lastray){if(lastray)return n==0?0:2;if(n==0)return k%2==0?1:0;if(k%2==0)return 2;return n>=2?3:-1;}
ll dfsnodes=0,pockets=0;
bool outside(Pt p){ // can a path of free nodes still come from far away to p?  (planar: lattice paths cannot cross without a common node)
 static int seen[S*S],sc=0;static int st[S*S];sc++;int n=0;st[n++]=id(p.x,p.y);seen[st[0]]=sc;while(n){int a=st[--n];int x=a/S-B,y=a%S-B;if(max(abs(x),abs(y))>=22||(LONG&&!nearA[a]))return true;for(int d=0;d<6;d++){int u=x+DX[d],v=y+DY[d],b=id(u,v);if(seen[b]==sc)continue;seen[b]=sc;if(onC[b]||((onF[b]||tipF[b])&&(!LONG||nearA[b])))continue;st[n++]=b;}}return false;}
// state: p oldest node, cur = direction of the oldest edge (of the ray, before any edge: 0), runlen = edges of the oldest ray so far, newer = kind of the corner at the newer end of the oldest ray (-1 front, 0 left, 1 right); n,t class of the unit (t=-1 unknown, n = straight edges so far)
void dfs(Pt p,int cu,int runlen,int newer,int n,int t,const int*v0,int K,int cls,int depth){
 if(STOPV)return; dfsnodes++; if(depth>=5&&!outside(p)){pockets++;return;} if(getenv("DBG")&&dfsnodes%atoi(getenv("DBG"))==0){printf("dbg nodes %lld pics %lld depth %d K%d v",dfsnodes,pics,depth,K);if(K>=0)for(int i=0;i<(int)LS[K].size();i++)printf(" %d",v0[i]);printf(" old %d | %s\n",VOLD[max(t,0)%2][min(n,3)],desc(max(K,0),max(t,0),n).c_str());fflush(stdout);if(dfsnodes>20*atoll(getenv("DBG")))exit(0);} if(F.cut&&depth>DCUT){viol++;STOPV=true;if(getenv("SHOW")){printf("  unsatisfied: %s V",desc(max(K,0),max(t,0)%2,n).c_str());if(K>=0)for(int i=0;i<(int)LS[K].size();i++)printf(" %d",v0[i]);printf(" old %d\n",VOLD[max(t,0)%2][min(n,3)]);}return;} if(!F.cut&&depth>30&&getenv("FIRST")){viol++;STOPV=true;} maxdepth=max(maxdepth,depth); if(depth>45){stuck++;viol++;if(viol<20)printf("  DEPTH %s\n",desc(max(K,0),max(t,0),n).c_str());return;}
 static const int TURN[4]={0,1,-1,-2};
 for(int a=0;a<4;a++){int tn=TURN[a];int d=cu+tn;Pt q=go(p,d+3);if(abs(q.x)>B-8||abs(q.y)>B-8){stuck++;viol++;if(F.cut)STOPV=true;continue;}int iq=id(q.x,q.y);if(onC[iq]||((onF[iq]||tipF[iq])&&(!LONG||nearA[iq])))continue; if(LONG&&stripA[iq])continue; if((LOWF||!F.cut)&&d<g-1)continue; /* rule of version 3: rays of C have directions >= g-1; for a beginning g is not known, so every direction */
  Pt tp=go(p,d);int it=id(tp.x,tp.y);
  if(tn!=0){if(onC[it])continue; if((onF[it]||tipF[it])&&(!LONG||nearA[it]))continue; if(tn==1&&newer==1&&runlen<2)continue; if(tn==1&&newer==-1&&!(F.l.empty()&&!F.cut)&&runlen+F.k+1<2)continue;}
  if(LONG&&!nearA[iq]){viol++;STOPV=true;FAR_=true;return;}
  int nn=n,tt=t; if(t==-1){if(tn==0)nn=n+1;else tt=(tn==1)?1:0;}
  bool det=(t!=-1)||tt!=-1||nn>=3; int KK=K,cc=cls; int v[6]; 
  if(t==-1&&tt==-1&&nn>=3){tt=2;} // n>=3: type irrelevant (weights equal), both types checked
  if(det&&K<0){KK=unitof(min(nn,3),F.k,F.l.empty()&&!F.cut);cc=(tt==1&&nn<=2)?nn:3;}
  if(det&&KK<0)continue; // this unit does not occur
  onC[iq]=true;if(tn!=0)onC[it]=true;path.push_back(d);
  if(det){int s=LS[KK].size(); memset(tipC,0,sizeof tipC);{Pt x{0,0};int c0=0;for(int e:path){if(e==c0+1){Pt z=go(x,e);tipC[id(z.x,z.y)]=true;}x=go(x,e+3);c0=e;}} // tips of right corners
     for(int i=0;i<6;i++)v[i]=INF; int m=path.size();
     for(int i=0;i<s;i++){Pt x{0,0};int c0=0;for(int b=0;b<m;b++){int e=path[b],trn=e-c0;Pt y=go(x,e+3); bool more=b+1<m; // x: corner or inner node, reached with direction e; y: older end of this edge; more: the edge before it is known
        if(trn==1){for(int w=1;w<=2;w++)if(!dead[cc][i][id(x.x,x.y)])v[i]=min(v[i],start(cc,i,x,e+w,0,w==2&&!more,w));Pt z=go(x,e);if(!NOST2){Pt z1=go(z,e);if(!onC[id(z1.x,z1.y)]&&!dead[cc][i][id(z.x,z.y)])v[i]=min(v[i],start(cc,i,z,e,2,0,0));}}
        if(trn==-1&&!dead[cc][i][id(x.x,x.y)])v[i]=min(v[i],start(cc,i,x,e+2,0,!more,2));
        if(trn==0&&b>0&&!dead[cc][i][id(x.x,x.y)])for(int w=1;w<=2;w++)v[i]=min(v[i],start(cc,i,x,e+w,0,w==2&&!more,w));
        if(!more&&!dead[cc][i][id(y.x,y.y)])for(int w=1;w<=2;w++)v[i]=min(v[i],start(cc,i,y,e+w,0,1,0)); x=y;c0=e;}
       if(cc<3){int e=i/3,j=i%3,ccc=cc+e;if(ccc<=2)for(auto q3:SHST[ccc][j])v[i]=min(v[i],start(cc,i,Pt{q3.x+e,q3.y},q3.d,0,1,0));}}
   curdepth=depth;bool all=true; for(int ty=0;ty<2;ty++)if(tt==2||tt==ty){if(!holds(KK,ty,nn,v,false))all=false;} if(all){for(int ty=0;ty<2;ty++)if(tt==2||tt==ty)holds(KK,ty,nn,v,true);} 
   if(!all&&SOLVE&&depth>=DSOL)all=true; if(!all){expanded++; if(!STOPV)dfs(q,d,tn==0?runlen+1:1,tn==0?newer:(tn==1?1:0),nn,tt,v,KK,cc,depth+1);} }
  else dfs(q,d,tn==0?runlen+1:1,tn==0?newer:(tn==1?1:0),nn,tt,v0,-1,-1,depth+1);
  onC[iq]=false;if(tn!=0)onC[it]=false;path.pop_back();
 }
}
// result of one beginning: true if every chain is satisfied (or impossible)
bool FAILFAST=false; 
bool planholds(){STOPV=false;build();if(!okplan)return true;cur++;for(int t=0;t<2;t++)for(int n=0;n<4;n++){bool lr=F.l.empty()&&!F.cut;int v=lr?last_(t,n,F.k+1):run_(t,n,F.k+1);if(v<INF)for(size_t a=0;a<F.l.size();a++)v+=(!F.cut&&a+1==F.l.size())?I_[1][F.l[a]]:R[1][F.l[a]];VOLD[t][n]=v;}
 if(LONG)frame(); ll v0=viol; memset(onC,0,sizeof onC);onC[id(0,0)]=true;path.clear();int none[6]={INF,INF,INF,INF,INF,INF};dfs({0,0},0,0,-1,0,-1,none,-1,-1,0);return viol==v0;}
ll nplans=0,nref=0,nleaf=0;vector<string> bad; string pname(){string s="k"+to_string(F.k)+" l";for(int x:F.l)s+=" "+to_string(x);return s+(F.cut?" cut":" last");}
FILE*LEAF=0; vector<Plan> REF;
void tree(Plan f,int depth){if(!bad.empty()&&getenv("FIRST"))return;F=f;nplans++;auto keep=make_tuple(pics,viol,stuck,worst,worstat);bool ok=planholds(); if(ok){nleaf++;if(LEAF){fprintf(LEAF,"%d",f.k);for(int x:f.l)fprintf(LEAF," %d",x);fprintf(LEAF,f.cut?" cut\n":" last\n");fflush(LEAF);}return;}
 if(f.cut){tie(pics,viol,stuck,worst,worstat)=keep;nref++;REF.push_back(f);if(depth>8){viol++;bad.push_back(pname()+" depth");return;}for(int L=7;L<=LASTMAX;L++){Plan h=f;h.cut=false;h.l.push_back(L);tree(h,depth);}for(int L=2;L<=LMAX;L++){Plan h=f;h.l.push_back(L);tree(h,depth+1);}return;}
 bad.push_back(pname());}
#ifndef NOMAIN
int main(int c,char**v){FILE*f=fopen(v[1],"r");vector<int> w;char line[8192];while(fgets(line,8192,f))if(line[0]=='W'){w.clear();char*s=strtok(line+1," |\n");while(s){w.push_back(atoi(s));s=strtok(0," |\n");}}fclose(f);if(w.size()!=96)return 2;if(getenv("MULT"))MULT=atof(getenv("MULT"));for(int i=0;i<96;i++)W[i]=MULT==1?w[i]:2*(int)(MULT*w[i]/2);
 if(getenv("BUMP")){int i,d;sscanf(getenv("BUMP"),"%d:%d",&i,&d);W[i]+=d;printf("weight %d: %d -> %d\n",i,w[i],W[i]);} if(getenv("LOW"))LOWF=1;if(getenv("ALLOWTIP"))ALLOWTIP=1;if(getenv("TIPPAY"))TIPPAY=1;if(getenv("DCUT"))DCUT=atoi(getenv("DCUT"));if(getenv("NOST2"))NOST2=1;
 for(int j=0;j<3;j++)fT[j]=llround(atof(v[2+j])*10000);fS=llround(atof(v[5])*10000);if(c>6)KMAX=atoi(v[6]);if(c>7)LMAX=atoi(v[7]);if(c>8)LASTMAX=atoi(v[8]);int pi=0,pn=1;if(getenv("PART"))sscanf(getenv("PART"),"%d/%d",&pi,&pn);
 for(int K=0;K<4;K++)for(int k=0;k<3;k++)if(W[24*K+9+k]!=W[24*K+21+k]){printf("types differ at n>=3\n");} tables();probs();zones();for(int a=0;a<4;a++)for(int b=0;b<6;b++){TAB[a][b].v.assign(S*S*DM*3,0);TAB[a][b].ch.assign(S*S*DM*3,0);TAB[a][b].st.assign(S*S*DM*3,0);}
 printf("allowance by length:");for(int L=1;L<=8;L++)printf(" %d",EL[L]);printf("\nE %d  R0 %d %d %d %d  R1 %d %d %d far edge %d\n",E,R[0][1],R[0][2],R[0][3],R[0][4],R[1][2],R[1][3],R[1][4],H(2,0,3,FAR)/2);
 if(getenv("PLAN")){Plan f;char*s=strtok(getenv("PLAN")," ");f.k=atoi(s);f.cut=true;while((s=strtok(0," "))){if(!strcmp(s,"cut"))f.cut=true;else if(!strcmp(s,"last"))f.cut=false;else f.l.push_back(atoi(s));}F=f;bool ok=planholds();printf("PLAN %s holds %d pictures %lld worst %.6f %s\n",pname().c_str(),ok,pics,worst,worstat.c_str());return 0;}
 if(getenv("LEAVES")&&!getenv("SOLVE"))LEAF=fopen(getenv("LEAVES"),"w");
 if(getenv("SOLVE")){SOLVE=true;OMEGA=atof(getenv("SOLVE"));int maxit=getenv("ITMAX")?atoi(getenv("ITMAX")):200;double SL=getenv("SL")?atof(getenv("SL")):1.0;vector<Plan> L;FILE*z=fopen(getenv("LEAVES"),"r");while(fgets(line,8192,z)){Plan f;char*q=strtok(line," \n");f.k=atoi(q);f.cut=true;while((q=strtok(0," \n"))){if(!strcmp(q,"cut"))f.cut=true;else if(!strcmp(q,"last"))f.cut=false;else f.l.push_back(atoi(q));}L.push_back(f);}fclose(z);
  for(int it=0;it<maxit;it++){maxraise=0;int nr=0;for(auto&f:L){for(int i=0;i<96;i++)HN[i]=W[i];raised=false;F=f;planholds();if(raised){nr++;for(int i=0;i<96;i++)if(HN[i]>W[i])W[i]=2*(int)ceil(HN[i]/2);tables();}}
   printf("round %d plans that raised %d largest raise %.5f far %d E %d\n",it,nr,maxraise,H(2,0,3,FAR)/2,E);fflush(stdout);if(!nr)break;if(H(2,0,3,FAR)/2>1500000){printf("diverged\n");break;}FILE*o=fopen(getenv("OUTW"),"w");fprintf(o,"W");for(int i=0;i<96;i++)fprintf(o," %d",W[i]);fprintf(o,"\n");fclose(o);}return 0;}
 if(getenv("LONGRAY")){int a0=0,b0=0,x=0,y=9;sscanf(getenv("LONGRAY"),"%d,%d,%d,%d",&a0,&b0,&x,&y);int e=min(KMAX+1,LMAX);string why; if(a0>e+1)why+=" rays of "+to_string(e+1)+" to "+to_string(a0-1)+" edges are in neither list;"; if(b0>LASTMAX+1)why+=" last rays of "+to_string(LASTMAX+1)+" to "+to_string(b0-1)+" edges are in neither list;"; if(a0<7||b0<7)why+=" a long ray needs 7 edges;"; if(x<7||y>4)why+=" the strip is larger than that of the lemma on channels;"; if(pn>1)why+=" only a part of the tree;";
  if(why.size()){printf("RESULT w5T long rays REFUSED, NOT COMPLETE:%s nothing was run\n",why.c_str());return 3;}}
 vector<Plan> roots;for(int k=0;k<=KMAX;k++)roots.push_back({k,{},true});for(int k=7;k<=LASTMAX;k++)roots.push_back({k,{},false});
 for(size_t a=0;a<roots.size();a++)if((int)(a%pn)==pi){tree(roots[a],0);fflush(stdout);}
 if(getenv("LONGRAY")){int a0,b0;if(sscanf(getenv("LONGRAY"),"%d,%d,%d,%d",&a0,&b0,&LX,&LY)!=4)return 2; int nb0=REF.size();ll bad0=viol;size_t bd=bad.size();vector<Plan> Bg=REF;Bg.push_back({-1,{},true});LONG=true;hats();ll np=0,nr2=0,vac=0;pics=0;worst=-1e18;maxdepth=0;vector<string> open_;
  auto test=[&](Plan f){F=f;STOPV=false;FAR_=false;auto keep=make_tuple(pics,viol,stuck,worst,worstat);np++;bool ok=planholds();if(!okplan)vac++;if(!ok)tie(pics,viol,stuck,worst,worstat)=keep;return ok;};
  for(auto&b:Bg)for(int la=0;la<2;la++)for(int e=0;e<2;e++){Plan f;int L=(la?b0:a0)+e;if(b.k<0){f.k=L-1;LA=0;}else{f=b;f.l.push_back(L);LA=f.l.size();}f.cut=!la;if(test(f))continue;if(la){open_.push_back(pname()+(FAR_?" leaves":""));continue;}nr2++;for(int m=2;m<=8;m++)for(int c2=0;c2<2;c2++){if(c2?m>7:m<7)continue;Plan h=f;h.cut=c2;h.l.push_back(m);if(!test(h))open_.push_back(pname()+(FAR_?" leaves":""));}}
  for(size_t i=0;i<open_.size()&&i<12;i++)printf("  not decided: %s\n",open_[i].c_str());
  printf("RESULT w5T long rays: losses %lld %lld %lld | %lld, tree k<=%d l<=%d violated %lld (%zu), refined beginnings %d; long ray >= %d, last ray >= %d, strip s >= %d, heights 1..%d: plans %lld (not simple %lld), refined by the next ray %lld, pictures %lld, NOT decided %zu, depth %d, worst %.6f at %s | largest s of a dead or earlier node %d | %s\n",fT[0],fT[1],fT[2],fS,KMAX,LMAX,bad0,bd,nb0,a0,b0,LX,LY,np,vac,nr2,pics,open_.size(),maxdepth,worst,worstat.c_str(),SMAX,open_.empty()&&!bad0&&!bd&&!vac&&SMAX<LX?"COMPLETE: rays of every length":"NOT COMPLETE");return 0;}
 printf("RESULT w5T: losses %lld %lld %lld | %lld (1/10000), k<=%d l<=%d last<=%d%s: beginnings %lld, refined %lld, leaves %lld; pictures %lld, violated %lld, no way on %lld, plans violated %zu (%s), not simple %lld, pockets %lld, chain nodes %lld, depth %d, worst %.6f at %s | starts at a known tip met %lld\n",fT[0],fT[1],fT[2],fS,KMAX,LMAX,LASTMAX,LOWF?" LOW":"",nplans,nref,nleaf,pics,viol,stuck,bad.size(),bad.empty()?"":bad[0].c_str(),nonsimple,pockets,dfsnodes,maxdepth,worst,worstat.c_str(),nadm);}
#endif
