// s8.cpp : own check of condition (8.1) of the paper for all pictures, written from Sections 6, 7, 8 and Appendix A; with a second mode for ONE LONG RAY (Lemma "long rays"). Exact, 128-bit integers.
// Mode LONG: the ray number a of the plan F (direction -a) has the length l0 or l0+1 and stands for all lengths of the same parity. Relative coordinates (x,y) on this ray: it runs from (0,0) to (l0,0), its left side is y>0, sigma=x+y.
//  chains: no node of C in the strip B = { XS <= sigma <= l0, 1 <= y <= YS } (the other chains are treated by hand); nodes of F are respected only where x<l0 and sigma<l0 (near); a chain that is not decided and leaves the near zone = FAIL.
//  new plans: must have a ray of direction -a; everything before this ray lies in the near zone; the cost of this ray is the largest value of cost(m+2i)-2i*(far edge) over i>=0. So a decided picture stays decided when the ray of F and this ray are lengthened by 2i.
// usage: s8 WEIGHTS f0 f1 f2 fS MODE(0: E for every start, 1: appendix) KMAX LMAX LAST1       ordinary tree, k<=KMAX, l<=LMAX, last ray LAST1, LAST1+1
// -DBIG: larger box, for lists up to k<=16, l<=17.
//        s8 WEIGHTS f0 f1 f2 fS MODE long L0 L0LAST XS YS KMAX LMAX                         the refined beginnings of the ordinary tree (k<=KMAX, l<=LMAX) with a long ray behind them
// COMPLETE is printed only if every length is in the tree or in the long list (first rays from 1 edge, next rays from 2, last rays from 7, a first ray that is the last one from 8); a gap or a strip larger than that of the lemma on channels is REFUSED before the run.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <vector>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <algorithm>
#include <fstream>
#include <sstream>
#include <iostream>
#include "zones5.h"
using namespace std; typedef __int128 LL; typedef long long ll;
const int UX[6]={1,0,-1,-1,0,1},UY[6]={0,1,1,0,-1,-1}; const ll INFC=1000000000000LL;
int md(int d){return ((d%6)+6)%6;}
struct N{int x,y; bool operator<(const N&o)const{return x!=o.x?x<o.x:y<o.y;} bool operator==(const N&o)const{return x==o.x&&y==o.y;}};
N mv(N p,int d,int n=1){d=md(d);return {p.x+n*UX[d],p.y+n*UY[d]};}
int leftof(int d,N p,N q){d=md(d);return UX[d]*(q.y-p.y)-UY[d]*(q.x-p.x);} // >0: q left of the line of direction d through p
ll W[96]; ll hh(int K,int t,int n,int k){return W[24*K+12*t+3*min(n,3)+min(k,4)/2];}
const int EDG[4]={1,2,2,1};
// run: ray of type t, n edges done, L edges to the corner, plus the overshoot
ll run(int t,int n,int L){int rem=L+1;ll c=0;bool first=true;while(rem>0){int K; if(n==0)K=(rem-1)%2==0?0:1; else if(first&&rem%2)K=3; else K=2; if(rem==1&&K!=0)return INFC; c+=hh(K,t,n,max(rem-2,0));rem-=EDG[K];n+=EDG[K];first=false;} return c;}
ll lastrun(int t,int n,int L){ll c=0;if(n==0){c=hh(0,t,0,99);n=1;L--;}while(L>=2){c+=hh(2,t,n,99);n+=2;L-=2;}if(L)c+=hh(2,t,n,99)/2;return c;}
ll R[2][64],RL[2][64],RT[64],RTL[64],E=0,EL[64],ELL[64];
void tab(){for(int L=1;L<64;L++){RT[L]=RTL[L]=0;for(int t=0;t<2;t++){R[t][L]=run(t,0,L);RL[t][L]=lastrun(t,0,L);for(int n=2;n<4;n++){RT[L]=max(RT[L],run(t,n,L));RTL[L]=max(RTL[L],lastrun(t,n,L));}}}
 for(int L=2;L<30;L++)for(int i=1;i<L;i++)for(int M=2;M<30;M++)E=max(E,max(R[0][L-i]+R[1][M+i]-R[0][L]-R[1][M],R[0][L-i]+RL[1][M+i]-R[0][L]-RL[1][M]));
 for(int L=1;L<32;L++){EL[L]=ELL[L]=0;for(int M=2;M<30;M++){for(int i=1;i<L;i++)EL[L]=max(EL[L],max(R[0][L-i]+R[1][M+i]-R[0][L]-R[1][M],R[0][L-i]+RL[1][M+i]-R[0][L]-RL[1][M]));EL[L]=max(EL[L],max(R[0][M+L]-R[0][L]-R[1][M],RL[0][M+L]-R[0][L]-RL[1][M]));}for(int i=1;i<L;i++)ELL[L]=max(ELL[L],RL[0][i]-RL[0][L]);}}
int f[4],MODE; vector<int> LOSS[4]; LL PN[4][6],QN[4],TEN[4];
void probs(){LOSS[0]={f[0],f[1],f[2]};LOSS[1]={f[0],f[1],f[2],f[3],f[3],f[3]};LOSS[2]=vector<int>(6,f[3]);LOSS[3]=vector<int>(3,f[3]);for(int K=0;K<4;K++){int s=LOSS[K].size();TEN[K]=1;for(int i=0;i<s;i++)TEN[K]*=10000;LL q=1;for(int i=0;i<s;i++){PN[K][i]=q*LOSS[K][i];for(int a=i+1;a<s;a++)PN[K][i]*=10000;q*=10000-LOSS[K][i];}QN[K]=q;}}
// the plan
struct Pl{int k;vector<int> l;bool last;}; Pl F; vector<N> Fn; set<N> Fs,Ft; vector<pair<int,N>> Fl; N endp; int g; ll restcost;
bool build(){Fn.clear();Fs.clear();Ft.clear();Fl.clear();N p{0,0};int d=0;Fs.insert(p);Fl.push_back({0,p});auto adv=[&](int n){for(int i=0;i<n;i++){p=mv(p,d);if(!Fs.insert(p).second)return false;Fn.push_back(p);}return true;};
 if(!adv(F.k+1))return false; restcost=0; for(size_t a=0;a<F.l.size();a++){Ft.insert(mv(p,d));d--;Fl.push_back({d,p});if(!adv(F.l[a]))return false;restcost+=(F.last&&a+1==F.l.size())?RL[1][F.l[a]]:R[1][F.l[a]];}
 endp=p; if(F.last){g=d;if(!adv(25))return false;} else {Ft.insert(mv(p,d));g=d-1;d--;if(!adv(2))return false;} for(auto&t:Ft)if(Fs.count(t))return false; return true;}
// dead nodes for unit step s (edge s/3, step s%3) and class c (0,1,2 or 3=none) of the front
set<N> DZ[4][6]; void zones(){for(int c=0;c<4;c++)for(int s=0;s<6;s++){int e=s/3,cc=c==3?3:min(c+e,3);for(auto&p:DEAD[cc][s%3])DZ[c][s].insert({p.x+e,p.y});}}
// ---- long ray
bool LONG=false; int LA=0,LL0=0,XS=7,YS=4; N sA; ll RH[4][40],RLH[4][40]; bool farhit=false;
N rel(N p){N q{p.x-sA.x,p.y-sA.y};for(int i=0;i<LA;i++)q=N{-q.y,q.x+q.y};return q;}
bool isnear(N p){N q=rel(p);return q.x<LL0&&q.x+q.y<LL0;} bool inB(N p){N q=rel(p);int g_=q.x+q.y;return q.y>=1&&q.y<=YS&&g_>=XS&&g_<=LL0;}
void hats(){ll half=hh(2,0,3,9)/2;for(int L=1;L<32;L++)for(int kd=0;kd<4;kd++){RH[kd][L]=RLH[kd][L]=-INFC;for(int D=0;D<=12&&L+D<32;D+=2){int m=L+D;ll c=kd==0?R[0][m]:kd==1?R[1][m]:kd==2?RT[m]:R[0][m]+EL[m],cl=kd==0?RL[0][m]:kd==1?RL[1][m]:kd==2?RTL[m]:RL[0][m]+ELL[m];RH[kd][L]=max(RH[kd][L],c-D*half);RLH[kd][L]=max(RLH[kd][L],cl-D*half);}}}
struct Memo{map<tuple<int,int,int>,pair<ll,int>> m;}; Memo ME[4][6]; ll nsimple=0;
#ifdef BIG
const int BX=90,PMAX=56,LRAY=45,RCH=62,CBOX=64;
#else
const int BX=60,PMAX=30,LRAY=26,RCH=32,CBOX=34;
#endif
 int mc,ms; const set<N>*DD;
static unsigned char deadA[4][6][2*BX+1][2*BX+1],fnA[2*BX+1][2*BX+1]; bool in(N p){return abs(p.x)<BX&&abs(p.y)<BX;}
bool isdead(N p){return deadA[mc][ms][p.x+BX][p.y+BX];}
pair<ll,int> ray(N p,int d,int kind,bool pay); // kind 0 left start,1 right corner,2 tip
ll go(N p,int d){ // cost behind a right corner at p into direction d
 if(d==g&&!F.last)return p==endp?0:INFC; if(d<g)return INFC; auto key=make_tuple(p.x,p.y,d);auto it=ME[mc][ms].m.find(key);if(it!=ME[mc][ms].m.end())return it->second.first;auto r=ray(p,d,1,false);ME[mc][ms].m[key]=r;return r.first;}
pair<ll,int> ray(N p,int d,int kind,bool pay){ if(d<g||(d==g&&!F.last)||d>g+19)return {INFC,0}; if(d<=0){N a=Fl[-d].second;if(leftof(d,a,p)<0)return {INFC,0};}
 if(max(abs(p.x),abs(p.y))>PMAX)return {INFC,0}; pair<ll,int> b{INFC,0};N q=p; for(int L=1;L<=LRAY;L++){q=mv(q,d);if(!in(mv(q,d)))break;if(isdead(q))break;if(LONG&&d>-LA&&!isnear(q))break;if(d>0&&fnA[q.x+BX][q.y+BX])break;
  if(d==g){int s=leftof(g+1,endp,q);if(s==0){if(L>=3){ll c=kind==2?RTL[L]:RL[kind][L];if(pay)c+=ELL[L];if(LONG&&d==-LA)c=RLH[pay?3:kind][L];if(c<b.first)b={c,L};}break;}if(s<0)break;continue;}
  if(kind==1&&L<2)continue;if(isdead(mv(q,d)))continue;ll c=kind==2?RT[L]:R[kind][L];if(pay)c+=EL[L];if(LONG&&d==-LA)c=RH[pay?3:kind][L];if(c>=b.first)continue;ll r=go(q,d-1);if(r<INFC&&c+r<b.first)b={c+r,L};}
 return b;}
ll start(int c,int s,N p,int d,int kind,bool pay){mc=c;ms=s;if(LONG&&(d<-LA||!isnear(p)))return INFC;auto r=ray(p,d,kind,pay);if(r.first>=INFC)return INFC; // simple?
 set<N> v{p};vector<N> tp;N x=p;int L=r.second,dd=d;while(true){for(int i=0;i<L;i++){x=mv(x,dd);if(!v.insert(x).second){nsimple++;return INFC;}}if(dd==g){for(int i=1;i<15;i++)if(v.count(mv(x,dd,i))){nsimple++;return INFC;}break;}tp.push_back(mv(x,dd));dd--;if(!F.last&&dd==g)break;go(x,dd);L=ME[c][s].m[make_tuple(x.x,x.y,dd)].second;}
 for(auto&t:tp)if(v.count(t)){nsimple++;return INFC;}return r.first;}
map<tuple<int,int,int,int,int,int,int>,ll> SC; ll cstart(int c,int s,N p,int d,int kind,bool pay){auto k=make_tuple(c,s,p.x,p.y,d,kind,(int)pay);auto it=SC.find(k);if(it!=SC.end())return it->second;return SC[k]=start(c,s,p,d,kind,pay);}
// the chain: dirs[0] = direction of the youngest cut edge, going back
vector<int> dirs; set<N> Cs; ll pics=0,viol=0,pocket=0; double worst=-1e30; int maxdep=0; bool stop; string wtxt;
string show(int K,int t,int n){string s="K"+to_string(K)+" t"+to_string(t)+" n"+to_string(n)+" k"+to_string(F.k);for(int a:F.l)s+=" "+to_string(a);s+=F.last?" last |":" .. |";for(int d:dirs)s+=" "+to_string(d);return s;}
bool blockF(N b){return (Fs.count(b)||Ft.count(b))&&(!LONG||isnear(b));}
bool reach(N p){static int stamp[2*BX+1][2*BX+1],sc=0;sc++;vector<N> st{p};stamp[p.x+BX][p.y+BX]=sc;while(!st.empty()){N a=st.back();st.pop_back();if(max(abs(a.x),abs(a.y))>RCH||(LONG&&!isnear(a)))return true;for(int d=0;d<6;d++){N b=mv(a,d);if(!in(b)||stamp[b.x+BX][b.y+BX]==sc)continue;stamp[b.x+BX][b.y+BX]=sc;if(Cs.count(b)||blockF(b))continue;st.push_back(b);}}return false;}
bool satisfied(int t,int n,bool rec){ // all known starts for the picture (dirs, F); n = min(..,3)
 bool lastray=F.last&&F.l.empty(); int K; int k=lastray?99:F.k; if(n==0)K=lastray?0:(F.k%2?0:1); else if(lastray)K=2; else if(F.k%2==0)K=2; else {if(n==1)return true;K=3;}
 int cl=(t==1&&n<=2)?n:3; int S=LOSS[K].size(); LL sum=0; ll V=lastray?lastrun(t,n,F.k+1):run(t,n,F.k+1); V+=restcost;
 // nodes with arrival
 vector<N> nd;{N x{0,0};nd.push_back(x);for(int d:dirs){x=mv(x,d+3);nd.push_back(x);}} int m=dirs.size();
 set<N> tips;for(int i=0;i<m;i++){int out=i?dirs[i-1]:0;if(dirs[i]==out+1)tips.insert(mv(nd[i],dirs[i]));}
 for(int s=0;s<S;s++){ll b=INFC;mc=cl;ms=s;
  for(int i=0;i<=m;i++){int out=i?dirs[i-1]:0; if(i==m){ // oldest node: arrival not known; virtual start to the left of the outgoing edge
     if(!deadA[cl][s][nd[i].x+BX][nd[i].y+BX])for(int w=1;w<=2;w++)b=min(b,cstart(cl,s,nd[i],out+w,0,MODE==1)); continue;}
    int e=dirs[i]; N x=nd[i]; if(!deadA[cl][s][x.x+BX][x.y+BX])for(int w=1;w<=2;w++){int d=e+w;if(d<=out)continue;bool pay=false;if(MODE==1&&w==2){if(tips.count(mv(x,d)))continue;pay=(i+1>=m);}b=min(b,cstart(cl,s,x,d,0,pay));}
    if(e==out+1){N z=mv(x,e),z1=mv(z,e);if(!Cs.count(z1)&&!deadA[cl][s][z.x+BX][z.y+BX])b=min(b,cstart(cl,s,z,e,2,false));}}
  if(cl<3){int e=s/3,cc=cl+e;if(cc<=2)for(auto&a:SHST[cc][s%3])b=min(b,cstart(cl,s,N{a.x+e,a.y},a.d,0,MODE==1));}
  if(b>=INFC)return false; if(MODE==0)b+=E; sum+=PN[K][s]*(LL)(b-V);}
 LL rhs=QN[K]*(LL)(hh(K,t,n,k)-1000*EDG[K]); if(sum>rhs)return false; if(rec){pics++;double r=(double)(sum-rhs)/(double)QN[K]/1000;if(r>worst){worst=r;wtxt=show(K,t,n);}} return true;}
void back(N p,int cu,int len,int young,int n,int t){ // young: 1 if the oldest known ray ends (younger end) at a right corner, 0 left, -1 it contains the front
 if(stop)return; maxdep=max(maxdep,(int)dirs.size()); static int DMX=getenv("DEP")?atoi(getenv("DEP")):60; if((int)dirs.size()>DMX){stop=true;viol++;return;} if(dirs.size()>=4&&!reach(p)){pocket++;return;}
 for(int turn:{0,1,-1,-2}){int d=cu+turn;N q=mv(p,d+3),x=mv(p,d);if(max(abs(q.x),abs(q.y))>CBOX){stop=true;viol++;return;} if(F.last&&d<g-1)continue; if(Cs.count(q)||blockF(q))continue; if(LONG&&inB(q))continue;
  if(turn){if(Cs.count(x)||blockF(x))continue;if(turn==1){int tot=young==-1?((F.last&&F.l.empty())?99:len+F.k+1):(young==1?len:99);if(tot<2)continue;}}
  if(LONG&&!isnear(q)){stop=true;viol++;farhit=true;return;}
  int nn=n,tt=t;if(t<0){if(!turn)nn=min(n+1,3);else tt=turn==1?1:0;} bool det=tt>=0||nn>=3; dirs.push_back(d);Cs.insert(q);if(turn)Cs.insert(x);
  bool ok=det; if(det){for(int ty=0;ty<2&&ok;ty++)if(tt<0||tt==ty||nn>=3)ok=satisfied(ty,nn,false); if(ok)for(int ty=0;ty<2;ty++)if(tt<0||tt==ty||nn>=3)satisfied(ty,nn,true);}
  if(!ok)back(q,d,turn?1:len+1,turn?(turn==1?1:0):young,nn,tt);
  dirs.pop_back();Cs.erase(q);if(turn)Cs.erase(x); if(stop)return;}}
vector<Pl> refd; ll nb=0,nr=0,nl=0; int KM=11,LM=12,L1=7; vector<string> badp;
ll nvac=0; bool plan(){if(!build()){if(LONG)nvac++;return true;}memset(fnA,0,sizeof fnA);for(auto&p:Fs)if(in(p))fnA[p.x+BX][p.y+BX]=1;for(auto&a:ME)for(auto&b:a)b.m.clear();SC.clear();stop=false;dirs.clear();Cs.clear();Cs.insert({0,0});if(LONG){sA=LA==0?N{0,0}:Fl[LA].second;LL0=LA==0?F.k+1:F.l[LA-1];} ll v=viol;back({0,0},0,0,-1,0,-1);return viol==v;}
void tree(Pl f,int dep){if(!badp.empty()&&getenv("FIRST"))return;F=f;nb++;auto sv=make_tuple(pics,viol,worst,wtxt);if(plan()){nl++;return;}if(f.last||dep>9){string s="k"+to_string(f.k);for(int a:f.l)s+=" "+to_string(a);badp.push_back(s+(f.last?" last":" deep"));return;}tie(pics,viol,worst,wtxt)=sv;nr++;refd.push_back(f);for(int L=L1;L<=L1+1;L++){Pl h=f;h.last=true;h.l.push_back(L);tree(h,dep);}for(int L=2;L<=LM;L++){Pl h=f;h.l.push_back(L);tree(h,dep+1);}}
string nm(const Pl&f){string s="k"+to_string(f.k);for(int a:f.l)s+=" "+to_string(a);return s+(f.last?" last":"");}
ll lb=0,l1b=0; vector<string> lbad; int deepL=0;
bool one(Pl f){F=f;auto sv=make_tuple(pics,viol,worst,wtxt);bool ok=plan();deepL=max(deepL,maxdep);if(!ok)tie(pics,viol,worst,wtxt)=sv;return ok;}
void longray(const Pl*b,int L,bool last){ // beginning b (0 = none) and behind it a ray of L edges
 Pl f;if(b){f=*b;f.last=last;f.l.push_back(L);LA=b->l.size()+1;}else{f.k=L-1;f.l.clear();f.last=last;LA=0;} lb++; if(one(f))return; if(last){lbad.push_back(nm(f)+(farhit?" leaves the near zone":""));return;}
 l1b++;for(int m=2;m<=7;m++){Pl h=f;h.l.push_back(m);farhit=false;if(!one(h))lbad.push_back(nm(h)+(farhit?" leaves the near zone":""));} for(int m=7;m<=8;m++){Pl h=f;h.last=true;h.l.push_back(m);farhit=false;if(!one(h))lbad.push_back(nm(h)+(farhit?" leaves the near zone":""));}}
int main(int c,char**v){ifstream in0(v[1]);string s;while(getline(in0,s))if(s[0]=='W'){for(char&ch:s)if(ch=='|'||ch=='W')ch=' ';stringstream z(s);for(int i=0;i<96;i++)z>>W[i];}
 for(int i=0;i<4;i++)f[i]=llround(atof(v[2+i])*10000);MODE=atoi(v[6]);if(c>7)KM=atoi(v[7]);if(c>8)LM=atoi(v[8]);if(c>9)L1=atoi(v[9]);tab();probs();zones();for(int a=0;a<4;a++)for(int b=0;b<6;b++)for(auto&p:DZ[a][b])deadA[a][b][p.x+BX][p.y+BX]=1;
 printf("E %lld R0(1..3) %lld %lld %lld R1(2,3) %lld %lld\n",E,R[0][1],R[0][2],R[0][3],R[1][2],R[1][3]);
 for(int L=6;L<40;L++)for(int t=0;t<2;t++)if(R[t][L+2]-R[t][L]!=hh(2,0,3,9)){printf("not periodic at L=%d t=%d\n",L,t);}
 if(c>7&&!strcmp(v[7],"long")){int L0=atoi(v[8]),LX=atoi(v[9]);XS=atoi(v[10]);YS=atoi(v[11]);KM=atoi(v[12]);LM=atoi(v[13]);L1=7;hats();
  {int e=min(KM+1,LM);string why;if(L0>e+1)why+=" rays of "+to_string(e+1)+" to "+to_string(L0-1)+" edges are in neither list;";if(LX>L1+2)why+=" last rays of "+to_string(L1+2)+" to "+to_string(LX-1)+" edges are in neither list;";if(L0<7||LX<7)why+=" a long ray needs 7 edges;";if(XS<7||YS>4)why+=" the strip is larger than that of the lemma on channels;";if(why.size()){printf("RESULT s8 long mode REFUSED, NOT COMPLETE:%s nothing was run\n",why.c_str());return 3;}}
  for(int k=0;k<=KM;k++)tree({k,{},false},0);for(int k=L1;k<=L1+1;k++)tree({k,{},true},0); printf("ordinary tree k<=%d l<=%d: beginnings %lld, refined %zu, violated plans %zu\n",KM,LM,nb,refd.size(),badp.size());
  // the strip must not contain dead nodes or nodes of F before the long ray, and sigma of the dead nodes must be < XS
  int smax=-99; for(size_t q=0;q<=refd.size();q++){Pl f;if(q<refd.size()){f=refd[q];f.l.push_back(L0);LA=refd[q].l.size()+1;}else{f.k=L0-1;f.last=false;LA=0;}F=f;if(!build()){continue;}sA=LA==0?N{0,0}:Fl[LA].second;for(int cl=0;cl<4;cl++)for(int s=0;s<6;s++)for(auto&p:DZ[cl][s]){N z=rel(p);smax=max(smax,z.x+z.y);} N p{0,0};int d=0;for(int i=0;i<LA;i++){int m=i==0?f.k+1:f.l[i-1];for(int a=0;a<m;a++){N z=rel(p);smax=max(smax,z.x+z.y);p=mv(p,d);}d--;}}
  LONG=true;pics=viol=0;worst=-1e30;maxdep=0; vector<Pl> B=refd; for(int L=L0;L<=L0+1;L++){longray(0,L,false);for(auto&b:B)longray(&b,L,false);} for(int L=LX;L<=LX+1;L++){longray(0,L,true);for(auto&b:B)longray(&b,L,true);}
  printf("largest sigma of a dead node or of a node of F before the long ray: %d (must be < %d)\n",smax,XS); for(size_t i=0;i<lbad.size()&&i<12;i++)printf("  not decided: %s\n",lbad[i].c_str());
  printf("RESULT s8 long mode %d losses %d %d %d | %d: rays >= %d, last rays >= %d, strip sigma >= %d, heights 1..%d: beginnings %zu, with a long ray %lld, refined by the next ray %lld, pictures %lld, NOT decided %zu, depth %d, worst %.6f at %s | largest s of a dead or earlier node %d | %s\n",MODE,f[0],f[1],f[2],f[3],L0,LX,XS,YS,B.size()+1,lb,l1b,pics,lbad.size(),maxdep,worst,wtxt.c_str(),smax,smax<XS&&lbad.empty()&&badp.empty()&&!nvac?"COMPLETE: rays of every length":"NOT COMPLETE");return 0;}
 for(int k=0;k<=KM;k++)tree({k,{},false},0);for(int k=L1;k<=L1+1;k++)tree({k,{},true},0);
 printf("RESULT s8 mode %d losses %d %d %d | %d k<=%d l<=%d last %d,%d: beginnings %lld refined %lld leaves %lld pictures %lld VIOLATED plans %zu (%s) pockets %lld not simple %lld depth %d worst %.6f at %s\n",MODE,f[0],f[1],f[2],f[3],KM,LM,L1,L1+1,nb,nr,nl,pics,badp.size(),badp.empty()?"":badp[0].c_str(),pocket,nsimple,maxdep,worst,wtxt.c_str());}
