// lr3.cpp : check of condition (8.1) for all pictures with rays of every length, written by a reader (30 Dec 2026) from the text of Sections 6 to 8 and Appendix A, after reading w5.cpp and s8.cpp; own tables, own dead nodes (from the half-planes of Lemma 6.1), own search.
// Exact: costs are 64-bit integers (1/1000), sums 128-bit. "COMPLETE" is printed only if no picture is violated or undecided, every length is in the tree or in the long list (coverage test), and the strip and the largest s are those of the lemmas.
// lr3 tree WEIGHTS f0 f1 f2 fS APP         tree k<=9, l<=10, last rays from 7 (a first ray that is the last one from 8), then the long rays (11, 12; last 9, 10) behind {} and all refined beginnings. APP 0: allowance E for every start; 1: Appendix A
// lr3 direct WEIGHTS f0 f1 f2 fS APP LO HI  the same beginnings with REAL rays LO..HI behind them, channels admitted: a test without the lemmas on channels and long rays
// controls (env): STRIP=0 no strip; SKIP=n forget the n-th refined beginning; SHIFT=1 dead nodes shifted; NOHAT=1 no largest value over the lengths
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <cmath>
#include <cstring>
#include <climits>
#include <vector>
#include <array>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <algorithm>
#include <functional>
#include <fstream>
#include <sstream>
#include <iostream>
using namespace std; typedef long long ll; typedef __int128 big;
const int UX[6]={1,0,-1,-1,0,1},UY[6]={0,1,1,0,-1,-1}; const ll INF=4e15; const int R=44,W=2*R+1,ND=30;
int md(int d){return ((d%6)+6)%6;} struct P{int x,y;bool operator==(const P&o)const{return x==o.x&&y==o.y;}bool operator<(const P&o)const{return tie(x,y)<tie(o.x,o.y);}};
P st(P p,int d,int n=1){d=md(d);return {p.x+n*UX[d],p.y+n*UY[d]};} int ix(P p){return (p.x+R)*W+p.y+R;} bool inb(P p){return abs(p.x)<R&&abs(p.y)<R;}
int height(int d,P a,P q){d=md(d);return UX[d]*(q.y-a.y)-UY[d]*(q.x-a.x);}              // lines left of the line of direction d through a
P frame(int d,P a,P q){return {-height(d+1,a,q),height(d,a,q)};}                          // q-a = x u_d + y u_(d+1)
// ---- weights and costs
ll H[4][2][4][3]; int f4[4]; int APP=0; int cap3(int n){return min(n,3);} int kk(int k){return min(k,4)/2;}
ll runc(int t,int n,int r){int tot=r+1,done=0;ll c=0;if(n==0){int m=tot-1;c=H[m&1][t][0][kk(r-1)];done=m&1?2:1;}else if(tot&1){if(n<2)return INF;c=H[3][t][cap3(n)][kk(r-1)];done=1;}while(done<tot){c+=H[2][t][cap3(n+done)][kk(r-done-1)];done+=2;}return c;}
ll lastc(int t,int n,int r){ll c=0;int done=0;if(n==0){c=H[0][t][0][2];done=1;}while(r-done>=2){c+=H[2][t][cap3(n+done)][2];done+=2;}if(r-done==1)c+=H[2][t][cap3(n+done)][2]/2;return c;}
const int T=70; ll C[3][T],I[3][T],EF=0,EA[T],EB[T],ETA,hC[4][T],hI[4][T]; // 0 left, 1 right, 2 tip
void tables(){ETA=H[2][0][3][2]/2;assert(H[2][0][3][2]%2==0);for(int r=1;r<T;r++){for(int t=0;t<2;t++){C[t][r]=runc(t,0,r);I[t][r]=lastc(t,0,r);}C[2][r]=I[2][r]=0;for(int t=0;t<2;t++)for(int n=2;n<4;n++){C[2][r]=max(C[2][r],runc(t,n,r));I[2][r]=max(I[2][r],lastc(t,n,r));}}
 for(int L=2;L<34;L++)for(int i=1;i<L;i++)for(int m=2;m<34;m++)EF=max({EF,C[0][L-i]+C[1][m+i]-C[0][L]-C[1][m],C[0][L-i]+I[1][m+i]-C[0][L]-I[1][m]});
 for(int L=1;L<34;L++){ll e=0;for(int m=2;m<34;m++){for(int i=1;i<L;i++)e=max({e,C[0][L-i]+C[1][m+i]-C[0][L]-C[1][m],C[0][L-i]+I[1][m+i]-C[0][L]-I[1][m]});e=max({e,C[0][m+L]-C[0][L]-C[1][m],I[0][m+L]-C[0][L]-I[1][m]});}EA[L]=e;e=0;for(int l=1;l<L;l++)e=max(e,I[0][l]-I[0][L]);EB[L]=e;}
 for(int q=0;q<4;q++)for(int L=1;L<27;L++){hC[q][L]=hI[q][L]=-INF;for(int i=0;L+2*i<34;i++){int m=L+2*i;ll a=q<3?C[q][m]:C[0][m]+EA[m],b=q<3?I[q][m]:I[0][m]+EB[m];if(getenv("NOHAT")&&i)break;hC[q][L]=max(hC[q][L],a-2*i*ETA);hI[q][L]=max(hI[q][L],b-2*i*ETA);}}
 int per=0;for(int r=1;r<T-2;r++)for(int t=0;t<3;t++)if(C[t][r+2]-C[t][r]!=2*ETA||I[t][r+2]-I[t][r]!=2*ETA)per=max(per,r+1);for(int t=0;t<2;t++)for(int n=1;n<4;n++)for(int r=1;r<T-2;r++){if(runc(t,n,r)<INF&&runc(t,n,r+2)-runc(t,n,r)!=2*ETA)per=max(per,r+1);if(lastc(t,n,r+2)-lastc(t,n,r)!=2*ETA)per=max(per,r+1);}
 printf("eta %.3f E %.3f, all cost tables (new rays, last rays, every class of a first ray) have period 2 from length %d\n",ETA/1000.,EF/1000.,per);}
vector<int> los[4]; big pr[4][6],qq[4]; void probs(){los[0]={f4[0],f4[1],f4[2]};los[1]=los[0];for(int i=0;i<3;i++)los[1].push_back(f4[3]);los[2].assign(6,f4[3]);los[3].assign(3,f4[3]);for(int K=0;K<4;K++){int s=los[K].size();for(int i=0;i<s;i++){pr[K][i]=1;for(int a=0;a<s;a++)pr[K][i]*=a<i?10000-los[K][a]:a==i?los[K][a]:10000;}qq[K]=1;for(int a=0;a<s;a++)qq[K]*=10000-los[K][a];}}
// ---- dead nodes from the half-planes of Lemma 6.1 (iii); shield (iv): freed nodes = left of the older line, behind (list compared with zones5.h by chk)
bool dead[4][6][W*W]; vector<array<int,3>> shs[4][6]; const int ED[4]={1,2,2,1};
void zones(){int A[3]={-3,-2,-2},B[3]={3,3,4};int sh=getenv("SHIFT")?1:0;for(int c=0;c<4;c++)for(int i=0;i<6;i++){int e=i/3,j=i%3,m=c==3?3:min(3,c+e);int cnt=0;for(int x=-6;x<=6;x++)for(int y=-6;y<=6;y++){if(x<=A[j]||x+y<=A[j]||y>=3||y<=-3||x+y>=B[j]||x>=B[j])continue;
  bool freed=false;if(m==0)freed=j==0?(x<0):(x==-1);if(m==1&&j==0)freed=x==-2; if(freed)continue;cnt++;dead[c][i][ix({x+e+sh,y})]=true;}
  static const int want[4][3]={{12,11,16},{16,14,19},{19,14,19},{19,14,19}};if(cnt!=want[m][j]){printf("zone %d %d has %d nodes\n",m,j,cnt);exit(1);}
  if(m==0||m==1||(m==2&&j==0))for(int d=2;d<=3;d++)shs[c][i].push_back({-m+e,0,d});}}
// ---- the plan ahead
struct Plan{vector<int> l;bool last;}; Plan F; vector<P> corner; P endp; int g; bool onF[W*W],tipF[W*W]; vector<P> Fn; bool Fok; ll restc;
bool LONG=false; int LA,LL; int XS=7,YS=4; P org; P rel(P p){return frame(-LA,org,p);} bool near(P p){P r=rel(p);return r.x<LL&&r.x+r.y<LL;} bool strip(P p){P r=rel(p);int s=r.x+r.y;return r.y>=1&&r.y<=YS&&s>=XS&&s<=LL;}
void build(){memset(onF,0,sizeof onF);memset(tipF,0,sizeof tipF);corner.assign(1,{0,0});Fn.assign(1,{0,0});Fok=true;restc=0;P p{0,0};set<P> S{p};vector<P> tp;int J=F.l.size();for(int a=0;a<J;a++){for(int i=0;i<F.l[a];i++){p=st(p,-a);Fok&=S.insert(p).second;Fn.push_back(p);}corner.push_back(p);if(!(F.last&&a==J-1))tp.push_back(st(p,-a));if(a)restc+=F.last&&a==J-1?I[1][F.l[a]]:C[1][F.l[a]];}
 endp=p;g=-(J-1);if(F.last)for(int i=1;i<=25;i++){P q=st(p,g,i);Fok&=S.insert(q).second;} else for(int i=1;i<=2;i++){P q=st(p,g-1,i);Fok&=S.insert(q).second;} for(P q:tp){if(S.count(q))Fok=false;if(inb(q))tipF[ix(q)]=true;}for(P q:S)if(inb(q))onF[ix(q)]=true;}
// ---- cheapest continuation: memo over (class, step, node, direction)
struct Ent{int stamp;int L;ll v;}; static Ent *TB[4][6]; int stampv=0; int cc,ci; const int DMAX=17; Ent&ent(P p,int d){return TB[cc][ci][ix(p)*24+(d-g)];}
pair<ll,int> ray(P p,int d,int kind,bool pay); ll rest(P p,int d){if(d<g||!inb(p))return INF;Ent&e=ent(p,d);if(e.stamp==stampv)return e.v;auto r=ray(p,d,1,false);Ent&e2=ent(p,d);e2.stamp=stampv;e2.v=r.first;e2.L=r.second;return r.first;}
pair<ll,int> ray(P p,int d,int kind,bool pay){pair<ll,int> b{INF,0};if(d<g||d-g>=24)return b;if(LONG&&kind!=1&&d<-LA)return b;if(d<=0&&height(d,corner[-d],p)<0)return b;P q=p;for(int L=1;L<=24;L++){q=st(q,d);P t=st(q,d);if(!inb(t)||max(abs(q.x),abs(q.y))>34)break;if(dead[cc][ci][ix(q)])break;if(d>0&&onF[ix(q)])break;if(LONG&&d>-LA&&!near(q))break;
  bool longr=LONG&&d==-LA; if(F.last&&d==g){int h=height(g+1,endp,q);if(h<0)break;if(h==0){ll c=longr?hI[pay?3:kind][L]:I[kind][L]+(pay?EB[L]:0);if(c<b.first)b={c,L};break;}continue;}
  if(!F.last&&d==g&&!(q==endp))continue; if(kind==1&&L<2)continue; if(dead[cc][ci][ix(t)])continue; ll c=longr?hC[pay?3:kind][L]:C[kind][L]+(pay?EA[L]:0); if(c>=b.first)continue; ll r=(!F.last&&d==g)?0:rest(q,d-1); if(r<INF&&c+r<b.first)b={c+r,L};} return b;}
ll nons=0; ll startc(int c,int i,P p,int d,int kind,bool pay){cc=c;ci=i;if(!inb(p)||(LONG&&!near(p)))return INF;auto r=ray(p,d,kind,pay);if(r.first>=INF)return INF;set<P> S{p};vector<P> tp;P x=p;int L=r.second,dd=d;while(true){for(int a=0;a<L;a++){x=st(x,dd);if(!S.insert(x).second){nons++;return INF;}}if(dd==g){if(F.last)for(int a=1;a<30;a++)if(S.count(st(x,dd,a))){nons++;return INF;}if(!F.last)tp.push_back(st(x,dd));break;}tp.push_back(st(x,dd));dd--;L=ent(x,dd).L;}for(P t:tp)if(S.count(t)){nons++;return INF;}return r.first;}
map<array<int,7>,ll> sc; ll S1(int c,int i,P p,int d,int kind,bool pay){array<int,7> k{c,i,p.x,p.y,d,kind,pay};auto it=sc.find(k);if(it!=sc.end())return it->second;return sc[k]=startc(c,i,p,d,kind,pay);}
// ---- chain
vector<int> ar; vector<P> nd; struct Occ{unsigned char a[W*W];void clear(){memset(a,0,sizeof a);}void insert(P p){a[ix(p)]=1;}void erase(P p){a[ix(p)]=0;}int count(P p){return a[ix(p)];}} occ; ll pics=0; double worst=-1e30; string wtx; bool bad,leaves; int deep=0; ll pocket=0,vac=0;
string nm(){string s="(";for(size_t i=0;i<F.l.size();i++)s+=(i?",":"")+to_string(i?F.l[i]:F.l[i]-1);return s+(F.last?" last)":")");}
bool block(P q){return inb(q)&&(onF[ix(q)]||tipF[ix(q)])&&(!LONG||near(q));}
bool decide(int t,int n,bool rec){bool lr=F.last&&F.l.size()==1;int k=F.l[0]-1;int K;if(lr)K=n==0?0:2;else if(n==0)K=k%2==0?1:0;else if(k%2==0)K=2;else{if(n==1)return true;K=3;}int kx=lr?2:kk(k);
 ll V=(lr?lastc(t,n,k+1):runc(t,n,k+1))+restc;int cl=(t==1&&n<=2)?n:3;int m=ar.size();set<P> tips;for(int i=0;i<m;i++)if(ar[i]==(i?ar[i-1]:0)+1)tips.insert(st(nd[i],ar[i])); big sum=0;
 for(int i=0;i<(int)los[K].size();i++){ll b=INF;auto dd=[&](P p){return !inb(p)||dead[cl][i][ix(p)];};
  for(int a=0;a<=m;a++){int out=a?ar[a-1]:0;P p=nd[a];if(a==m){if(!dd(p))for(int w=1;w<=2;w++)b=min(b,S1(cl,i,p,out+w,0,APP));break;}int e=ar[a];if(!dd(p))for(int w=1;w<=2;w++)if(e+w>out){bool pay=false;if(APP&&w==2){if(tips.count(st(p,e+2)))continue;pay=a+1==m;}b=min(b,S1(cl,i,p,e+w,0,pay));}
   if(e==out+1){P z=st(p,e);if(!occ.count(st(z,e))&&!dd(z))b=min(b,S1(cl,i,z,e,2,false));}}
  for(auto&s:shs[cl][i])b=min(b,S1(cl,i,P{s[0],s[1]},s[2],0,APP)); if(b>=INF)return false; sum+=pr[K][i]*(big)(b+(APP?0:EF)-V);}
 big rhs=qq[K]*(big)(H[K][t][cap3(n)][kx]-1000*ED[K]);if(sum>rhs)return false;if(rec){pics++;double r=(double)(sum-rhs)/(double)qq[K]/1000;if(r>worst){worst=r;wtx=nm()+" K"+to_string(K)+" t"+to_string(t)+" n"+to_string(n)+" chain";for(int d:ar)wtx+=" "+to_string(d);}}return true;}
bool open_(P p){static int seen[W*W],s=0;static P q[W*W];s++;int h=0;q[h++]=p;seen[ix(p)]=s;while(h){P a=q[--h];if(max(abs(a.x),abs(a.y))>=38||(LONG&&!near(a)))return true;for(int d=0;d<6;d++){P b=st(a,d);if(seen[ix(b)]==s)continue;seen[ix(b)]=s;if(occ.count(b)||block(b))continue;q[h++]=b;}}return false;}
void back(int cu,int len,int young,int n,int t){if(bad)return;deep=max(deep,(int)ar.size());if(ar.size()>70){bad=true;return;}if(ar.size()>=3&&!open_(nd.back())){pocket++;return;}P p=nd.back();
 for(int tn:{0,1,-1,-2}){int d=cu+tn;P q=st(p,d+3),x=st(p,d);if(F.last&&d<g-1)continue;if(occ.count(q)||block(q))continue;if(LONG&&strip(q))continue;if(tn&&(occ.count(x)||block(x)))continue;if(tn==1){int two=young==2?(F.last&&F.l.size()==1?9:len+F.l[0]):young==1?len:9;if(two<2)continue;}
  if((LONG&&!near(q))||max(abs(q.x),abs(q.y))>32){bad=true;leaves=true;return;} int n2=n,t2=t;if(t<0){if(tn==0)n2=min(n+1,3);else t2=tn==1;} ar.push_back(d);nd.push_back(q);occ.insert(q);if(tn)occ.insert(x);
  bool ok=t2>=0||n2==3;if(ok)for(int ty=0;ty<2&&ok;ty++)if(t2<0||n2==3||t2==ty)ok=decide(ty,n2,false);if(ok)for(int ty=0;ty<2;ty++)if(t2<0||n2==3||t2==ty)decide(ty,n2,true);
  if(!ok)back(d,tn?1:len+1,tn==0?young:tn==1?1:0,n2,t2); ar.pop_back();nd.pop_back();occ.erase(q);if(tn)occ.erase(x);if(bad)return;}}
bool holds(const Plan&f){F=f;build();if(!Fok){vac++;return true;}stampv++;sc.clear();ar.clear();nd.assign(1,{0,0});occ.clear();occ.insert({0,0});bad=leaves=false;if(LONG){org=corner[LA];LL=F.l[LA];}auto k=make_tuple(pics,worst,wtx);back(0,0,2,0,-1);if(bad)tie(pics,worst,wtx)=k;return !bad;}
ll MIS=0; vector<Plan> refd; vector<string> fail; ll nb=0; void tree(Plan f){nb++;if(holds(f))return;if(f.last||f.l.size()>9){F=f;fail.push_back(nm());return;}refd.push_back(f);for(int L=7;L<=8;L++){Plan h=f;h.last=true;h.l.push_back(L);tree(h);}for(int L=2;L<=10;L++){Plan h=f;h.l.push_back(L);tree(h);}}
int main(int c,char**v){string mode=v[1];ifstream in(v[2]);string s,w;while(getline(in,s))if(s[0]=='W')w=s;for(char&h:w)if(h=='W'||h=='|')h=' ';stringstream z(w);for(int K=0;K<4;K++)for(int t=0;t<2;t++)for(int n=0;n<4;n++)for(int k=0;k<3;k++)z>>H[K][t][n][k];for(int i=0;i<4;i++)f4[i]=llround(atof(v[3+i])*10000);APP=atoi(v[7]);
 for(int a=0;a<4;a++)for(int b=0;b<6;b++)TB[a][b]=(Ent*)calloc(W*W*24,sizeof(Ent)); tables();probs();zones();if(getenv("STRIP"))YS=atoi(getenv("STRIP"));
 for(int k=0;k<=9;k++)tree({{k+1},false});for(int k=7;k<=8;k++)tree({{k+1},true}); printf("TREE beginnings %lld, refined %zu, pictures %lld, violated plans %zu, not simple F %lld, depth %d, worst %.6f at %s\n",nb,refd.size(),pics,fail.size(),vac,deep,worst,wtx.c_str());
 // the list as printed in the paper, built by formula
 set<vector<int>> want,got;for(int k=0;k<=9;k++)want.insert({k});for(int l=2;l<=10;l++){want.insert({0,l});want.insert({1,l});want.insert({2,l});want.insert({0,2,l});want.insert({0,3,l});}want.insert({0,2,2,2});want.insert({0,2,2,2,2});for(auto&f:refd){auto a=f.l;a[0]--;got.insert(a);}printf("printed list %zu, my refined list %zu, equal %d\n",want.size(),got.size(),want==got); if(want!=got){for(auto&a:want)if(!got.count(a)){printf(" only printed:");for(int x:a)printf(" %d",x);puts("");}for(auto&a:got)if(!want.count(a)){printf(" only mine:");for(int x:a)printf(" %d",x);puts("");}}
 vector<Plan> B;B.push_back({{},false});for(auto&f:refd)B.push_back(f); if(getenv("SKIP"))B.erase(B.begin()+atoi(getenv("SKIP")));
 // coverage: every plan with all rays <= 13 and up to 6 rays, last ray >= 8 (first) / 7, is decided by the tree or has a long ray behind an element of B
 {set<vector<int>> RF(got),BB;for(auto&f:B){auto a=f.l;if(a.size())a[0]--;BB.insert(a);}ll n=0,mis=0;vector<int> l;function<void()> rec=[&](){for(int last=0;last<2;last++)for(int L=last?(l.empty()?8:7):(l.empty()?1:2);L<=13;L++){int e=l.empty()?L-1:L;bool lng=last?L>=9:L>=11;if(lng){n++;if(!BB.count(l)){mis++;if(mis<4){printf("  not covered: long ray behind (");for(int x:l)printf("%d ",x);printf(")\n");}}continue;}l.push_back(e);n++;if(!last&&RF.count(l))rec();/* else decided by the tree: a leaf */l.pop_back();}};rec();printf("coverage: %lld nodes of the full tree looked at, not covered %lld\n",n,mis);MIS=mis;}
 pics=0;worst=-1e30;deep=0;vac=0;int smax=-99;ll cases=0,nx=0,sub=0;vector<string> und; auto cfg=[&](const Plan&b,int L,bool last){Plan f=b;f.l.push_back(L);f.last=last;return f;};
 if(mode=="tree"){LONG=true;for(auto&b:B)for(int last=0;last<2;last++)for(int L=(last?9:11);L<=(last?10:12);L++){Plan f=cfg(b,L,last);LA=b.l.size();cases++;F=f;build();org=corner[LA];for(int a=0;a<4;a++)for(int i=0;i<6;i++)for(int x=-9;x<=9;x++)for(int y=-9;y<=9;y++)if(dead[a][i][ix({x,y})]){P r=rel({x,y});smax=max(smax,r.x+r.y);}P p{0,0};for(int a=0;a<LA;a++)for(int i=0;i<f.l[a];i++){P r=rel(p);smax=max(smax,r.x+r.y);p=st(p,-a);}
   if(holds(f))continue;if(last){F=f;und.push_back(nm()+(leaves?" leaves":""));continue;}nx++;for(int m=2;m<=8;m++)for(int l2=0;l2<2;l2++){if(l2?m<7:m>7)continue;Plan h=cfg(f,m,l2);sub++;if(!holds(h))und.push_back(nm()+(leaves?" leaves":""));}}
  printf("RESULT lr3 long: losses %d %d %d | %d app %d strip s>=%d y<=%d: cases %lld, by the next ray %lld (%lld), pictures %lld, NOT decided %zu, not simple F %lld, largest s %d, depth %d, worst %.6f at %s | %s\n",f4[0],f4[1],f4[2],f4[3],APP,XS,YS,cases,nx,sub,pics,und.size(),vac,smax,deep,worst,wtx.c_str(),und.empty()&&!vac&&!MIS&&fail.empty()&&XS>=7&&YS<=4&&smax<XS?"COMPLETE: rays of every length":"NOT COMPLETE");}
 else{int lo=atoi(v[8]),hi=atoi(v[9]);refd.clear();fail.clear();nb=0;for(auto&b:B)for(int last=0;last<2;last++)for(int L=lo;L<=hi;L++)tree(cfg(b,L,last));printf("RESULT lr3 direct: losses %d %d %d | %d app %d real rays %d..%d behind %zu beginnings: plans %lld, refined %zu, pictures %lld, violated %zu, depth %d, worst %.6f at %s\n",f4[0],f4[1],f4[2],f4[3],APP,lo,hi,B.size(),nb,refd.size(),pics,fail.size(),deep,worst,wtx.c_str());for(size_t i=0;i<fail.size()&&i<8;i++)printf("  %s\n",fail[i].c_str());}
 for(size_t i=0;i<und.size()&&i<40;i++)printf("  not decided: %s\n",und[i].c_str());}
