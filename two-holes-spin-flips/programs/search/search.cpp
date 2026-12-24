// Search program: finds u, G and e by iteration in double precision and writes a certificate. The proof does not use it: the certificates are checked by chain1/rows.cpp and chain2/rows.py.
// usage: search n wf J lam0 kappa outfile [iterations]   (the certificates were made with n=6 wf=4 kappa=0.76, 400 iterations at most)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <cstdint>
#include <cstring>
#include <algorithm>
#include <unordered_map>
#include <map>
#include <set>
#include <array>
#include <sys/resource.h>
using namespace std;
const int W=35,H=17,NW=20,BM=80,B1=10,BF=12;
struct C{uint64_t w[NW];bool operator==(const C&o)const{return !memcmp(w,o.w,sizeof w);}bool operator<(const C&o)const{return memcmp(w,o.w,sizeof w)<0;}};
struct HH{size_t operator()(const C&c)const{uint64_t h=1469598103934665603ull;for(int i=0;i<NW;i++){h^=c.w[i];h*=0xff51afd7ed558ccdull;h^=h>>32;}return h;}};
inline int id(int x,int y){return (y+H)*W+x+H;}inline int X(int i){return i%W-H;}inline int Y(int i){return i/W-H;}const int O=H*W+H;
inline bool get(const C&c,int i){return c.w[i>>6]>>(i&63)&1;}inline void tog(C&c,int i){c.w[i>>6]^=1ull<<(i&63);}
const int dx[4]={1,0,-1,0},dy[4]={0,1,0,-1},st[4]={1,W,-1,-W},dg[4]={W+1,W-1,-W-1,-W+1};
void die(const char*s){puts(s);exit(1);}
vector<int> sites(const C&c){vector<int> r;for(int k=0;k<NW;k++){uint64_t m=c.w[k];while(m){int i=k*64+__builtin_ctzll(m);if(max(abs(X(i)),abs(Y(i)))>H-2)die("window");r.push_back(i);m&=m-1;}}return r;}
C shift(const C&c,int sx,int sy){C r;memset(&r,0,sizeof r);for(int i:sites(c)){int x=X(i)+sx,y=Y(i)+sy;if(abs(x)>H-2||abs(y)>H-2)die("window shift");tog(r,id(x,y));}return r;}
bool HOLE=true; // false: configurations without a hole (far groups)
int bb(const C&c){int b=0;for(int i:sites(c))for(int d=0;d<4;d++){int j=i+st[d];if((!HOLE||j!=O)&&!get(c,j))b++;}return b;}
inline bool nnh(int i){return HOLE&&abs(X(i))+abs(Y(i))==1;}
C hop(const C&c,int d){int e=O+st[d];C z=c;if(get(z,e))tog(z,e);else tog(z,O);return shift(z,-dx[d],-dy[d]);}
int nnf(const C&c){int k=0;for(int d=0;d<4;d++)k+=get(c,O+st[d]);return k;}
// 3x3 block around y not constant (value v at the hole)
bool nc(const C&c,int y,int v){auto g=[&](int i){return HOLE&&i==O?(bool)v:get(c,i);};bool a=g(y);for(int d=0;d<4;d++)if(g(y+st[d])!=a||g(y+dg[d])!=a)return true;return false;}
struct Ev{C c;int t;};// t: 0 hop, 1 hop with a vacuum domino, 2 flip, 3 flip that may change the value given to the hole site
void events(const C&c,vector<Ev>&ev,bool flips){ev.clear();int k=HOLE?nnf(c):0;bool f0=k<=2,f1=k>=2;auto touch=[&](int y,int z){return (f0&&(nc(c,y,0)||nc(c,z,0)))||(f1&&(nc(c,y,1)||nc(c,z,1)));};auto all=[&](int y,int z){return (!f0||(nc(c,y,0)||nc(c,z,0)))&&(!f1||(nc(c,y,1)||nc(c,z,1)));};
 if(HOLE)for(int d=0;d<4;d++){ev.push_back({hop(c,d),0});if(!flips)continue;int y=O+st[d];set<int> S;for(int q=0;q<4;q++){S.insert(O+dg[q]);S.insert(y+st[q]);S.insert(y+dg[q]);}
  set<pair<int,int>> done;for(int p:S)for(int r=0;r<4;r++){int q=p+st[r];if(p==O||q==O||nnh(p)||nnh(q)||get(c,p)!=get(c,q))continue;if(!done.insert(minmax(p,q)).second)continue;if(all(p,q))continue;C z=c;tog(z,p);tog(z,q);ev.push_back({hop(z,d),1});}}
 if(!flips)return;set<int> S;for(int i:sites(c)){S.insert(i);for(int q=0;q<4;q++){S.insert(i+st[q]);S.insert(i+dg[q]);}}if(HOLE)for(int q=0;q<4;q++){S.insert(O+st[q]);if(f1)S.insert(O+dg[q]);}
 set<pair<int,int>> done;for(int y:S)for(int r=0;r<4;r++){int z=y+st[r];if(HOLE&&(y==O||z==O))continue;if(get(c,y)!=get(c,z)||!done.insert(minmax(y,z)).second)continue;if(!(touch(y,z)||nnh(y)||nnh(z)))continue;C o=c;tog(o,y);tog(o,z);ev.push_back({o,(nnh(y)||nnh(z))&&(k==2||nnf(o)==2)?3:2});}}
vector<C> I;unordered_map<C,int,HH> mp;vector<int> bI;struct Row{int b,s,e;};vector<Row> T1,T2;struct En{int i;float w;};vector<En> ent;
// codes: i>=0 u; -1-b G ; -1001-b RH ; -2001-b MF
double lam,J,l2,gd;
void addrow(vector<Row>&T,const vector<Ev>&ev,int b,int xb,const map<int,double>*extra){static map<int,double> m;m.clear();Row r;r.b=b;r.s=ent.size();for(auto&v:ev){int bn=bb(v.c)+xb;double w=v.t==0?1:v.t==1?gd:l2;auto it=xb?mp.end():mp.find(v.c);if(it!=mp.end())m[it->second]+=w;else m[-1-bn]+=w;if(v.t==0)m[-1001-bn]+=1;if(v.t==2)m[-2001-bn]+=l2;if(v.t==3)m[-3001-bn]+=l2;}
 if(extra)for(auto&p:*extra)m[p.first]+=p.second;for(auto&p:m)ent.push_back({p.first,(float)(p.second*(1+1e-6))});r.e=ent.size();T.push_back(r);}
typedef vector<pair<int,int>> Hist;
// least number of broken bonds within distance 5 of the hole for a given pattern on the 12 sites (minimal cut, outer sites free)
int mincut(const C&c){const int R=5;static vector<int> S;static vector<int> ix(W*W,-1);if(S.empty())for(int x=-R;x<=R;x++)for(int y=-R;y<=R;y++)if((x||y)&&abs(x)+abs(y)<=R){ix[id(x,y)]=S.size();S.push_back(id(x,y));}
 int n=S.size();vector<array<int,4>> cap(n);for(int i=0;i<n;i++)for(int d=0;d<4;d++){int j=S[i]+st[d];cap[i][d]=(j!=O&&ix[j]>=0)?1:0;}auto fix=[&](int i){int r=abs(X(S[i]))+abs(Y(S[i]));return r<=2?(get(c,S[i])?1:-1):0;};
 int fl=0;while(true){vector<int> pr(n,-2);vector<int> q;for(int i=0;i<n;i++)if(fix(i)==1){pr[i]=-1;q.push_back(i);}int t=-1;for(size_t h=0;h<q.size()&&t<0;h++){int i=q[h];for(int d=0;d<4;d++)if(cap[i][d]>0){int j=ix[S[i]+st[d]];if(pr[j]!=-2)continue;pr[j]=d;q.push_back(j);if(fix(j)==-1){t=j;break;}}}if(t<0)break;fl++;while(pr[t]>=0){int d=pr[t],i=ix[S[t]-st[d]];cap[i][d]--;cap[t][(d+2)%4]++;t=i;}}return fl;}
int main(int ac,char**av){int n=atoi(av[1]),wf=atoi(av[2]);J=atof(av[3]);lam=atof(av[4]);double ka=atof(av[5]);const char*out=av[6];int iters=ac>7?atoi(av[7]):300;l2=lam*J/2;
 // constants of the vacuum clusters
 double k6=pow(ka,6),Ck=0;for(int q=1;q<=4;q++){double cor[5]={0,0,1,2,4};Ck=max(Ck,2./q*((4-q)/2.*(pow(ka,6-4*q)+k6)+2*cor[q]*k6));}double Cd=(2*pow(ka,2)+14*pow(ka,4)+8*k6)/6;double eta=0,rr=0; // Mbar_dom<=2 lam k6 (1+x), Mbar_r=2 lam k6 rr
 for(int i=0;i<5000;i++){double x=.87*lam*rr;double den=1-lam*Ck*exp(eta);if(den<=0)die("no vacuum expansion");rr=lam*exp(eta)*Cd*(1+x)/den;eta=lam*(Cd*(1+x)+Ck*rr);}if(!(eta<=1))die("no vacuum expansion");
 double Mr=2*lam*k6*rr;gd=lam/6*(1+.87*lam*rr);double etar=lam*Ck*rr;printf("C %.4f eta %.4f gamma_domino %.6f (lam/6=%.6f) Mr %.2e eta_r %.3e\n",Ck,eta,gd,lam/6,Mr,etar);
 C z;memset(&z,0,sizeof z);vector<vector<C>> lev(n+1);lev[0].push_back(z);vector<Ev> ev;
 for(int l=0;l<=n;l++){for(size_t a=0;a<lev[l].size();a++){C c=lev[l][a];if(mp.count(c))continue;mp[c]=I.size();I.push_back(c);bI.push_back(bb(c));if(l+1<=n)for(int d=0;d<4;d++){C o=hop(c,d);if(!mp.count(o))lev[l+1].push_back(o);}if(l+wf<=n&&lam>0){events(c,ev,true);for(auto&v:ev)if(v.t>=2&&!mp.count(v.c))lev[l+wf].push_back(v.c);}}lev[l].clear();}
 int N=I.size();bool fl=lam>0;for(int i=0;i<N;i++){events(I[i],ev,fl);addrow(T1,ev,bI[i],0,0);}
 // far domino: flips that touch it
 map<int,int> domH;{HOLE=false;C d=z;tog(d,id(0,0));tog(d,id(1,0));events(d,ev,true);for(auto&v:ev){int b=bb(v.c);if(b>0)domH[b-6]++;}HOLE=true;}
 unordered_map<C,char,HH> seen;auto t2=[&](const C&c){if(mp.count(c)||seen.count(c))return;seen[c]=1;events(c,ev,fl);addrow(T2,ev,bb(c),0,0);};
 for(int i=0;i<N;i++){C c=I[i];for(int d=0;d<4;d++)t2(hop(c,d));if(!fl)continue;vector<int> s=sites(c);s.push_back(O);set<pair<int,int>> done;for(int a:s)for(int x=-4;x<=4;x++)for(int y=-4;y<=4;y++)if(abs(x)+abs(y)<=4){int px=X(a)+x,py=Y(a)+y;if(max(abs(px),abs(py))>H-4)die("window T2");int p=id(px,py);if(p==O)continue;for(int d=0;d<4;d++){int q=p+st[d];if(q==O||get(c,p)!=get(c,q)||!done.insert(minmax(p,q)).second)continue;C o=c;tog(o,p);tog(o,q);t2(o);}}
  events(c,ev,fl);map<int,double> ex;ex[i]=l2;ex[-2001-bI[i]]+=l2;for(auto&p:domH){ex[-1-(bI[i]+6+p.first)]+=l2*p.second;ex[-2001-(bI[i]+6+p.first)]+=l2*p.second;}addrow(T2,ev,bI[i]+6,6,&ex);}
 seen.clear();unordered_map<C,char,HH>().swap(seen);
 // polyominoes with at most 9 cells containing the origin as lexicographically first cell
 vector<vector<vector<int>>> pol(10);{set<vector<int>> cur;cur.insert({O});for(int k=1;k<=9;k++){for(auto&v:cur)pol[k].push_back(v);if(k==9)break;set<vector<int>> nx;for(auto&v:cur)for(int i:v)for(int d=0;d<4;d++){int j=i+st[d];if(j<O||find(v.begin(),v.end(),j)!=v.end())continue;vector<int> w=v;w.push_back(j);sort(w.begin(),w.end());nx.insert(w);}cur=nx;}}
 // (cells with smaller index than the first are excluded, so every fixed polyomino occurs once)
 printf("polyominoes 7,8,9: %zu %zu %zu\n",pol[7].size(),pol[8].size(),pol[9].size());
 auto mk=[&](const vector<int>&v,int sh){C c=z;for(int i:v){int x=X(i)+X(sh),y=Y(i)+Y(sh);if(max(abs(x),abs(y))>H-2)die("window mk");tog(c,id(x,y));}return c;};
 auto per=[&](const vector<int>&v){int p=0;for(int i:v)for(int d=0;d<4;d++)if(find(v.begin(),v.end(),i+st[d])==v.end())p++;return p;};
 vector<vector<vector<int>>> cl(BF+1);for(int k=1;k<=9;k++)for(auto&v:pol[k]){int p=per(v);if(p<=BF)cl[p].push_back(v);}
 for(int p=4;p<=BF;p+=2)printf("clusters perimeter %d: %zu\n",p,cl[p].size());
 set<pair<int,Hist>> farH;auto dist=[&](const vector<int>&a,const vector<int>&b){int m=99;for(int i:a)for(int j:b)m=min(m,abs(X(i)-X(j))+abs(Y(i)-Y(j)));return m;};
 auto hist=[&](const C&c){Hist h;map<int,int> m;int b=bb(c);events(c,ev,fl);for(auto&v:ev)if(v.t>=2)m[bb(v.c)-b+(v.t==3?1000:0)]++;for(auto&p:m)h.push_back(p);return h;};
 auto sh=[&](const vector<int>&v,int x,int y){vector<int> w;for(int i:v)w.push_back(id(X(i)+x,Y(i)+y));return w;};
 if(fl){HOLE=false;auto addf=[&](const C&c){farH.insert({bb(c),hist(c)});};
 for(int p=4;p<=BF;p+=2)for(auto&v:cl[p])addf(mk(sh(v,-2,-3),O));
 for(int p=4;p<=BF;p+=2)for(int q=4;q<=p&&p+q<=BF;q+=2)for(auto&v:cl[p])for(auto&w:cl[q])for(int x=-7;x<=7;x++)for(int y=-7;y<=7;y++){auto w2=sh(w,x,y);int d=dist(v,w2);if(d<2||d>3)continue;vector<int> u=v;u.insert(u.end(),w2.begin(),w2.end());bool ok=true;for(int i:u)if(max(abs(X(i)),abs(Y(i)))>H-2)ok=false;if(!ok)die("far pair window");addf(mk(u,O));
   if(p==4&&q==4)for(int x3=-7;x3<=7;x3++)for(int y3=-7;y3<=7;y3++){vector<int> w3={id(x3,y3)};int d3=dist(u,w3);if(d3<2||d3>3)continue;vector<int> t=u;t.push_back(w3[0]);addf(mk(t,O));}}
 HOLE=true;}
 // near groups with b<=B1
 set<pair<vector<int>,Hist>> nearH;long nnear=0;{unordered_map<C,char,HH> sn;auto addn=[&](const C&c){if(sn.count(c))return;sn[c]=1;nnear++;int b=bb(c);if(b>B1)return;int D[4];for(int d=0;d<4;d++)D[d]=bb(hop(c,d))-b;sort(D,D+4);nearH.insert({{b,(int)mp.count(c),D[0],D[1],D[2],D[3]},hist(c)});};
  vector<vector<int>> H0;H0.push_back({});for(int k=2;k<=9;k++)for(auto&v:pol[k])for(int a:v){vector<int> w;for(int i:v)if(i!=a)w.push_back(id(X(i)-X(a),Y(i)-Y(a)));sort(w.begin(),w.end());if(bb(mk(w,O))<=B1)H0.push_back(w);}
  auto adj=[&](const vector<int>&a,const vector<int>&b){return dist(a,b)<2;};vector<int> ho={O};
  for(auto&h0:H0){C c0=mk(h0,O);int b0=bb(c0);addn(c0);vector<int> hh=h0;hh.push_back(O);for(int p=4;p<=B1-b0&&p<=B1;p+=2)for(auto&v:cl[p])for(int x=-8;x<=8;x++)for(int y=-8;y<=8;y++){auto w=sh(v,x,y);if(!h0.empty()&&adj(w,h0))continue;if(adj(w,ho))continue;bool nh3=dist(w,hh)<=3;bool far=!nh3;
     if(!far){vector<int> u=h0;u.insert(u.end(),w.begin(),w.end());addn(mk(u,O));}
     if(b0+p+4<=B1&&!far)for(int q=4;q<=B1-b0-p;q+=2)for(auto&v2:cl[q])for(int x2=-8;x2<=8;x2++)for(int y2=-8;y2<=8;y2++){auto w2=sh(v2,x2,y2);if(adj(w2,w)||adj(w2,ho)||(!h0.empty()&&adj(w2,h0)))continue;if(dist(w2,hh)>3&&dist(w2,w)>3)continue;vector<int> u=h0;u.insert(u.end(),w.begin(),w.end());u.insert(u.end(),w2.begin(),w2.end());addn(mk(u,O));}}}}
 set<vector<int>> pat;for(int p=0;p<4096;p++){C c=z;int k=0;for(int r=1;r<=2;r++)for(int x=-r;x<=r;x++)for(int y=-r;y<=r;y++)if(abs(x)+abs(y)==r){if(p>>k&1)tog(c,id(x,y));k++;}int bl=0,D[4];for(int d=0;d<4;d++){int e=O+st[d];bool v=get(c,e);int a=0,m=0;for(int j=0;j<4;j++)if(j!=d&&get(c,O+st[j])==v)a++;for(int q=0;q<4;q++)if(e+st[q]!=O&&get(c,e+st[q])!=v)m++;D[d]=a-m;bl+=m;}sort(D,D+4);pat.insert({mincut(c),D[0],D[1],D[2],D[3]});}
 rusage ru;getrusage(RUSAGE_SELF,&ru);printf("I %d T2 %zu entries %zu near sets %ld types %zu far types %zu patterns %zu rss %.0f MB\n",N,T2.size(),ent.size(),nnear,nearH.size(),farH.size(),pat.size(),ru.ru_maxrss/1e6);fflush(stdout);
 // dominoes that touch a given bond, by number of contacts
 double nd[7]={0};{HOLE=false;set<pair<int,int>> dn;int a=O,b=O+1;for(int x=-3;x<=4;x++)for(int y=-3;y<=3;y++)for(int r=0;r<2;r++){int p=id(x,y),q=p+st[r];if(p==a||p==b||q==a||q==b)continue;auto in=[&](int i){return X(i)>=-1&&X(i)<=2&&abs(Y(i))<=1;};if(!in(p)&&!in(q))continue;int m=0;for(int s:{p,q})for(int t:{a,b})if(abs(X(s)-X(t))+abs(Y(s)-Y(t))==1)m++;nd[m]++;}HOLE=true;printf("dominoes touching a bond: m=0 %g m=1 %g m=2 %g\n",nd[0],nd[1],nd[2]);}
 // members of the list that can be a union with a vacuum cluster
 vector<char> star(N,0);for(int i=0;i<N;i++){vector<int> s=sites(I[i]),q;if(s.empty())continue;if(s.size()>=4){star[i]=1;continue;}set<int> left(s.begin(),s.end());q.push_back(s[0]);left.erase(s[0]);bool at=false;while(!q.empty()){int a=q.back();q.pop_back();if(nnh(a))at=true;for(int d=0;d<4;d++)if(left.erase(a+st[d]))q.push_back(a+st[d]);}if(!left.empty()||(s.size()==2&&!at))star[i]=1;}
 vector<double> u(N,0),G(BM+1,0);u[0]=1;double e=0,r=.7;const int BX=BM+60;vector<double> g(BX+1),gh(BX+1),RH(BX+1),MF(BX+1),MH(BX+1),V(BX+1),V0(BX+1);double sf=gd*(nd[0]*k6+nd[1]*pow(ka,4)+nd[2]*ka*ka)+etar,shh=gd*(9*pow(ka,5)+12*k6)+3*Mr*pow(ka,-3);
 auto tables=[&](){for(int b=0;b<=BX;b++)g[b]=b<=BM?G[b]:g[b-1]*r;gh=g;for(int i=0;i<N;i++)if(star[i])gh[bI[i]]=max(gh[bI[i]],u[i]);for(int b=BX-1;b>=0;b--)gh[b]=max(gh[b],gh[b+1]);auto at=[&](const vector<double>&a,int b){return a[min(b,BX)];};
  for(int b=0;b<=BX;b++){auto sup=[&](int j0){double m=0;for(int j=j0;j<j0+40;j++)m=max(m,at(gh,b+j)*pow(ka,-j));return m;};if(!fl){RH[b]=MF[b]=MH[b]=0;continue;}RH[b]=3*Mr*pow(ka,-3)*sup(5)+sup(10)*(exp(shh)-1-shh);MF[b]=gd*(nd[0]*at(gh,b+6)+nd[1]*at(gh,b+4)+nd[2]*at(gh,b+2))+etar*sup(2)+sup(4)*(exp(sf)-1-sf);MH[b]=gd*(nd[0]*at(gh,b+6)+nd[1]*at(gh,b+4)+nd[2]*at(gh,b+2)+8*at(gh,b+6))+etar*sup(2)+3*Mr*pow(ka,-3)*sup(5)+sup(4)*(exp(sf+shh)-1-sf-shh);V[b]=V0[b]=g[b]+MF[b];}
  for(int b=BX-4;b>=0;b--)V[b]=max(V[b],2*V[b+2]-V[b+4]);};
 auto val=[&](const Row&R){double s=0;for(int k=R.s;k<R.e;k++){int i=ent[k].i;double x=i>=0?u[i]:i>-1000?g[min(-1-i,BX)]:i>-2000?RH[min(-1001-i,BX)]:i>-3000?MF[min(-2001-i,BX)]:MH[min(-3001-i,BX)];s+=ent[k].w*x;}return s;};
 vector<pair<int,const Hist*>> fh;for(auto&f:farH)fh.push_back({f.first,&f.second});
 vector<int> wh(BM+1);auto t3=[&](vector<double>&R){int BT=R.size()>1000?BM+30:BM;R.assign(BT+1,0);if((int)wh.size()<BT+1)wh.resize(BT+1);auto vv=[&](int b)->double{if(b>=0)return V[min(b,BX)];int p=(-b)&1;return V[p]+(V[p]-V[p+2])*((p-b)/2);};auto v0=[&](int b)->double{return b<0?0:V0[min(b,BX)];};auto v3=[&](int b)->double{return b<0?0:g[min(b,BX)]+MH[min(b,BX)];};
  for(int b=3;b<=BT;b++){double c0=0;if(fl)for(int q=1;q<=4;q++){double cor[5]={0,0,1,2,4};c0=max(c0,2./q*((4-q)/2.*(vv(b+6-4*q)+vv(b+6))+2*cor[q]*vv(b+6)));}
   vector<double> s(BF+1,-1),B(b+1,-1);for(auto&f:fh)if(f.first<=b){double t=0;for(auto&h:*f.second)t+=h.second*v0(b+h.first);s[f.first]=max(s[f.first],t);}
   B[0]=0;for(int j=4;j<=b;j++){double m=j>BF?c0*j:-1;for(int i=4;i<=min(j,BF);i++)if(s[i]>=0&&j-i<=b&&B[j-i]>=0)m=max(m,s[i]+B[j-i]);for(int i=BF+1;i<=j-4;i++)if(B[j-i]>=0)m=max(m,c0*i+B[j-i]);B[j]=m;}
   if(!fl)for(int j=4;j<=b;j++)B[j]=0;
   auto hp=[&](int Dk){int bk=max(0,b+Dk);double x=g[min(bk,BX)];if(fl)x+=gd*(9*gh[min(bk+5,BX)]+12*gh[min(bk+6,BX)])+RH[min(bk,BX)];return x;};double hpv[8];for(int k=-3;k<=3;k++)hpv[k+3]=hp(k);
   for(auto&t:nearH){int bn=t.first[0],j=b-bn;if(j<0||(j==0&&t.first[1])||(j>0&&j<4)||B[j]<0)continue;double x=0;for(int k=0;k<4;k++)x+=hpv[t.first[2+k]+3];for(auto&h:t.second)x+=l2*h.second*(h.first>500?v3(b+h.first-1000):v0(b+h.first));x+=l2*B[j];if(x>R[b]){R[b]=x;wh[b]=bn;}}
   if(b>B1){double de[4];for(int q=0;q<4;q++)de[q]=max(0.,vv(b+5-4*q)-vv(b+6-4*q));double ext=fl?4*max(1.5*de[0],max(de[1],.5*de[2]))+4*de[2]+2*de[3]+12*vv(b+5)+8*vv(b+6)+12*max(0.,v3(b-5)-v0(b-5)):0;for(auto&p:pat){if(p[0]>b)continue;double m=-1;for(int bn=max(B1+1,p[0]);bn<=b;bn++)if(B[b-bn]>=0)m=max(m,c0*bn+B[b-bn]);if(m<0)continue;double x=0;for(int k=0;k<4;k++)x+=hpv[p[1+k]+3];x+=l2*(m+ext);if(x>R[b]){R[b]=x;wh[b]=1000+p[0];}}}
  }};
 vector<double> R3;bool conv=false;double sl=1e-7;for(int it=0;it<iters;it++){double ch=0;for(int s=0;s<3;s++){tables();e=J-val(T1[0]);for(int i=1;i<N;i++){double x=val(T1[i])/max(.2,J+J/2*bI[i]-e-sl);ch=max(ch,fabs(x-u[i])/(x+1e-13));u[i]=x;}}
  tables();vector<double> R(BM+1,0);for(auto&q:T2)if(q.b<=BM)R[q.b]=max(R[q.b],val(q));t3(R3);for(int b=3;b<=BM;b++)R[b]=max(R[b],R3[b])/max(.2,J+J/2*b-e-sl);double old=G[BM];for(int b=BM;b>=0;b--){double x=R[b];ch=max(ch,fabs(x-G[b])/(x+1e-30));G[b]=x;}
  if(it%30==29||ch<1e-8){printf("it %d e %.6f ch %.1e G4 %.3g G6 %.3g G9 %.3g G12 %.3g G16 %.3g G24 %.3g G40 %.3g G80 %.3g\n",it+1,e,ch,G[4],G[6],G[9],G[12],G[16],G[24],G[40],G[80]);fflush(stdout);if(ch<1e-8){conv=true;break;}if(e<-8*J-8)break;}}
 // final pass: the certified value is the smallest (diagonal - row sum / phi) over ALL rows
 double ec=1e9;const char*wo="";if(conv){tables();for(int i=0;i<N;i++){double x=J+J/2*bI[i]-val(T1[i])/u[i];if(x<ec){ec=x;wo="T1";}}for(auto&q:T2){double x=J+J/2*q.b-val(q)/g[q.b];if(x<ec){ec=x;wo="T2";}}vector<double> R4(1001);t3(R4);double rel=0;for(int b=3;b<=BM+30;b++)if(R4[b]>0){double x=J+J/2*b-R4[b]/g[b];if(x<ec){ec=x;wo="T3";}if(b>BM+20)rel=max(rel,R4[b]/g[b]/b);}
  printf("final pass: certified %.7f (worst table %s); tail: row sum/(phi b) <= %.4f against J/2 = %.4f for b > %d: %s\n",ec,wo,rel,J/2,BM+20,rel<J/2-.05*J?"OK":"FAILS");e=min(e,ec-1e-9);}
 printf("RESULT %s n=%d wf=%d J=%.4f lam=%.4f kappa=%.3f e(g=0) %.6f e(g=1) %.6f\n",conv?"converged":"NOT converged",n,wf,J,lam,ka,e,e+J);
 if(getenv("DBG")){tables();vector<double> R2(BM+1,0);vector<int> a2(BM+1,-1);for(size_t i=0;i<T2.size();i++){auto&q=T2[i];if(q.b>BM)continue;double x=val(q);if(x>R2[q.b]){R2[q.b]=x;a2[q.b]=i;}}t3(R3);
  for(int b=3;b<=20;b++){double d=J+J/2*b-e;printf("b %d G %.4g V %.4g gh %.4g RH %.3g MF %.3g | T2/D %.4g T3/D %.4g (%d) |",b,G[b],V[b],gh[b],RH[b],MF[b],R2[b]/d,R3[b]/d,wh[b]);if(a2[b]>=0){auto&q=T2[a2[b]];vector<pair<double,int>> o;for(int k=q.s;k<q.e;k++){int i=ent[k].i;double x=i>=0?u[i]:i>-1000?g[min(-1-i,BX)]:i>-2000?RH[min(-1001-i,BX)]:i>-3000?MF[min(-2001-i,BX)]:MH[min(-3001-i,BX)];o.push_back({ent[k].w*x/d,i});}sort(o.rbegin(),o.rend());for(int k=0;k<5&&k<(int)o.size();k++)printf(" %d:%.3g",o[k].second,o[k].first);}puts("");}
  Row&q=T1[0];for(int k=q.s;k<q.e;k++){int i=ent[k].i;double x=i>=0?u[i]:i>-1000?g[min(-1-i,BX)]:i>-2000?RH[min(-1001-i,BX)]:i>-3000?MF[min(-2001-i,BX)]:MH[min(-3001-i,BX)];if(ent[k].w*x>.004)printf(" row0 %d w %.3g val %.4g\n",i,ent[k].w,x);}}
 if(conv){FILE*f=fopen(out,"w");fprintf(f,"%d %d %.10g %.10g %.10g %.10f %.6f\n",n,wf,J,lam,ka,e,r);for(int b=0;b<=BM;b++)fprintf(f,"%.12e\n",G[b]);for(int i=0;i<N;i++){fprintf(f,"%.12e",u[i]);for(int s:sites(I[i]))fprintf(f," %d,%d",X(s),Y(s));fprintf(f,"\n");}fclose(f);}}
