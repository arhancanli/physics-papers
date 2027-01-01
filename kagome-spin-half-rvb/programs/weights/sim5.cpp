// Third program kill test sim5.cpp (30 Dec 2026): random walk of the rule with single steps on the TRUE fine lattice.
// Checked at every unit of every state: (a) every window is S, T_j or W_j (or mirror image) with exactly the cut steps of the text inside; (b) no window has a triangle or an uncut step in common with ANY lost cell;
// (c) cheapest LEGAL new plan (avoids every node and tip of the whole chain) <= cheapest virtual plan + E (Lemma 3b); (d) the true drift sum p_i (V_legal,i - V) <= q (H - edges).
// usage: sim5 WEIGHTS fT0 fT1 fT2 fS RATE STEPS SEED
#define NOMAIN
#define BOX 75
#include "w5.cpp"
#include <random>
#include <unordered_set>
#include <unordered_map>
#include <array>
typedef pair<int,int> pi; static inline pi A(pi a,int d,int n=1){d=m6(d);return {a.first+n*DX[d],a.second+n*DY[d]};}
static inline ll key(pi p,int d){d=m6(d);if(d>=3){p=A(p,d);d-=3;}return ((ll)(p.first+100000)*400000+(p.second+100000))*3+d;} // step from p in direction d
static inline ll tkey(pi p,int d){ // triangle p, p+u_d, p+u_(d+1): normal form = lowest representation
 d=m6(d);pi a=p,b=A(p,d),c=A(p,d+1);array<pi,3> t={a,b,c};sort(t.begin(),t.end());bool up=false;pi m=t[0];/*up triangle {q,q+u0,q+u1}, down {q,q+u1,q+u2}*/ for(auto q:t){int cnt=0;for(auto r:t)if(r==A(q,0)||r==A(q,1))cnt++;if(cnt==2){up=true;m=q;}} if(!up)for(auto q:t){int cnt=0;for(auto r:t)if(r==A(q,1)||r==A(q,2))cnt++;if(cnt==2)m=q;}
 return ((ll)(m.first+100000)*400000+(m.second+100000))*2+(up?1:0);}
struct Tri{pi p;int d;}; static vector<pi> HEXA; // patch
static array<ll,3> tsteps(Tri t){return {key(t.p,t.d),key(t.p,t.d+1),key(A(t.p,t.d),t.d+2)};}
unordered_set<ll> CUT,LOST,LOSTSTEP; 
static pi rotp(pi p,int d){d=m6(d);while(d--)p={-p.second,p.first+p.second};return p;}
struct Cell{vector<Tri> t;set<ll> inner,open;}; 
Cell cellof(pi base,int d){ unordered_map<ll,Tri> P;for(pi h:HEXA){pi c=rotp(h,d);c={c.first+base.first,c.second+base.second};for(int a=0;a<6;a++){Tri t{c,a};P[tkey(c,a)]=t;}}
 unordered_map<ll,vector<ll>> at;for(auto&x:P)for(ll s:tsteps(x.second))at[s].push_back(x.first); ll w=key(base,d);unordered_set<ll> C;vector<ll> st={at[w][0]};C.insert(st[0]);
 while(!st.empty()){ll x=st.back();st.pop_back();for(ll s:tsteps(P[x])){if(CUT.count(s))continue;for(ll y:at[s])if(C.insert(y).second)st.push_back(y);}}
 Cell r;unordered_map<ll,int> cnt;for(ll x:C){r.t.push_back(P[x]);for(ll s:tsteps(P[x]))cnt[s]++;}for(auto&x:cnt){if(CUT.count(x.first)){if(x.second==2)r.inner.insert(x.first);}else r.open.insert(x.first);}return r;}
string canon(const Cell&c,pi base,int d,bool mir){ // triangle set and inner cut steps in the frame of the step
 auto f=[&](pi p){pi q=rotp({p.first-base.first,p.second-base.second},6-m6(d));if(mir)q={q.first+q.second,-q.second};return q;};
 vector<string> v;for(auto&t:c.t){array<pi,3> a={f(t.p),f(A(t.p,t.d)),f(A(t.p,t.d+1))};sort(a.begin(),a.end());string s;for(auto q:a)s+=to_string(q.first)+","+to_string(q.second)+";";v.push_back(s);}
 // inner cut steps: recompute from pairs of triangles
 vector<string> w;map<ll,int> cnt;for(auto&t:c.t){pi p0=t.p,p1=A(t.p,t.d),p2=A(t.p,t.d+1);pi e[3][2]={{p0,p1},{p1,p2},{p0,p2}};ll k[3]={key(p0,t.d),key(p1,t.d+2),key(p0,t.d+1)};for(int i=0;i<3;i++)if(c.inner.count(k[i])&&++cnt[k[i]]==1){pi a=f(e[i][0]),b=f(e[i][1]);if(b<a)swap(a,b);w.push_back("|"+to_string(a.first)+","+to_string(a.second)+";"+to_string(b.first)+","+to_string(b.second));}}
 sort(v.begin(),v.end());sort(w.begin(),w.end());string s;for(auto&x:v)s+=x;for(auto&x:w)s+=x;return s;}
map<string,string> REF;
void refs(){CUT.clear();for(int j=0;j<3;j++)for(int ty=0;ty<3;ty++){CUT.clear();for(int i=0;i<3+j;i++)CUT.insert(key(A({0,0},0,j-1-i),0));if(ty>0){CUT.clear();for(int i=0;i<j;i++)CUT.insert(key({i,0},0));int l1=ty==1?2:1;for(int i=0;i<3;i++){CUT.insert(key(A({0,0},l1,i),l1));CUT.insert(key(A({0,0},5,i),5));}}
  Cell c=cellof({j,0},0);string nm=ty==0?"S":(ty==1?"T":"W")+to_string(j);REF[canon(c,{j,0},0,false)]=nm;string m=canon(c,{j,0},0,true);if(!REF.count(m))REF[m]=nm+"'";} CUT.clear();}
// chain in absolute coordinates
struct Ch{vector<pi> node;vector<int> dir;}; // dir[i] = direction of the edge node[i]->node[i+1]
Ch C; vector<char> kindc; // corner kind at node i: 0 none, 1 right, 2 left
int gabs; double RATE; mt19937_64 rng(1); double U01(){return uniform_real_distribution<double>(0,1)(rng);}
bool occ[S*S]; bool LEGAL=false; static vector<int> mv,mc,ms; int mcur=0;
int GL(Pt p,int d,int T){ if(d<g||d-g>=DM-1||abs(p.x)>B-6||abs(p.y)>B-6)return INF; int k=(id(p.x,p.y)*DM+(d-g))*3+T; if(ms[k]==mcur)return mv[k]; int best=INF,ch=0; bool al=!(d<=0&&-d<14&&hasline[-d]&&cr(d,p.x-lineP[-d].x,p.y-lineP[-d].y)<0);
 if(al){Pt q=p;for(int L=1;L<=80;L++){q=go(q,d);if(abs(q.x)>B-4||abs(q.y)>B-4)break;int c=id(q.x,q.y);if(dead[zc][zi][c])break;if(d>0&&onF[c])break;if(LEGAL&&occ[c])break;
   if(d==g){int s=cr(g+1,q.x-endp.x,q.y-endp.y);if(s==0){if(L>=3){int v=T==2?CI[L]:I_[T==1][L];if(v<best){best=v;ch=L;}}break;}if(s<0)break;continue;}
   if(T==1&&L<2)continue;Pt t=go(q,d);if(dead[zc][zi][id(t.x,t.y)])continue;if(LEGAL&&occ[id(t.x,t.y)])continue;int v=T==2?C_[L]:R[T==1][L];if(v>=best)continue;int r=GL(q,d-1,1);if(r<INF&&v+r<best){best=v+r;ch=L;}}}
 ms[k]=mcur;mv[k]=best;mc[k]=ch;return best;}
ll extra=0;
struct Res{int v;Pt p;int d,T;int at;vector<int> len;};
// chain around the front in the local frame
struct Loc{vector<Pt> n;vector<int> d;pi O;int d0;}; 
Loc local(const Ch&c,int d0){Loc l;l.O=c.node.back();l.d0=d0;for(size_t i=0;i<c.node.size();i++){pi q={c.node[i].first-l.O.first,c.node[i].second-l.O.second};q=rotp(q,6-m6(d0));l.n.push_back({q.first,q.second});}for(int d:c.dir)l.d.push_back(d-d0);return l;}
// a start at a dead node of a complete line is legal if its three windows have nothing in common with the newly lost cell (true fine lattice)
bool finestart(const Loc&l,Pt p,int d,int cls,int zoneidx){ static unordered_set<ll> keep;int e=zoneidx/3,j=zoneidx%3; pi q=rotp({p.x,p.y},l.d0);q={q.first+l.O.first,q.second+l.O.second};pi b0={3*q.first,3*q.second};pi bl=A({3*l.O.first,3*l.O.second},l.d0,3*e+j);vector<ll> add;
 for(int a=0;a<3*e+j;a++){ll k=key(A({3*l.O.first,3*l.O.second},l.d0,a),l.d0);if(CUT.insert(k).second)add.push_back(k);} Cell X=cellof(bl,l.d0);set<ll> T1;for(auto&x:X.t)T1.insert(tkey(x.p,x.d));bool ok=true;
 for(int a=0;a<3&&ok;a++){pi b=A(b0,d+l.d0,a);if(CUT.count(key(b,d+l.d0))){ok=false;break;}Cell Y=cellof(b,d+l.d0);string nm=canon(Y,b,d+l.d0,false);if(!REF.count(nm)||REF[nm][0]=='S')ok=false;for(auto&x:Y.t)if(T1.count(tkey(x.p,x.d)))ok=false;for(ll x:Y.open)if(X.open.count(x))ok=false;ll k=key(b,d+l.d0);if(CUT.insert(k).second)add.push_back(k);}
 for(ll k:add)CUT.erase(k);return ok;}
bool inbox(Pt p){return abs(p.x)<=B-8&&abs(p.y)<=B-8;}
Res best(const Loc&l,bool legal,int cls,int zoneidx){ // cheapest plan from any start of the chain
 LEGAL=legal;zc=cls;zi=zoneidx;mcur++;Res r{INF,{0,0},0,0,-1,{}};int m=l.n.size();
 auto tryp=[&](Pt p,int d,int T,int at,bool needalive){if(!inbox(p))return;if(needalive&&dead[zc][zi][id(p.x,p.y)])return;int v=GL(p,d,T);if(v<r.v){r.v=v;r.p=p;r.d=d;r.T=T;r.at=at;}};
 set<array<int,3>> sh;int e=zoneidx/3,j=zoneidx%3;if(cls<3&&cls+e<=2)for(auto q:SHST[cls+e][j])sh.insert({q.x+e,q.y,q.d});
 for(int i=1;i<m;i++){Pt p=l.n[i];if(!inbox(p))continue;int c=l.d[i-1],cn=i<m-1?l.d[i]:0;if(i==m-1&&c==0)continue; /* the front itself is a start only if it is a corner */
   for(int w=1;w<=2;w++){int d=c+w; if(legal&&cn>c&&d<=cn)continue; bool s=sh.count({p.x,p.y,d}); if(legal&&!s&&dead[zc][zi][id(p.x,p.y)]){Pt y=go(p,d);if(dead[zc][zi][id(y.x,y.y)])continue;int v=GL(p,d,0);if(v>=r.v||!finestart(l,p,d,cls,zoneidx))continue;s=true;extra++;} tryp(p,d,0,i,!s);}
   if(!legal&&cn!=c&&cn+1!=c+1&&cn+1!=c+2)tryp(p,cn+1,0,i,true); if(!legal)tryp(p,cn+2,0,i,true);
   if(cn==c-1){Pt t=go(p,c);Pt t1=go(t,c);if(!legal||!occ[id(t1.x,t1.y)]){bool known=occ[id(t1.x,t1.y)];if(!known)tryp(t,c,2,i,true);}}}
 if(r.v<INF){Pt p=r.p;int d=r.d,T=r.T;while(true){int L=mc[(id(p.x,p.y)*DM+(d-g))*3+T];r.len.push_back(L);p=go(p,d,L);if(d==g)break;d--;T=1;}}
 return r;}
int main(int argc,char**argv){setvbuf(stdout,0,_IOLBF,0);FILE*f=fopen(argv[1],"r");vector<int> w;char line[8192];while(fgets(line,8192,f))if(line[0]=='W'){w.clear();char*s=strtok(line+1," |\n");while(s){w.push_back(atoi(s));s=strtok(0," |\n");}}fclose(f);for(int i=0;i<96;i++)W[i]=w[i];
 for(int j=0;j<3;j++)fT[j]=llround(atof(argv[2+j])*10000);fS=llround(atof(argv[5])*10000);RATE=atof(argv[6]);ll STEPS=atoll(argv[7]);rng.seed(atoi(argv[8]));int ZR=getenv("ZR")?atoi(getenv("ZR")):0;
 tables();probs();zones(); if(ZR)for(int a=0;a<4;a++)for(int b=0;b<6;b++)for(int y=-B;y<=B;y++)for(int x=-B;x<=B;x++)if(y>=3-ZR)dead[a][b][id(x,y)]=false; // control: zone too small by ZR rows on the left
 HEXA.clear();for(int x=-1;x<=2;x++)HEXA.push_back({x,0});for(int x=-2;x<=2;x++)HEXA.push_back({x,1});for(int x=-2;x<=1;x++)HEXA.push_back({x,2});for(int x=-1;x<=3;x++)HEXA.push_back({x,-1});for(int x=0;x<=3;x++)HEXA.push_back({x,-2});refs();mv.assign(S*S*DM*3,0);mc=mv;ms=mv;
 int mindg=99;ll states=0,units=0,windows=0,losses=0,badwin=0,share=0,lem=0,drift=0,restarts=0,nolegal=0,lemtests=0,legdear=0,notfree=0,raises=0;double maxl=-1e9,maxd=-1e9;map<string,ll> wc;map<int,ll> lowcount;ll done=0;
 while(done<STEPS){ // new walk: base ray of direction 0 with 40 edges, plan: straight on, last ray direction 0 .. start: front at the end of the base
  restarts++;CUT.clear();LOST.clear();LOSTSTEP.clear();C=Ch();C.node.push_back({-40,0});for(int i=0;i<40;i++){C.dir.push_back(0);C.node.push_back({-39+i,0});for(int t=0;t<3;t++)CUT.insert(key({3*(-40+i)+t,0},0));}gabs=0;if(U01()<.5)gabs=-1;
  // plan in absolute terms: list of (direction, remaining edges), first ray type
  vector<pair<int,int>> plan;pi endabs;int ty=0,n=3; bool lastonly;
  gabs=-(int)(rng()%6);if(gabs==0)plan={{0,30}};else{plan={{0,1+(int)(rng()%7)}};for(int a=1;a<-gabs;a++)plan.push_back({-a,2+(int)(rng()%7)});plan.push_back({gabs,26});} bool raisedg=false;
  ll walk=0;bool stop=false;
  while(!stop&&walk<400&&done<STEPS){ // one unit
   int d0=plan[0].first;Loc l=local(C,d0);int k=plan[0].second-1;bool lr=plan.size()==1;F.k=k;F.l.clear();for(size_t i=1;i<plan.size();i++)F.l.push_back(plan[i].second);F.cut=false;build();
   // class
   int m=l.d.size();n=0;while(n<m&&l.d[m-1-n]==0)n++;int t=0;if(n<m)t=(l.d[m-1-n]==1)?1:0;int nn=min(n,3);int K;if(lr)K=nn==0?0:2;else K=nn==0?(k%2==0?1:0):(k%2==0?2:(nn>=2?3:-1));
   if(K<0){printf("no unit n %d k %d\n",n,k);return 3;} if(n>3)n=3; if(lr&&k<NE[K]+6){break;} bool far=false;{Pt p=endp;if(abs(p.x)>B-10||abs(p.y)>B-10)far=true;}if(far)break;
   int cls=(t==1&&n<=2)?n:3; int V=lr?last_(t,nn,k+1):run_(t,nn,k+1);for(size_t a=0;a<F.l.size();a++)V+=a+1==F.l.size()?I_[1][F.l[a]]:R[1][F.l[a]]; if(V>=INF){printf("V inf t%d n%d k%d\n",t,nn,k);return 4;}
   memset(occ,0,sizeof occ);for(auto p:l.n)if(inbox(p))occ[id(p.x,p.y)]=true;for(int i=1;i<m;i++)if(l.d[i]!=l.d[i-1]){Pt q=go(l.n[i],l.d[i-1]);if(inbox(q))occ[id(q.x,q.y)]=true;}
   if(walk==0){bool bad=!okplan;for(int i=0;i<S*S;i++)if(occ[i]&&(onF[i]||tipF[i]))bad=true;if(bad)break;} // the first plan must not meet the base ray
   units++;done++;walk++;for(int x:l.d)mindg=min(mindg,x-g);int s=LS[K].size();vector<Res> leg(s),leg1(s);LL sum=0;bool okd=true;
   for(int i=0;i<s;i++){Loc l2=l; if(i>=3){l2.n.push_back({1,0});l2.d.push_back(0);} // second edge: first edge cut (coordinates stay those of O)
     memset(occ,0,sizeof occ);for(auto p:l2.n)if(inbox(p))occ[id(p.x,p.y)]=true;for(size_t a=1;a<l2.d.size();a++)if(l2.d[a]!=l2.d[a-1]){Pt q=go(l2.n[a],l2.d[a-1]);if(inbox(q))occ[id(q.x,q.y)]=true;}if(l2.d.back()!=0){Pt q=go(l2.n.back(),l2.d.back());occ[id(q.x,q.y)]=true;}
     Res vr=best(l2,false,cls,i),lg=best(l2,true,cls,i);lemtests++;leg[i]=lg; if(vr.v>=INF){nolegal++;okd=false;continue;} if(lg.v>vr.v)legdear++; double df=lg.v>=INF?1e9:lg.v-vr.v-E;if(df>maxl)maxl=df;if(df>0){lem++;if(lem<4){Pt p=vr.p;int d=vr.d;printf("  virtual plan meets C at:");for(size_t a=0;a<vr.len.size();a++){for(int q=1;q<=vr.len[a]+(a+1<vr.len.size());q++){Pt u=go(p,d,q);if(occ[id(u.x,u.y)])printf(" (%d,%d)ray%zu",u.x,u.y,a);}p=go(p,d,vr.len[a]);d--;}printf(" | chain length %zu, first node (%d,%d), end of plan (%d,%d) g %d\n",l2.d.size(),l2.n[0].x,l2.n[0].y,endp.x,endp.y,g);}
 if(lem<6){printf("LEMMA 3b exceeded: legal %d virtual %d E %d zone %d cls %d k %d l",lg.v,vr.v,E,i,cls,k);for(int x:F.l)printf(" %d",x);printf(" | virtual start (%d,%d) d%d T%d len",vr.p.x,vr.p.y,vr.d,vr.T);for(int x:vr.len)printf(" %d",x);printf(" chain back:");for(int a=(int)l2.d.size()-1;a>=max(0,(int)l2.d.size()-28);a--)printf(" %d",l2.d[a]);printf("\n");}} if(lg.v>=INF)okd=false;else sum+=P[K][i]*(LL)(lg.v-V);}
   if(okd){double dr=(double)(sum-Q[K]*(LL)(H(K,t,nn,lr?FAR:k)-1000*NE[K]))/(double)Q[K]/1000;if(dr>maxd)maxd=dr;if(dr>0){drift++;if(drift<4)printf("DRIFT violated %.4f K%d t%d n%d k%d l",dr,K,t,nn,k);if(dr>0&&drift<4){for(int x:F.l)printf(" %d",x);printf(" V %d |",V);for(int i=0;i<s;i++){printf(" %d (%d,%d) d%d T%d len",leg[i].v,leg[i].p.x,leg[i].p.y,leg[i].d,leg[i].T);for(int x:leg[i].len)printf(" %d",x);printf(";");}printf(" chain back:");for(int a=(int)l.d.size()-1;a>=max(0,(int)l.d.size()-28);a--)printf(" %d",l.d[a]);printf("\n");}}}
   // walk through the unit on the fine lattice
   int lossat=-1;for(int i=0;i<s;i++){int e=i/3,j=i%3;pi O=A(C.node.back(),0,0);pi base={3*C.node.back().first,3*C.node.back().second};pi b=A(base,d0,j);Cell c=cellof(b,d0);windows++;string a=canon(c,b,d0,false);string nm=REF.count(a)?REF[a]:"NEW";wc[nm]++;bool wants=(i<3&&nn==0)?(nm[0]=='T'||nm[0]=='W')&&nm[1]=='0'+j:nm=="S";if(!wants){badwin++;if(badwin<6)printf("WINDOW %s at K%d t%d n%d i%d triangles %zu\n",nm.c_str(),K,t,nn,i,c.t.size());}
     bool sh=false;for(auto&x:c.t)if(LOST.count(tkey(x.p,x.d)))sh=true;for(ll x:c.open)if(LOSTSTEP.count(x))sh=true;if(sh){share++;if(share<4)printf("SHARED K%d t%d n%d i%d\n",K,t,nn,i);} if(CUT.count(key(b,d0)))notfree++;
     if(U01()<RATE){lossat=i;losses++;for(auto&x:c.t){LOST.insert(tkey(x.p,x.d));for(ll y:tsteps(x))if(!CUT.count(y))LOSTSTEP.insert(y);}for(ll x:c.inner)CUT.erase(x);
       for(int q=0;q<j;q++)CUT.erase(key(A(base,d0,q),d0)); break;}
     CUT.insert(key(b,d0)); if(j==2){C.node.push_back(A(C.node.back(),d0));C.dir.push_back(d0);} }
   if(lossat<0){plan[0].second-=NE[K]; if(plan[0].second==0&&!lr){ // the unit ended with the overshoot
        plan.erase(plan.begin()); C.node.pop_back();C.dir.pop_back(); }
      else if(!lr&&plan[0].second<0){plan.erase(plan.begin());C.node.pop_back();C.dir.pop_back();}
      continue;}
   Res r=leg[lossat];
   if(!raisedg&&U01()<.12){ // once per walk g is raised by one (section 7 (b)): new target line, plan without the last ray
     Loc l2=l;if(lossat>=3){l2.n.push_back({1,0});l2.d.push_back(0);} memset(occ,0,sizeof occ);for(auto p:l2.n)if(inbox(p))occ[id(p.x,p.y)]=true;for(size_t a=1;a<l2.d.size();a++)if(l2.d[a]!=l2.d[a-1]){Pt q=go(l2.n[a],l2.d[a-1]);if(inbox(q))occ[id(q.x,q.y)]=true;}if(l2.d.back()!=0){Pt q=go(l2.n.back(),l2.d.back());occ[id(q.x,q.y)]=true;}
     if(plan.size()>=2){F.l.pop_back();if(F.l.empty())F.k=34;else F.l.back()=30;F.cut=false;build();} else {memset(onF,0,sizeof onF);memset(tipF,0,sizeof tipF);for(int i=0;i<14;i++)hasline[i]=false;g=1;endp=go({0,0},1,30);}
     Res r2=best(l2,true,cls,lossat);if(r2.v<INF){r=r2;raisedg=true;raises++;}}
   if(r.v>=INF||r.at<10){stop=true;break;} // no plan inside the box, or the base ray is used up (a try that fails)
   
   // truncate the chain and set the new plan
   int at=r.at;C.node.resize(at+1);C.dir.resize(at);plan.clear();int d=r.d+d0;if(r.T==2){int c=C.dir[at-1];C.node.push_back(A(C.node.back(),c));C.dir.push_back(c);} for(int x:r.len){plan.push_back({d,x});d--;}
  }}
 printf("RESULT sim5 rate %.2f seed %s: walks %lld units %lld windows %lld losses %lld | windows not as in the text %lld, common triangle or open step with a lost cell %lld, step cut twice %lld, g raised %lld, smallest direction of an old ray minus g %d | plans compared %lld, legal dearer than virtual %lld, legal > virtual + E: %lld (largest excess %.3f), no virtual plan %lld, starts at dead nodes %lld | true drift violated %lld (largest %.6f) | ",RATE,argv[8],restarts,units,windows,losses,badwin,share,notfree,raises,mindg,lemtests,legdear,lem,maxl/1000,nolegal,extra,drift,maxd);for(auto&x:wc)printf("%s:%lld ",x.first.c_str(),x.second);printf("\n");}
