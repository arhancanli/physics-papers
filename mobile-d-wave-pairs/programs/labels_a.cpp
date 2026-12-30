// T-table (program A). For every cluster of n holes connected at l1 distance <= 3 (up to symmetry) and each parameter point:
//   T = min over all labels of  J/2 (4n - a + b) - K_t ,   K_t = cost of the hops of length 1 (hop size t).
// Stars: the middle electron state pays ut (turn) or us (straight); the pair state pays 2 t^2/ut per turn hop and 0 per straight one.
// usage: labels_a n < points (lines "J V t ut us")   output: "x1 y1 x2 y2 ... T_1 T_2 ..." per cluster
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <set>
#include <map>
#include <algorithm>
using namespace std;typedef pair<int,int> P;typedef vector<P> VP;
const int dx[4]={1,-1,0,0},dy[4]={0,0,1,-1};static double Mt[5]={0,1.03,2,3,4},Mc=2.5;const double RS=sqrt(5.0);
struct Par{double J,V,t,ut,us;};vector<Par> pr;
double dist(P a,P b){return hypot(a.first-b.first,a.second-b.second);}double vs(double r){double a=1/r-1/RS;return a>1e-12?a:0;}
P nb(P p,int e){return P(p.first+dx[e],p.second+dy[e]);}
double pw(double t,double De,double M){double s=De/(2*M);return s>0?(t>0?t*t/(sqrt(t*t+s*s)+s):0):sqrt(t*t+s*s)-s;}
VP canon(const VP&h){VP best;for(int s=0;s<8;s++){VP t;for(P p:h){int a=p.first,b=p.second;if(s&1)a=-a;if(s&2)b=-b;if(s&4)swap(a,b);t.push_back({a,b});}sort(t.begin(),t.end());P o=t[0];for(P&p:t){p.first-=o.first;p.second-=o.second;}if(best.empty()||t<best)best=t;}return best;}
int main(int ac,char**av){int n=atoi(av[1]);bool lab=getenv("LAB")!=0;{Par q;while(scanf("%lf %lf %lf %lf %lf",&q.J,&q.V,&q.t,&q.ut,&q.us)==5)pr.push_back(q);}int np=pr.size();if(getenv("MT"))sscanf(getenv("MT"),"%lf,%lf,%lf,%lf,%lf",Mt+1,Mt+2,Mt+3,Mt+4,&Mc);
 set<VP> cur;cur.insert({{0,0}});for(int k=1;k<n;k++){set<VP> nx;for(auto&h:cur)for(P p:h)for(int a=-3;a<=3;a++)for(int b=-3;b<=3;b++)if(abs(a)+abs(b)<=3){P q(p.first+a,p.second+b);if(find(h.begin(),h.end(),q)!=h.end())continue;VP t=h;t.push_back(q);nx.insert(canon(t));}cur=nx;}
 for(auto&X:cur){map<P,int> hi;for(int i=0;i<n;i++)hi[X[i]]=i;map<P,int> yi;VP Y;for(P x:X)for(int e=0;e<4;e++){P y=nb(x,e);if(!hi.count(y)&&!yi.count(y)){yi[y]=Y.size();Y.push_back(y);}}
  int ny=Y.size();map<P,unsigned> zm;vector<pair<int,int>> yy;vector<int> nz(ny,0);
  for(int i=0;i<ny;i++)for(int e=0;e<4;e++){P z=nb(Y[i],e);if(hi.count(z))continue;auto it=yi.find(z);if(it!=yi.end()){if(it->second>i)yy.push_back({i,it->second});}else{zm[z]|=1u<<i;nz[i]++;}}
  VP Zl;vector<unsigned> zk;map<P,int> zi;for(auto&q:zm){zi[q.first]=Zl.size();Zl.push_back(q.first);zk.push_back(q.second);}int nZ=Zl.size();
  set<pair<int,int>> zzs;for(auto&q:yy)for(int e=0;e<4;e++){P a=nb(Y[q.first],e),b=nb(Y[q.second],e);if(a==Y[q.second]||b==Y[q.first])continue;auto A=zi.find(a),B=zi.find(b);if(A!=zi.end()&&B!=zi.end())zzs.insert({min(A->second,B->second),max(A->second,B->second)});}
  vector<pair<int,int>> zz(zzs.begin(),zzs.end());
  auto ymask=[&](P h){unsigned m=0;for(int e=0;e<4;e++){auto it=yi.find(nb(h,e));if(it!=yi.end())m|=1u<<it->second;}return m;};
  auto holes=[&](P s){int m=0;for(int e=0;e<4;e++)m+=hi.count(nb(s,e));return m;};
  struct H{int mx;unsigned sm,hm;bool lowok,straight;double dv;};struct E{int m;unsigned cm,ym;int type;vector<H> h;};vector<E> El(ny);
  for(int i=0;i<ny;i++){E&q=El[i];P y=Y[i];q.m=holes(y);q.cm=0;q.type=0;q.ym=ymask(y);VP hs;for(int e=0;e<4;e++){P x=nb(y,e);if(!hi.count(x))continue;hs.push_back(x);q.cm|=ymask(x)&~(1u<<i);H t;t.mx=holes(x);t.sm=ymask(x)&~(1u<<i);t.hm=0;t.lowok=false;t.straight=false;
     if(t.mx==1){P h;for(int f=0;f<4;f++)if(hi.count(nb(x,f)))h=nb(x,f);t.hm=ymask(h);t.straight=dist(h,y)>1.9;P w(y.first+h.first-x.first,y.second+h.second-x.second);t.lowok=(t.straight||!hi.count(w))&&(q.m==1&&holes(h)==1);}
     double d=0;for(P h:X)if(h!=x)d+=vs(dist(h,y))-vs(dist(h,x));t.dv=d;q.h.push_back(t);}
   if(q.m==2&&(holes(hs[0])==0&&holes(hs[1])==0)){if(dist(hs[0],hs[1])>1.9)q.type=1;else{P w(hs[0].first+hs[1].first-y.first,hs[0].second+hs[1].second-y.second);q.type=hi.count(w)?0:2;}}}
  vector<double> best(np,1e18);
  int a=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(dist(X[i],X[j])<1.01)a++;
  vector<double> pay((size_t)ny*5*np);vector<int> br0(ny);
  for(unsigned d=0;d<(1u<<(ny-1));d++){int byy=0;for(auto&q:yy)byy+=((d>>q.first)^(d>>q.second))&1;unsigned full=(1u<<ny)-1;
   for(int i=0;i<ny;i++){int s=(d>>i)&1;unsigned D=s?d:(~d&full);E&q=El[i];br0[i]=__builtin_popcount(q.ym&~D);bool cont=q.cm&D;
    for(int t=br0[i];t<=br0[i]+nz[i];t++){double*pp=&pay[((size_t)i*5+t)*np];for(int k=0;k<np;k++)pp[k]=0;
     if(q.type&&t==2&&!cont){for(int k=0;k<np;k++)pp[k]=q.type==1?pr[k].us:pr[k].ut;}
     else for(H&h:q.h){int same=__builtin_popcount(h.sm&D);bool star=t==0&&h.mx==1&&same==2&&h.lowok&&(h.hm&~D)==0;if(star){if(!h.straight)for(int k=0;k<np;k++)pp[k]+=2*pr[k].t*pr[k].t/pr[k].ut;continue;}
       int Q=same-t-(q.m-1-h.mx);int M,sg=Q?(Q>0?1:-1):(h.dv>1e-12?1:(h.dv<-1e-12?-1:0));double MM;if(sg<0){M=q.m;MM=(M==2&&t==2&&cont)?Mc:Mt[M];}else if(sg>0){M=1+h.mx;MM=(M==2&&same==2&&(t>0||(h.hm&~D)))?Mc:Mt[M];}else MM=1;
       for(int k=0;k<np;k++)pp[k]+=pw(pr[k].t,pr[k].J/2*Q+pr[k].V*h.dv,MM);}}
    for(int t=br0[i]+nz[i]-1;t>=br0[i];t--){{double*pp=&pay[((size_t)i*5+t)*np];for(int k=0;k<np;k++){double w=pp[k+np]-pr[k].J/2;if(w>pp[k])pp[k]=w;}}}}
   if(!lab){bool skip=true;for(int k=0;k<np&&skip;k++){double v=pr[k].J/2*(4*n-a+byy);for(int i=0;i<ny;i++)v-=pay[((size_t)i*5+br0[i])*np+k];if(v<best[k])skip=false;}if(skip)continue;}
   if(lab&&d==0){ // LAB=1: only labels that are NOT all right near the holes: cheapest single flip of an outer site (the hull makes this a lower bound for all flips)
    for(int k=0;k<np;k++){double v=pr[k].J/2*(4*n-a);for(int i=0;i<ny;i++)v-=pay[((size_t)i*5)*np+k];double m=1e18;for(int j=0;j<nZ;j++){double w=0;for(int i=0;i<ny;i++)if(zk[j]>>i&1)w+=pr[k].J/2-pay[((size_t)i*5+1)*np+k]+pay[((size_t)i*5)*np+k];m=min(m,w);}if(v+m<best[k])best[k]=v+m;}continue;}
   static int dz[64],en[64];int ne=0;for(int j=0;j<nZ;j++){bool a0=zk[j]&~d,a1=zk[j]&d;dz[j]=a0&&a1?2:(a1?1:0);}
   {static bool fr[64];for(int j=0;j<nZ;j++)fr[j]=dz[j]==2;for(auto&q:zz)if(dz[q.first]<2&&dz[q.second]<2&&dz[q.first]!=dz[q.second])fr[q.first]=fr[q.second]=true;
    bool ch=true;while(ch){ch=false;for(auto&q:zz)if(fr[q.first]!=fr[q.second]){fr[q.first]=fr[q.second]=true;ch=true;}}for(int j=0;j<nZ;j++)if(fr[j])en[ne++]=j;}
   for(unsigned c=0;c<(1u<<ne);c++){int bz=0;int t[24];for(int i=0;i<ny;i++)t[i]=br0[i];for(int j=0;j<ne;j++){int v=c>>j&1;dz[en[j]]=v;unsigned bad=v?zk[en[j]]&~d:zk[en[j]]&d;bz+=__builtin_popcount(bad);while(bad){int i=__builtin_ctz(bad);bad&=bad-1;t[i]++;}}
    int hz=0;for(auto&q:zz)hz+=dz[q.first]!=dz[q.second];
    for(int k=0;k<np;k++){double v=pr[k].J/2*(4*n-a+byy+bz+0.5*hz);for(int i=0;i<ny;i++)v-=pay[((size_t)i*5+t[i])*np+k];if(v<best[k])best[k]=v;}}}
  for(P p:X)printf("%d %d ",p.first,p.second);for(int k=0;k<np;k++)printf(" %.12f",best[k]);printf("\n");}}
