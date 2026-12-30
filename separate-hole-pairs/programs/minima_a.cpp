// Program A: lower bounds for the local quantity B over all clusters of n holes (joined at l1 distance <= 3) and ALL spins around them.
// usage: minima_a n [part parts]   parameters: list of points (J,V,lam,us,ut) read from stdin, one per line; J<0 means the asymptotic slope at v=V.
// weights: p = sqrt(1+s^2)-s, s = De/(2M);  M from combinatorial data only, so B is concave in (J,V).
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <string>
#include <vector>
#include <set>
#include <map>
#include <algorithm>
using namespace std;typedef pair<int,int> P;typedef vector<P> VP;
const int dx[4]={1,-1,0,0},dy[4]={0,0,1,-1};
static double Mt[5]={0,1.03,2,3,4},Mc=2.5;const double RS=sqrt(5.0);
struct Par{double J,V,lam,us,ut;bool as;};vector<Par> pr;
double dist(P a,P b){return hypot(a.first-b.first,a.second-b.second);}double vs(double r){double a=1/r-1/RS;return a>1e-12?a:0;}
P nb(P p,int e){return P(p.first+dx[e],p.second+dy[e]);}
double pw(const Par&q,double De,double M){double s=De/(2*M);if(q.as)return s<0?-2*s:0;return s>0?1/(sqrt(1+s*s)+s):sqrt(1+s*s)-s;}
VP canon(const VP&h){VP best;for(int s=0;s<8;s++){VP t;for(P p:h){int a=p.first,b=p.second;if(s&1)a=-a;if(s&2)b=-b;if(s&4)swap(a,b);t.push_back({a,b});}sort(t.begin(),t.end());P o=t[0];for(P&p:t){p.first-=o.first;p.second-=o.second;}if(best.empty()||t<best)best=t;}return best;}
int main(int ac,char**av){int n=atoi(av[1]);int part=ac>2?atoi(av[2]):0,parts=ac>3?atoi(av[3]):1;
 {double a,b,c,d,e;while(scanf("%lf %lf %lf %lf %lf",&a,&b,&c,&d,&e)==5)pr.push_back({a<0?1.0:a,b,c,d,e,a<0});}int np=pr.size();
 set<VP> cur;cur.insert({{0,0}});for(int k=1;k<n;k++){set<VP> nx;for(auto&h:cur)for(P p:h)for(int a=-3;a<=3;a++)for(int b=-3;b<=3;b++)if(abs(a)+abs(b)<=3){P q(p.first+a,p.second+b);if(find(h.begin(),h.end(),q)!=h.end())continue;VP t=h;t.push_back(q);nx.insert(canon(t));}cur=nx;}
 vector<double> best(np,1e9),second(np,1e9);vector<string> arg(np);long confs=0;int maxY=0,maxE=0,id=0;bool mono=true;double cut=getenv("CUT")?atof(getenv("CUT")):0.1;long skipped=0;vector<double> lbmin(np,1e9);
 for(auto&X:cur){if(id++%parts!=part)continue;if(getenv("PROG"))fprintf(stderr,"%d %ld %ld\n",id,confs,skipped);map<P,int> hi;for(int i=0;i<n;i++)hi[X[i]]=i;map<P,int> yi;VP Y;for(P x:X)for(int e=0;e<4;e++){P y=nb(x,e);if(!hi.count(y)&&!yi.count(y)){yi[y]=Y.size();Y.push_back(y);}}
  int ny=Y.size();maxY=max(maxY,ny);map<P,unsigned> zm;vector<pair<int,int>> yy;vector<int> nz(ny,0);
  for(int i=0;i<ny;i++)for(int e=0;e<4;e++){P z=nb(Y[i],e);if(hi.count(z))continue;auto it=yi.find(z);if(it!=yi.end()){if(it->second>i)yy.push_back({i,it->second});}else{zm[z]|=1u<<i;nz[i]++;}}
  VP Zl;vector<unsigned> zk;map<P,int> zi;for(auto&q:zm){zi[q.first]=Zl.size();Zl.push_back(q.first);zk.push_back(q.second);}int nZ=Zl.size();
  set<pair<int,int>> zzs;for(auto&q:yy)for(int e=0;e<4;e++){P a=nb(Y[q.first],e),b=nb(Y[q.second],e);if(a==Y[q.second]||b==Y[q.first])continue;auto A=zi.find(a),B=zi.find(b);if(A!=zi.end()&&B!=zi.end())zzs.insert({min(A->second,B->second),max(A->second,B->second)});}
  vector<pair<int,int>> zz(zzs.begin(),zzs.end());
  auto ymask=[&](P h){unsigned m=0;for(int e=0;e<4;e++){auto it=yi.find(nb(h,e));if(it!=yi.end())m|=1u<<it->second;}return m;};
  auto holes=[&](P s){int m=0;for(int e=0;e<4;e++)m+=hi.count(nb(s,e));return m;};
  vector<double> dvs;struct H{int xi,mx;unsigned sm,hm;bool lowok;int dv;};struct E{int m;unsigned cm,ym;int type;vector<H> h;};vector<E> El(ny);// type: 0 no star possible 1 straight 2 turn
  for(int i=0;i<ny;i++){E&q=El[i];P y=Y[i];q.m=holes(y);q.cm=0;q.type=0;q.ym=ymask(y);VP hs;for(int e=0;e<4;e++){P x=nb(y,e);if(!hi.count(x))continue;hs.push_back(x);q.cm|=ymask(x)&~(1u<<i);H t;t.xi=hi[x];t.mx=holes(x);t.sm=ymask(x)&~(1u<<i);t.hm=0;t.lowok=false;
     if(t.mx==1){P h;for(int f=0;f<4;f++)if(hi.count(nb(x,f)))h=nb(x,f);t.hm=ymask(h);bool straight=dist(h,y)>1.9;P w(y.first+h.first-x.first,y.second+h.second-x.second);t.lowok=(straight||!hi.count(w))&&(q.m==1&&holes(h)==1);}
     double d=0;for(P h:X)if(h!=x)d+=vs(dist(h,y))-vs(dist(h,x));t.dv=dvs.size();dvs.push_back(d);q.h.push_back(t);}
   if(q.m==2&&(holes(hs[0])==0&&holes(hs[1])==0)){if(dist(hs[0],hs[1])>1.9)q.type=1;else{P w(hs[0].first+hs[1].first-y.first,hs[0].second+hs[1].second-y.second);q.type=hi.count(w)?0:2;}}}
  // p tables: index [dv][q+7][Mclass 0..4 -> 1,2,3,4,contested][param]
  int nd=dvs.size();vector<double> tab((size_t)nd*15*5*np);auto T=[&](int d,int q,int M)->double*{return &tab[((size_t)(d*15+q+7)*5+M)*np];};
  for(int d=0;d<nd;d++)for(int q=-7;q<=7;q++)for(int M=0;M<5;M++)for(int k=0;k<np;k++){double De=pr[k].J/2*q+pr[k].V*dvs[d];T(d,q,M)[k]=pw(pr[k],De,M<4?Mt[M+1]:Mc);}
  int a=0;double co=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){double r=dist(X[i],X[j]);co+=1/r;if(r<1.01)a++;}
  vector<double> st(np);for(int k=0;k<np;k++)st[k]=pr[k].J/2*(4*n-a)+pr[k].V*co-n*(1.75*pr[k].J+pr[k].V/2-pr[k].lam);
  vector<double> pay((size_t)ny*5*np);vector<int> low0(ny);vector<double> val(np);
  for(unsigned d=0;d<(1u<<(ny-1));d++){ // global flip: last Y spin is 0
   int byy=0;for(auto&q:yy)byy+=((d>>q.first)^(d>>q.second))&1;vector<int> br0(ny);unsigned full=(1u<<ny)-1;
   for(int i=0;i<ny;i++){int s=(d>>i)&1;unsigned D=s?d:(~d&full);/* D: Y electrons with the same spin label as i */ E&q=El[i];br0[i]=__builtin_popcount(q.ym&~D);low0[i]=0;bool cont=q.cm&D;
    for(int t=br0[i];t<=br0[i]+nz[i];t++){double*pp=&pay[((size_t)i*5+t)*np];for(int k=0;k<np;k++)pp[k]=0;
     if(q.type&&t==2&&!cont){for(int k=0;k<np;k++)pp[k]=q.type==1?pr[k].us:pr[k].ut;}
     else for(H&h:q.h){int same=__builtin_popcount(h.sm&D);bool star=t==0&&h.mx==1&&same==2&&h.lowok&&(h.hm&~D)==0;if(star){low0[i]|=1<<h.xi;continue;}
       int Q=same-t-(q.m-1-h.mx);int M,sg=Q?(Q>0?1:-1):(dvs[h.dv]>1e-12?1:(dvs[h.dv]<-1e-12?-1:0));if(sg<0){M=q.m;if(M==2&&t==2&&cont)M=5;}else if(sg>0){M=1+h.mx;if(M==2&&same==2&&(t>0||(h.hm&~D)))M=5;}else M=1;
       double*tt=T(h.dv,Q,M-1);for(int k=0;k<np;k++)pp[k]+=tt[k];}
     }
    for(int t=br0[i]+nz[i]-1;t>=br0[i];t--){double*pp=&pay[((size_t)i*5+t)*np];for(int k=0;k<np;k++){double w=pp[k+np]-pr[k].J/2;if(w>pp[k]){if(w>pp[k]+1e-9)mono=false;pp[k]=w;}}}}
   // lower bound without the outer spins; skip if it is above cut at every parameter point
   {int lows=0;for(int i=0;i<ny;i++)if(br0[i]==0)lows|=low0[i];int nl=__builtin_popcount(lows);bool skip=true;for(int k=0;k<np&&skip;k++){double v=st[k]+pr[k].J/2*byy-pr[k].lam*nl;for(int i=0;i<ny;i++)v-=pay[((size_t)i*5+br0[i])*np+k];if(v<cut*pr[k].J)skip=false;else lbmin[k]=min(lbmin[k],v);}if(skip){skipped++;continue;}}
   // outer spins: 0/1 where the Y neighbours agree (value forced there by the monotonicity), 2 = to be enumerated
   static int dz[64],en[64];int ne=0;for(int j=0;j<nZ;j++){bool a0=zk[j]&~d,a1=zk[j]&d;dz[j]=a0&&a1?2:(a1?1:0);}
   {static bool fr[64];for(int j=0;j<nZ;j++)fr[j]=dz[j]==2;for(auto&q:zz)if(dz[q.first]<2&&dz[q.second]<2&&dz[q.first]!=dz[q.second])fr[q.first]=fr[q.second]=true;
    bool ch=true;while(ch){ch=false;for(auto&q:zz)if(fr[q.first]!=fr[q.second]){fr[q.first]=fr[q.second]=true;ch=true;}}for(int j=0;j<nZ;j++)if(fr[j])en[ne++]=j;}
   maxE=max(maxE,ne);
   for(unsigned c=0;c<(1u<<ne);c++){confs++;int bz=0;int t[24];for(int i=0;i<ny;i++)t[i]=br0[i];for(int j=0;j<ne;j++){int v=c>>j&1;dz[en[j]]=v;unsigned bad=v?zk[en[j]]&~d:zk[en[j]]&d;bz+=__builtin_popcount(bad);while(bad){int i=__builtin_ctz(bad);bad&=bad-1;t[i]++;}}
    int hz=0;for(auto&q:zz)hz+=dz[q.first]!=dz[q.second];
    int lows=0;for(int i=0;i<ny;i++)if(t[i]==0)lows|=low0[i];int nl=__builtin_popcount(lows);
    for(int k=0;k<np;k++)val[k]=st[k]+pr[k].J/2*(byy+bz+0.5*hz)-pr[k].lam*nl;
    for(int i=0;i<ny;i++){double*pp=&pay[((size_t)i*5+t[i])*np];for(int k=0;k<np;k++)val[k]-=pp[k];}
    for(int k=0;k<np;k++){if(val[k]<best[k]-1e-12){best[k]=val[k];string s;char b[40];for(P p:X){snprintf(b,40,"(%d,%d)",p.first,p.second);s+=b;}s+=" F";for(int i=0;i<ny;i++)if(d>>i&1){snprintf(b,40,"(%d,%d)",Y[i].first,Y[i].second);s+=b;}arg[k]=s;}if(val[k]>1e-4&&val[k]<second[k])second[k]=val[k];}}}
 }
 printf("skipped=%ld (bound >= %.3f J) ",skipped,cut);printf("n=%d shapes=%zu part %d/%d spin patterns=%ld maxY=%d maxE=%d monotone=%s\n",n,cur.size(),part,parts,confs,maxY,maxE,mono?"yes":"NO");
 for(int k=0;k<np;k++)printf("  J=%.3f V=%.4f lam=%.5f us=%.4f ut=%.4f %s min=%.6f next=%.4f skipbound=%.3f %s\n",pr[k].J,pr[k].V,pr[k].lam,pr[k].us,pr[k].ut,pr[k].as?"SLOPE":"",best[k],second[k],lbmin[k],arg[k].c_str());}
