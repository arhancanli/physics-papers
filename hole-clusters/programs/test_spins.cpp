// Test of the row inequality with ordinary spins on the torus with 64x64 sites. phi is read from a file of functions/ (integers g, u). A configuration = spin +-1 or hole on every site;
// broken bond = two neighbouring electrons with EQUAL spin; hop = the electron moves with its spin. phi(c) = u if the set of electrons that disagree with one of the two Neel patterns, together
// with the holes, is in the table up to translations and the 8 symmetries, else g[a][min(b,60)]. Simulated annealing MAXIMISES R(c) = sum over hops phi(c')/(w(c) phi(c)); the claim needs R <= 1.
// Before that: all table entries, relative to both patterns, also across the seam of the torus, with everything one and two hops away.      usage: test_spins FILE runs steps seed
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <string>
#include <unordered_map>
#include <algorithm>
#include <random>
#include <cstring>
using namespace std;typedef pair<int,int> P;const int L=64;static signed char S[L*L];static int X(int s){return s%L;}static int Y(int s){return s/L;}static int nb(int s,int d){int x=X(s),y=Y(s);if(d==0)x=(x+1)%L;if(d==1)y=(y+1)%L;if(d==2)x=(x+L-1)%L;if(d==3)y=(y+L-1)%L;return y*L+x;}
static int wrap(int a){a%=L;if(a<0)a+=L;return a>=L/2?a-L:a;}static int neel(int s){return (X(s)+Y(s))&1?-1:1;}static P sy(int s,P p){int x=p.first,y=p.second;if(s&1)x=-x;if(s&2)y=-y;if(s&4)swap(x,y);return P(x,y);}
static string canon(const vector<P>&H,const vector<P>&F){string best;for(int s=0;s<8;s++){vector<P> h,f;for(P p:H)h.push_back(sy(s,p));sort(h.begin(),h.end());P o=h[0];string k;for(P p:h){k+=(char)(p.first-o.first+64);k+=(char)(p.second-o.second+64);}for(P p:F){P q=sy(s,p);f.push_back(P(q.first-o.first,q.second-o.second));}sort(f.begin(),f.end());for(P p:f){k+=(char)(p.first+64);k+=(char)(p.second+64);}if(!s||k<best)best=k;}return best;}
static double g[3][61];static unordered_map<string,double> U;static size_t mf=0;static vector<pair<vector<P>,vector<P>>> TE;static int H[3];static double J,K,cl;
static int bondsAt(int s){int b=0;if(!S[s])return 0;for(int d=0;d<4;d++){int z=nb(s,d);b+=S[z]&&S[z]==S[s];}return b;}
static int total(){int b=0;for(int s=0;s<L*L;s++)if(S[s])for(int d=0;d<2;d++){int z=nb(s,d);b+=S[z]&&S[z]==S[s];}return b;}
static int na(){int a=0;for(int i=0;i<3;i++)for(int j=0;j<i;j++)for(int d=0;d<4;d++)a+=nb(H[i],d)==H[j];return a;}
static bool tab;static double phi(int b,const vector<int>*dis){double v=g[na()][min(b,60)];tab=false;for(int q=0;q<2;q++)if(dis[q].size()<=mf){vector<P> h,f;for(int i=0;i<3;i++)h.push_back(P(wrap(X(H[i])-X(H[0])),wrap(Y(H[i])-Y(H[0]))));for(int s:dis[q])f.push_back(P(wrap(X(s)-X(H[0])),wrap(Y(s)-Y(H[0]))));auto it=U.find(canon(h,f));if(it!=U.end()){tab=true;return it->second;}}return v;}
static int far_;static double rowRatio(int b,double*slack=0){static vector<int> dis[2];for(auto&z:dis)z.clear();size_t cap=mf+2;for(int s=0;s<L*L&&(dis[0].size()<=cap||dis[1].size()<=cap);s++)if(S[s]){int q=S[s]==neel(s)?1:0;if(dis[q].size()<=cap)dis[q].push_back(s);}
  double p0=phi(b,dis);double w=J*b/2+K*(12-na())/4-cl,t=0;for(int i=0;i<3;i++)for(int d=0;d<4;d++){int x=H[i],y=nb(x,d);if(!S[y])continue;int b1=b-bondsAt(y);signed char s=S[y];S[y]=0;S[x]=s;b1+=bondsAt(x);H[i]=y;vector<int> d2[2];for(int q=0;q<2;q++){d2[q]=dis[q];if(dis[q].size()<=cap){auto it=find(d2[q].begin(),d2[q].end(),y);if(it!=d2[q].end())d2[q].erase(it);if((s==neel(x)?1:0)==q)d2[q].push_back(x);}}t+=phi(b1,d2);H[i]=x;S[x]=0;S[y]=s;}if(slack)*slack=w-t/p0;return t/(w*p0);}
int main(int ac,char**av){FILE*f=fopen(av[1],"r");static char l[1<<16];int jj,gg;long c;if(!f||fscanf(f,"J1000 %d g %d claim10000 %ld%*[^\n]\n",&jj,&gg,&c)!=3)return 1;for(int a=0;a<3;a++){if(fscanf(f," g %*d"))return 1;for(int b=0;b<=60;b++)if(fscanf(f,"%lf",&g[a][b])!=1)return 1;}fgets(l,sizeof l,f);
  while(fgets(l,sizeof l,f)){char*p=l;double u=strtod(p,&p);vector<P> h,q;bool semi=false;while(*p){if(*p==';'){semi=true;p++;continue;}if(*p==' '||*p=='\n'){p++;continue;}int x=strtol(p,&p,10);p++;int y=strtol(p,&p,10);(semi?q:h).push_back(P(x,y));}if(h.size()!=3)continue;mf=max(mf,q.size());U[canon(h,q)]=u;TE.push_back({h,q});}
  J=jj/1e3;K=J*(1+gg);cl=c/1e4;int runs=atoi(av[2]);long steps=atol(av[3]);mt19937 r(atoi(av[4]));auto R=[&](int n){return (int)(r()%n);};auto U01=[&](){return r()/4294967296.0;};double worst=0,wsl=1e9,hist[5]={0};long ev=0,ntab=0,viol=0;string wd;double wo[4]={0,0,0,0};
  double tw[3]={0,0,0};long tn[3]={0,0,0};for(size_t e=0;e<TE.size();e++)for(int pat=0;pat<2;pat++){int ox=e%3?0:63,oy=e%2?5:0;auto put=[&](P p){return ((p.second+oy+L)%L)*L+(p.first+ox+L)%L;};for(int s=0;s<L*L;s++)S[s]=pat?-neel(s):neel(s);for(P p:TE[e].second){int s=put(p);S[s]=-S[s];}for(int i=0;i<3;i++){H[i]=put(TE[e].first[i]);S[H[i]]=0;}
    auto rec=[&](auto&&self,int d)->void{double q=rowRatio(total());tn[d]++;tw[d]=max(tw[d],q);viol+=q>1+1e-9;if(d==2)return;for(int i=0;i<3;i++)for(int k=0;k<4;k++){int x=H[i],y=nb(x,k);if(!S[y])continue;signed char v=S[y];S[y]=0;S[x]=v;H[i]=y;self(self,d+1);H[i]=x;S[x]=0;S[y]=v;}};rec(rec,0);}
  printf("table entries on real spins across the seam: entries %ld largest ratio %.6f, one hop %ld %.6f, two hops %ld %.6f, violations %ld\n",tn[0],tw[0],tn[1],tw[1],tn[2],tw[2],viol);
  for(int run=0;run<runs;run++){int kind=run%6;for(int s=0;s<L*L;s++)S[s]=neel(s);if(kind==1)for(int s=0;s<L*L;s++)S[s]=(r()&1)?1:-1;if(kind==2)for(int s=0;s<L*L;s++)S[s]=1;if(kind==3){int a=R(60)+1;for(int s=0;s<L*L;s++)if(X(s)<a)S[s]=-S[s];}if(kind==4){int rr=R(12)+1;for(int s=0;s<L*L;s++)if(abs(X(s)-32)+abs(Y(s)-32)<=rr)S[s]=(R(2)?1:-1);}
    for(int i=0;i<3;i++){int s;do{int q=kind==5?8:3;s=((32+R(2*q+1)-q+L)%L)*L+(32+R(2*q+1)-q+L)%L;}while((i>0&&s==H[0])||(i>1&&s==H[1]));H[i]=s;}for(int i=0;i<3;i++)S[H[i]]=0;int b=total();double cur=rowRatio(b);
    for(long t=0;t<steps;t++){double T=0.03*(1-(double)t/steps)+1e-4;int m=R(10);signed char old[4];int at[4],n=0;int h0[3]={H[0],H[1],H[2]};auto set_=[&](int s,signed char v){old[n]=S[s];at[n++]=s;S[s]=v;};
      if(m<7){int i=R(3);int s=H[i];int k=R(3)+1;for(int j=0;j<k;j++)s=nb(s,R(4));if(!S[s])continue;b-=bondsAt(s);set_(s,-S[s]);b+=bondsAt(s);}
      else if(m<9){int i=R(3),y=nb(H[i],R(4));if(!S[y])continue;int x=H[i];signed char v=S[y];b-=bondsAt(y);set_(y,0);set_(x,v);b+=bondsAt(x);H[i]=y;}
      else {int i=R(3),y=nb(H[i],R(4));if(!S[y])continue;int x=H[i];b-=bondsAt(y);signed char v=S[y];set_(y,0);set_(x,U01()<.5?v:-v);b+=bondsAt(x);H[i]=y;}
      double sl,nw=rowRatio(b,&sl);ev++;ntab+=tab;
      if(nw>worst){worst=nw;char z[200];snprintf(z,sizeof z,"a %d b %d holes %d,%d %d,%d %d,%d kind %d",na(),b,X(H[0]),Y(H[0]),X(H[1]),Y(H[1]),X(H[2]),Y(H[2]),kind);wd=z;}
      int d1=1e9;for(int i=0;i<3;i++){int e=1e9;for(int j=0;j<3;j++)if(j!=i)e=min(e,abs(wrap(X(H[i])-X(H[j])))+abs(wrap(Y(H[i])-Y(H[j]))));if(d1>1e8||e>d1)d1=max(d1>1e8?0:d1,e);}int cls=d1>=4?(b<=8?2:3):(b<=8?0:1);wo[cls]=max(wo[cls],nw);
      viol+=nw>1+1e-9;if(nw>=cur||U01()<exp((nw-cur)/T))cur=nw;else{for(int i=0;i<3;i++)H[i]=h0[i];int k=n;while(k--)S[at[k]]=old[k];b=total();}}
    if(b!=total()){printf("bond bug\n");return 1;}}
  printf("%s J %g g %d claim %.4f table %zu: %ld spin configurations, violations %ld, largest ratio %.6f (%s); by class: linked b<=8 %.6f, linked b>8 %.6f, one or more far holes b<=8 %.6f, b>8 %.6f\n",strrchr(av[1],'/')?strrchr(av[1],'/')+1:av[1],J,gg,cl,U.size(),ev,viol,worst,wd.c_str(),wo[0],wo[1],wo[2],wo[3]);printf("RESULT %s\n",viol>0?"False":"True");return viol>0?2:0;}
