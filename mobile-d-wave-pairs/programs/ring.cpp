// Finite check of the ring facts used in the annulus lemma (they are proved by hand for every m in the paper; this is a test). For m = 5 to 20 and every relative vector r of two holes
// with |r|_1 <= 2m+5: dist = smallest l1 distance to a hole; inner = {dist <= m-1}; O = unbounded component of the complement; G = {x in O: dist = m or m+1} with the bonds whose
// nearer end has dist = m. (1) G has 1 component for |r|_1 <= 2m+2, otherwise 2; (2) sites with dist >= m outside O ("pockets") have dist m from BOTH holes; (3) after each of the 8 hops every
// component of the new G meets the old G and the reverse; (4) a site that is in O on one side of the hop only lies in G on that side; a site of O with dist >= m+2 stays in O.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;const int W=70,N=2*W+1;struct Pic{vector<int> d1,d2;vector<char> O;vector<int> g;int nc;};
int id(int x,int y){return (x+W)*N+y+W;}const int ex[4]={1,-1,0,0},ey[4]={0,0,1,-1};
Pic make(int a,int b,int m){Pic p;p.d1.assign(N*N,0);p.d2=p.d1;p.O.assign(N*N,0);p.g.assign(N*N,-1);for(int x=-W;x<=W;x++)for(int y=-W;y<=W;y++)p.d1[id(x,y)]=abs(x)+abs(y),p.d2[id(x,y)]=abs(x-a)+abs(y-b);auto D=[&](int i){return min(p.d1[i],p.d2[i]);};
 vector<int> s={0};p.O[0]=1;while(!s.empty()){int i=s.back();s.pop_back();int x=i/N,y=i%N;for(int e=0;e<4;e++){int X=x+ex[e],Y=y+ey[e];if(X<0||Y<0||X>=N||Y>=N)continue;int j=X*N+Y;if(!p.O[j]&&D(j)>=m){p.O[j]=1;s.push_back(j);}}}
 p.nc=0;for(int i=0;i<N*N;i++)if(p.O[i]&&D(i)<=m+1&&p.g[i]<0){p.g[i]=p.nc;s={i};while(!s.empty()){int k=s.back();s.pop_back();int x=k/N,y=k%N;for(int e=0;e<4;e++){int j=(x+ex[e])*N+y+ey[e];if(p.O[j]&&D(j)<=m+1&&p.g[j]<0&&min(D(k),D(j))==m){p.g[j]=p.nc;s.push_back(j);}}}p.nc++;}return p;}
int main(){long bad[4]={0,0,0,0},cases=0,pockets=0;for(int m=5;m<=20;m++)for(int a=0;a<=2*m+5;a++)for(int b=0;b<=a;b++){if(a+b<1||a+b>2*m+5)continue;Pic p=make(a,b,m);cases++;auto D=[&](const Pic&q,int i){return min(q.d1[i],q.d2[i]);};if(p.nc!=(a+b<=2*m+2?1:2))bad[0]++;bool pk=false;
  for(int i=0;i<N*N;i++)if(D(p,i)>=m&&!p.O[i]){pk=true;if(p.d1[i]!=m||p.d2[i]!=m)bad[1]++;}pockets+=pk;
  for(int dx=-1;dx<2;dx++)for(int dy=-1;dy<2;dy++){if((!dx&&!dy)||(a+dx==0&&b+dy==0))continue;Pic q=make(a+dx,b+dy,m);vector<char> u(p.nc,0),v(q.nc,0);for(int i=0;i<N*N;i++){if(p.g[i]>=0&&q.g[i]>=0)u[p.g[i]]=v[q.g[i]]=1;if(p.O[i]&&!q.O[i]&&p.g[i]<0)bad[3]++;if(!p.O[i]&&q.O[i]&&q.g[i]<0)bad[3]++;if(p.O[i]&&D(p,i)>=m+2&&!q.O[i])bad[3]++;}
   for(char z:u)if(!z)bad[2]++;for(char z:v)if(!z)bad[2]++;}}
 printf("m = 5 to 20: %ld relative vectors, %ld with pockets, failures of (1)-(4): %ld %ld %ld %ld\nRING CHECK %s\n",cases,pockets,bad[0],bad[1],bad[2],bad[3],bad[0]+bad[1]+bad[2]+bad[3]?"FAILED":"PASSED");}
