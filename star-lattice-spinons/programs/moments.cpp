// Moments. Two unpaired spins (odd triangles v,u with reference spins q,q') on an a x b torus of cells of the star lattice,
// exact double sum over coverings. Usage: moments a b v u (v = u: no unpaired spins). Vertex number 2*(x+a*y)+type.
// Floating point. Prints <S_q.S_x> summed per triangle (by graph distance from v), the sum rule, <S_q.S_q'>, and the vacuum control.
#include <cstdio>
#include <vector>
#include <cstdlib>
#include <cmath>
#include <queue>
using namespace std;
int a,b,V,E; vector<int> ea,eb;            // edge -> A vertex, B vertex
int vid(int t,int x,int y){return 2*(((x%a)+a)%a+a*(((y%b)+b)%b))+t;}
int inc[200][3];                            // edges at a vertex, anticlockwise
int main(int c,char**w){ a=atoi(w[1]); b=atoi(w[2]); int v=atoi(w[3]),u=atoi(w[4]); V=2*a*b;E=3*a*b;
 ea.resize(E);eb.resize(E);
 for(int x=0;x<a;x++)for(int y=0;y<b;y++){int k=3*(x+a*y);int A=vid(0,x,y);
  int B[3]={vid(1,x,y),vid(1,x-1,y),vid(1,x,y-1)};
  for(int j=0;j<3;j++){ea[k+j]=A;eb[k+j]=B[j];inc[A][j]=k+j;inc[B[j]][j]=k+j;}}
 // both types: order 0,1,2 is anticlockwise at A; at B the directions are opposite, so the same cyclic order
 auto site=[&](int z,int j){return 3*z+j;}; int S=3*V, q=S, q2=S+1, T=S+2;
 vector<int> jA(E),jB(E); for(int e=0;e<E;e++){for(int j=0;j<3;j++){if(inc[ea[e]][j]==e)jA[e]=j;if(inc[eb[e]][j]==e)jB[e]=j;}}
 bool pair_=(v!=u);
 // all D with prescribed parity at each vertex: recursion over vertices, degrees 0/2 (or exactly 1 at v,u)
 vector<vector<signed char>> cov; vector<signed char> D(E,-1);
 auto need=[&](int z){return pair_&&(z==v||z==u)?1:0;};
 // recursion on edges with check at complete vertices
 vector<int> left(V,3),deg(V,0);
 auto rec=[&](auto&&self,int e)->void{ if(e==E){cov.push_back(D);return;}
  for(int s=0;s<2;s++){ int A=ea[e],B=eb[e]; left[A]--;left[B]--;deg[A]+=s;deg[B]+=s;D[e]=s;
   auto ok=[&](int z){ if(deg[z]>2)return false; if(need(z)){if(deg[z]>1)return false; return left[z]>0||deg[z]==1;} return left[z]>0||deg[z]!=1;};
   if(ok(A)&&ok(B))self(self,e+1); left[A]++;left[B]++;deg[A]-=s;deg[B]-=s;}};
 rec(rec,0);
 int n=cov.size(); vector<vector<int>> par(n,vector<int>(T,-1)); vector<vector<signed char>> tail(n,vector<signed char>(T,0));
 auto bond=[&](int i,int x,int y){par[i][x]=y;par[i][y]=x;tail[i][x]=1;}; // oriented x->y
 for(int i=0;i<n;i++){ for(int e=0;e<E;e++)if(!cov[i][e])bond(i,site(ea[e],jA[e]),site(eb[e],jB[e]));
  for(int z=0;z<V;z++){ vector<int> js;for(int j=0;j<3;j++)if(cov[i][inc[z][j]])js.push_back(j);
   if(js.size()==1)bond(i,site(z,js[0]),z==v?q:q2);
   if(js.size()==2){int p=js[0],r=js[1]; if((p+1)%3==r)bond(i,site(z,p),site(z,r)); else bond(i,site(z,r),site(z,p));} } }
 vector<int> sites; for(int x=0;x<S;x++)sites.push_back(x); if(pair_){sites.push_back(q);sites.push_back(q2);}
 double Z=0; vector<double> C(T,0.0); vector<int> mark(T,-1); long stamp=0; int probe=pair_?q:0; long neg=0;
 for(int i=0;i<n;i++)for(int k=0;k<n;k++){ stamp++; double val=1;
  for(int s0:sites){ if(mark[s0]==stamp)continue; int x=s0; int cnt=0,sg=0; 
    do{ mark[x]=stamp; int y=par[i][x]; mark[y]=stamp; if(!tail[i][x])sg^=1; // D bond should run odd->even
        int z=par[k][y]; if(!tail[k][z])sg^=1; cnt++; x=z; }while(x!=s0);
    val*=(sg?-1.0:1.0)*pow(2.0,1-cnt); }
  // loop of the probe
  { int x=probe; if(val<0)neg++; Z+=val; do{ C[x]+=0.75*val; int y=par[i][x]; C[y]-=0.75*val; x=par[k][y]; }while(x!=probe); } }
 vector<int> dist(V,-1); int src=pair_?v:0; queue<int> Q; dist[src]=0;Q.push(src); while(!Q.empty()){int z=Q.front();Q.pop();for(int j=0;j<3;j++){int e=inc[z][j];int o=ea[e]==z?eb[e]:ea[e];if(dist[o]<0){dist[o]=dist[z]+1;Q.push(o);}}}
 int dm=0;for(int z=0;z<V;z++)dm=max(dm,dist[z]); vector<double> by(dm+1,0.0); vector<double> ab(dm+1,0.0); double tot=0;
 for(int z=0;z<V;z++)for(int j=0;j<3;j++){double c0=C[site(z,j)]/Z;tot+=c0;by[dist[z]]+=c0;ab[dist[z]]=max(ab[dist[z]],fabs(c0));}
 printf("torus %dx%d coverings %d norm2 %.6g negative pairs %ld\n",a,b,n,Z,neg);
 if(pair_){printf("dist(v,u)=%d  <Sq.Sq>=%.4f <Sq.Sq'>=%.6f  sum over spins=%.6f  total=%.2e\n",dist[u],C[q]/Z,C[q2]/Z,tot,(tot+(C[q]+C[q2])/Z));}
 else printf("vacuum: <S0.S0>=%.4f total=%.2e\n",C[0]/Z,tot);
 for(int d=0;d<=dm;d++)printf("  d=%d  sum of <Sq.Sx> over the triangles %.6f  largest %.6f\n",d,by[d],ab[d]);
}
