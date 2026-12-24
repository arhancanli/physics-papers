// Floating point, program one. Energy <P_g> of the state with two unpaired spins (triangles v,u; reference spins q,q')
// on an a x b torus of cells of the star lattice. Method: Phi = (V_g^v x 1) x; the label density N of the surroundings, the forms
// rho_g, rho_g^v and M = V_g^* V_g^v are computed by following singlet strands as 2x2 matrices; <Pi_g> = tr(M^* rho_g^-1 M N)/tr(rho_g^v N).
// Usage: pair_energy_one a b v u   (vertex number 2*(x+a*y)+type)
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cmath>
#include <queue>
#include <algorithm>
using namespace std;
typedef vector<double> Vd; int a,b,NV,NE;
int A_(int x,int y){return 2*(((x%a)+a)%a+a*(((y%b)+b)%b));} int B_(int x,int y){return A_(x,y)+1;}
vector<int> eA,eB; int ed(int v,int j){ if(v%2==0)return 3*(v/2)+j; int c=v/2,x=c%a,y=c/a; int w=j==0?A_(x,y):j==1?A_(x+1,y):A_(x,y+1); return 3*(w/2)+j;}
int sp(int v,int e){return 2*e+(v%2);}
// a layer: for every node partner code: >=0 node, -1 none, <=-10: endpoint -(10+i); fre[node]=i: the node itself is the free label spin i
struct L{ vector<int> p; vector<signed char> s; int ep[7]; signed char es[7]; int fr[7]; vector<int> fre; int code; // code = set of legs
  L(int n):p(n,-1),s(n,1),fre(n,-1),code(0){for(int i=0;i<7;i++)ep[i]=fr[i]=-1;}
  void bond(int x,int y){p[x]=y;p[y]=x;s[x]=1;s[y]=-1;}         // singlet oriented x->y
  void endb(int i,int y,int sg){ep[i]=y;es[i]=sg;p[y]=-(10+i);s[y]=-sg;} // endpoint i -> y if sg=1
  void fr_(int i,int x){fr[i]=x;fre[x]=i;} };
struct S{int l1,i1,l2,i2; double c; bool eps;};
// overlap of two layers; list of strands, factor of the loops
double strands(const L*l[2],vector<int>&mark,int&stamp,const vector<int>&nodes,vector<S>&out){ stamp++; out.clear(); bool seen[2][7]={{0}}; double f=1; const double h=sqrt(.5);
  for(int k=0;k<2;k++)for(int i=0;i<7;i++){ if(seen[k][i]||(l[k]->ep[i]<0&&l[k]->fr[i]<0))continue; seen[k][i]=true; int cur,lay=k,r=0;double c=1;
      if(l[k]->fr[i]>=0)cur=l[k]->fr[i]; else {cur=l[k]->ep[i];c=l[k]->es[i];r=1;}
      while(true){ mark[cur]=stamp; lay^=1; const L&q=*l[lay]; if(q.fre[cur]>=0){int j=q.fre[cur];seen[lay][j]=true;out.push_back({k,i,lay,j,c,false});break;}
        c*=q.s[cur]; r++; int n=q.p[cur]; if(n<=-10){int j=-n-10;seen[lay][j]=true;out.push_back({k,i,lay,j,c,false});break;} if(n<0){printf("BAD\n");exit(1);} cur=n; mark[cur]=stamp; }
      S&o=out.back(); o.eps=r&1; int m=r/2; if(m&1)o.c=-o.c; for(int t=0;t<r;t++)o.c*=h; }
  for(int x0:nodes){ if(mark[x0]==stamp)continue; int cur=x0,r=0;double c=1; do{ mark[cur]=stamp; c*=l[0]->s[cur]; cur=l[0]->p[cur]; mark[cur]=stamp; c*=l[1]->s[cur]; cur=l[1]->p[cur]; r+=2;}while(cur!=x0); if((r/2)&1)c=-c; for(int t=0;t<r;t++)c*=h; f*=2*c; }
  return f; }
const int P3[8]={1,3,9,27,81,243,729,2187};
void add(Vd&T,int n1,int n2,const vector<S>&st,double f){ int m=st.size(); for(int z=0;z<(1<<m);z++){ double c=f; int cd[2]={0,0}; for(int t=0;t<m;t++){ const S&o=st[t]; int s1=(z>>t)&1,s2=o.eps?1-s1:s1; c*=o.c*(o.eps&&s1?-1:1); cd[o.l1]+=P3[o.i1]*(1+s1); cd[o.l2]+=P3[o.i2]*(1+s2);} T[(size_t)cd[0]*n2+cd[1]]+=c; } (void)n1; }
int main(int argc,char**w){ a=atoi(w[1]);b=atoi(w[2]);int v0=atoi(w[3]),u0=atoi(w[4]);NV=2*a*b;NE=3*a*b; eA.resize(NE);eB.resize(NE);
 for(int c=0;c<NV;c+=2)for(int j=0;j<3;j++)eA[ed(c,j)]=c; for(int c=1;c<NV;c+=2)for(int j=0;j<3;j++)eB[ed(c,j)]=c;
 vector<int> dist(NV,-1);queue<int>Q;dist[v0]=0;Q.push(v0);while(!Q.empty()){int x=Q.front();Q.pop();for(int j=0;j<3;j++){int e=ed(x,j),y=eA[e]==x?eB[e]:eA[e];if(dist[y]<0){dist[y]=dist[x]+1;Q.push(y);}}}
 int NN=2*NE+2; vector<int> mark(NN,0);int stamp=0; double tot=0; bool all=true; printf("torus %dx%d, spins %d, dist(v,u)=%d\n",a,b,2*NE,dist[u0]);
 for(int sw=0;sw<2;sw++){int v=sw?u0:v0,u=sw?v0:u0; for(int fy=0;fy<b;fy++)for(int fx=0;fx<a;fx++){ int F[6]={A_(fx,fy),B_(fx,fy),A_(fx+1,fy),B_(fx+1,fy-1),A_(fx+1,fy-1),B_(fx,fy-1)};
  if(find(F,F+6,v)==F+6)continue; if(find(F,F+6,u)!=F+6){printf("face contains both, skipped\n");all=false;continue;}
  vector<char> in(NV,0);for(int x:F)in[x]=1; vector<int> kind(NE,0),legid(NE,-1);vector<int> inner,legs,env; for(int e=0;e<NE;e++){int k=in[eA[e]]+in[eB[e]];kind[e]=k;if(k==2)inner.push_back(e);else if(k==1){legid[e]=legs.size();legs.push_back(e);}else env.push_back(e);} if(inner.size()!=6||legs.size()!=6){printf("not embedded\n");return 1;}
  int q=2*NE,qq=2*NE+1; vector<int> rnod,enod; for(int e:inner){rnod.push_back(2*e);rnod.push_back(2*e+1);}for(int e:legs){rnod.push_back(2*e);rnod.push_back(2*e+1);} for(int e:env){enod.push_back(2*e);enod.push_back(2*e+1);} enod.push_back(qq);
  auto tri=[&](L&l,int x,int j1,int j2){ if((j1+1)%3!=j2)swap(j1,j2); l.bond(sp(x,ed(x,j1)),sp(x,ed(x,j2))); };
  // region coverings, mode 0: no defect, 1: defect v with q as a node, 2: defect v with q as endpoint 6
  auto region=[&](int mode){ vector<L> R; for(int z=0;z<4096;z++){ vector<char> D(NE,0); for(int t=0;t<6;t++){D[inner[t]]=(z>>t)&1;D[legs[t]]=(z>>(6+t))&1;} bool ok=true; for(int x:F){int d=0;for(int j=0;j<3;j++)d+=D[ed(x,j)]; if(mode&&x==v)ok&=d==1;else ok&=(d==0||d==2);} if(!ok)continue;
     L l(NN); for(int e:inner)if(!D[e])l.bond(2*e,2*e+1); for(int t=0;t<6;t++){int e=legs[t];if(!D[e])l.bond(2*e,2*e+1);else{int out=in[eA[e]]?2*e+1:2*e;l.fr_(t,out);l.code|=1<<t;}}
     for(int x:F){int js[3],m=0;for(int j=0;j<3;j++)if(D[ed(x,j)])js[m++]=j; if(m==2)tri(l,x,js[0],js[1]); if(m==1){int n=sp(x,ed(x,js[0])); if(mode==1)l.bond(n,q);else l.endb(6,n,-1);} } R.push_back(l);} return R; };
  vector<L> R0=region(0),R1=region(1),R2=region(2); vector<int> rn1=rnod;rn1.push_back(q); vector<S> st; const int n=729;
  Vd r0(n*n,0),r1(n*n,0),M(n*3*n,0); for(auto&x:R0)for(auto&y:R0){const L*l[2]={&x,&y};double f=strands(l,mark,stamp,rnod,st);add(r0,n,n,st,f);} for(auto&x:R1)for(auto&y:R1){const L*l[2]={&x,&y};double f=strands(l,mark,stamp,rn1,st);add(r1,n,n,st,f);} for(auto&x:R0)for(auto&y:R2){const L*l[2]={&x,&y};double f=strands(l,mark,stamp,rnod,st);add(M,n,3*n,st,f);}
  // surroundings
  vector<int> vs; for(int x=0;x<NV;x++)if(!in[x])vs.push_back(x); vector<int> es=legs; es.insert(es.end(),env.begin(),env.end()); vector<int> left(NV,3),deg(NV,0); vector<char> D(NE,0); vector<L> E;
  auto good=[&](int x){ if(in[x])return true; int t=x==u; if(deg[x]>(t?1:2))return false; return left[x]>0||(t?deg[x]==1:deg[x]!=1); };
  auto rec=[&](auto&&self,size_t k)->void{ if(k==es.size()){ L l(NN); for(int e:env)if(!D[e])l.bond(2*e,2*e+1); for(int t=0;t<6;t++)if(D[legs[t]])l.code|=1<<t;
       for(int x:vs){int js[3],m=0;for(int j=0;j<3;j++)if(D[ed(x,j)])js[m++]=j; if(m==0)continue; int e1=ed(x,js[0]); if(m==1){ if(legid[e1]>=0)l.endb(legid[e1],qq,1);else l.bond(sp(x,e1),qq);continue;} int j1=js[0],j2=js[1]; if((j1+1)%3!=j2)swap(j1,j2); int f1=ed(x,j1),f2=ed(x,j2); if(legid[f1]>=0&&legid[f2]>=0){printf("two legs at one vertex\n");exit(1);} if(legid[f1]>=0)l.endb(legid[f1],sp(x,f2),1); else if(legid[f2]>=0)l.endb(legid[f2],sp(x,f1),-1); else l.bond(sp(x,f1),sp(x,f2)); }
       E.push_back(l); return; }
     int e=es[k]; for(int s=0;s<2;s++){ D[e]=s; left[eA[e]]--;left[eB[e]]--;deg[eA[e]]+=s;deg[eB[e]]+=s; if(good(eA[e])&&good(eB[e]))self(self,k+1); left[eA[e]]++;left[eB[e]]++;deg[eA[e]]-=s;deg[eB[e]]-=s; } D[e]=0; };
  rec(rec,0); Vd N(n*n,0); for(auto&x:E)for(auto&y:E){const L*l[2]={&x,&y};double f=strands(l,mark,stamp,enod,st);add(N,n,n,st,f);}
  double norm=0;for(int i=0;i<n*n;i++)norm+=r1[i]*N[i];
  vector<int> ev; for(int i=0;i<n;i++)if(r0[i*n+i]>0)ev.push_back(i); int m=ev.size(); Vd C(m*m); for(int i=0;i<m;i++)for(int j=0;j<m;j++)C[i*m+j]=r0[ev[i]*n+ev[j]];
  for(int j=0;j<m;j++){for(int k=0;k<j;k++)for(int i=j;i<m;i++)C[i*m+j]-=C[i*m+k]*C[j*m+k]; double d=C[j*m+j]; if(d<=0){printf("not positive\n");return 1;} d=sqrt(d);for(int i=j;i<m;i++)C[i*m+j]/=d;}
  vector<int> od; for(int i=0;i<n;i++)if(r1[i*n+i]>0)od.push_back(i); int o=od.size(); double pg=0; Vd W(o*o); for(int j=0;j<o;j++)for(int k=0;k<o;k++)W[j*o+k]=r1[od[j]*n+od[k]]+(j==k?1e-10:0); for(int s=0;s<2;s++){ Vd X(m*o); for(int i=0;i<m;i++)for(int j=0;j<o;j++)X[i*o+j]=M[(size_t)ev[i]*3*n+od[j]+729*(1+s)]; for(int i=0;i<m;i++){for(int k=0;k<i;k++){double c=C[i*m+k];if(c!=0)for(int j=0;j<o;j++)X[i*o+j]-=c*X[k*o+j];}for(int j=0;j<o;j++)X[i*o+j]/=C[i*m+i];} for(int j=0;j<o;j++)for(int k=0;k<o;k++){double nn=N[od[j]*n+od[k]];double t=0;for(int i=0;i<m;i++)t+=X[i*o+j]*X[i*o+k];W[j*o+k]-=t;pg+=t*nn;} }
  double mp=1e9; for(int j=0;j<o;j++){for(int k=0;k<j;k++)for(int i=j;i<o;i++)W[i*o+j]-=W[i*o+k]*W[j*o+k]; double d=W[j*o+j]; mp=min(mp,d); if(d<=0)break; d=sqrt(d);for(int i=j;i<o;i++)W[i*o+j]/=d;} // control: rho^v - M^* rho^-1 M >= 0
  printf("  face (%d,%d) at %s: even labels %d, odd labels %d, coverings outside %zu, norm^2 %.4f, control pivot %.2e, <P_g> = %.6f\n",fx,fy,sw?"u":"v",m,o,E.size(),norm,mp,1-pg/norm); fflush(stdout); tot+=1-pg/norm; } }
 printf("RESULT torus %dx%d dist %d energy of the pair %.6f%s\n",a,b,dist[u0],tot,all?"":" (incomplete)"); }
