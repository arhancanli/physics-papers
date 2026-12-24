// norm_two.cpp l k l k ... - the norm bound for the lattices L(l,k), patch of 13 triangles, program two: every pair of coverings is followed along its strands.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <vector>
using namespace std; typedef pair<int,int> P;                                   // points of the triangular lattice; (a+b) mod 3 = 0, 1: vertices, 2: centres of hexagons
static int cls(P p){ return (((p.first+p.second)%3)+3)%3; }
static const P S6[6]={{1,0},{1,1},{0,1},{-1,0},{-1,-1},{0,-1}};
struct Edge{ int a,b; };
int main(int c,char**v){
  for(int q=1;q+1<c;q+=2){ int l=atoi(v[q]),k=atoi(v[q+1]); P w(0,0); vector<P> H,V; for(auto s:S6)if(cls(s)==2)H.push_back(s);
    for(P h:H)for(auto s:S6){ P u(h.first+s.first,h.second+s.second); if(cls(u)==2)return 3; if(find(V.begin(),V.end(),u)==V.end())V.push_back(u); } int n=V.size(); if(H.size()!=3||n!=13)return 3;
    auto ix=[&](P p){ auto i=find(V.begin(),V.end(),p); return i==V.end()?-1:int(i-V.begin()); }; vector<Edge> E; vector<vector<int>> at(n);
    for(int i=0;i<n;i++)for(auto s:S6){ P u(V[i].first+s.first,V[i].second+s.second); if(cls(u)==2)continue; int j=ix(u); if(j<0){ at[i].push_back(E.size()); E.push_back({i,-1}); } else if(i<j){ at[i].push_back(E.size()); at[j].push_back(E.size()); E.push_back({i,j}); } }
    int m=E.size(),W=ix(w); if(m!=24)return 3; int N=E[at[W][0]].a==W?E[at[W][0]].b:E[at[W][0]].a;
    // coverings: bit e = the end spin at a is paired in its triangle; at b the opposite for odd l, the same for even l
    auto used=[&](unsigned p,int x,int e){ int s=p>>e&1; return E[e].a==x?s:((l&1)?!s:s); }; unsigned legmask=0; for(int e=0;e<m;e++)if(E[e].b<0)legmask|=1u<<e;
    map<unsigned,vector<unsigned>> cov; for(unsigned p=0;p<(1u<<m);p++){ bool ok=true; for(int x=0;x<n&&ok;x++){ int s=0; for(int e:at[x])s+=used(p,x,e); ok=!(s&1); } if(ok)cov[p&legmask].push_back(p); }
    if(cov.size()!=256)return 3; for(auto&z:cov)if(z.second.size()!=8)return 3;
    unsigned r0=cov.begin()->second[0]; set<unsigned> X; for(auto&z:cov)for(unsigned p:z.second)X.insert(p^r0);
    double A=0,B=0,A0=0,B0=0;
    for(unsigned x:X){ if(!x)continue; double best=0;
      for(auto&z:cov){ double sum=0;
        for(unsigned p:z.second){ unsigned d=p^x,rest=x; int bonds=0,loops=0,caps=0;
          while(rest){ int e=-1; for(int f=0;f<m;f++)if((rest>>f&1)&&E[f].b<0){ e=f; break; } bool open=e>=0; if(!open)e=__builtin_ctz(rest); int e0=e,y=E[e].a; rest&=~(1u<<e); bonds+=l-1; bool first=used(p,y,e);
            while(true){ int f=-1; for(int g:at[y])if(g!=e&&(x>>g&1))f=g; int s1=0,s2=0; for(int g:at[y]){ s1+=used(p,y,g); s2+=used(d,y,g); } bonds+=(2*k+1)*((s1+s2)/2);
              if(f==e0&&!open){ loops++; break; } rest&=~(1u<<f); bonds+=l-1; if(E[f].b<0){ if(used(p,y,f)==first)caps++; break; } y=E[f].a==y?E[f].b:E[f].a; e=f; } }
          sum+=pow(2.,loops-bonds*.5+caps*.5); }
        best=max(best,sum/8); }
      bool tw=false,tn=false; for(int e:at[W])tw|=x>>e&1; for(int e:at[N])tn|=x>>e&1; (tw?A0:B0)+=best; if(!tn)(tw?A:B)+=best; }
    double e1=A/(1-B),e0=A0/(1-B0),f=2*e1/(1+e1),f0=2*e0/(1+e0);
    printf("RESULT norm l %d k %d: eta %.5f 31f %.4f | nothing closed: eta0 %.5f 31f0 %.4f %s\n",l,k,e1,31*f,e0,31*f0,B0<1&&31*f<1&&31*f0<1?"OK":"FAIL"); fflush(stdout); }
}
