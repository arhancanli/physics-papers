// norm_table.cpp : table for norm_three.py, for the patch of three hexagons (13 triangles, 9 legs). Own geometry (cube coordinates of the honeycomb lattice).
// For all pairs of coverings D, D' of the patch: exponent e2 = 2*loops - pairs + caps (norm d^(e2/2) of the strand operator), leg patterns b, b', flags: differ at w, differ at n.
// Output lines: b b' class e2 count ; class 0: not through w, any n ; 1: through w, not n ; 2: through w and n ; 3: not through w, through n
#include <cstdio>
#include <vector>
#include <map>
#include <array>
#include <cstdint>
using namespace std; typedef array<int,3> P;
int main(){ // vertices of Hc: integer points x+y+z = 0 (A) or 1 (B); neighbours of A: one coordinate +1. w = (0,0,0). faces at w <-> pairs of directions.
  map<P,int> id; vector<P> V; auto add=[&](P p){ if(!id.count(p)){id[p]=V.size();V.push_back(p);} };
  add({0,0,0}); for(int i=0;i<3;i++){P p={0,0,0};p[i]++;add(p);} // w, three neighbours
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){P p={0,0,0};p[i]++;p[j]--;add(p);} // six second neighbours
  for(int k=0;k<3;k++){P p={1,1,1};p[k]=-1;add(p);} // opposite corners: (1,1,-1) etc., sum 1
  int nv=V.size(); if(nv!=13)return 1; vector<array<int,2>> E; vector<vector<int>> inc(nv);
  for(int v=0;v<nv;v++){int s=V[v][0]+V[v][1]+V[v][2]; for(int i=0;i<3;i++){P q=V[v]; q[i]+=s==0?1:-1; auto it=id.find(q); if(it==id.end()){inc[v].push_back(E.size());E.push_back({v,-1});} else if(s==0){inc[v].push_back(E.size());inc[it->second].push_back(E.size());E.push_back({v,it->second});}}}
  int ne=E.size(); vector<int> leg; for(int e=0;e<ne;e++)if(E[e][1]<0)leg.push_back(e); fprintf(stderr,"vertices %d edges %d legs %d\n",nv,ne,(int)leg.size()); if(ne!=24||leg.size()!=9)return 2;
  struct C{uint32_t a;int b;vector<array<int,2>> s;}; vector<C> cov; uint32_t mv[13]; for(int v=0;v<nv;v++){mv[v]=0;for(int e:inc[v])mv[v]|=1u<<e;}
  for(uint32_t a=0;a<(1u<<24);a++){ // bit 1: into E[e][0]
    bool ok=true; for(int v=0;v<nv&&ok;v++){int k=0; for(int e:inc[v])k+=((a>>e&1)==(E[e][0]==v)); if(k&1)ok=false;} if(!ok)continue;
    C c; c.a=a;c.b=0; for(size_t j=0;j<leg.size();j++)if(a>>leg[j]&1)c.b|=1<<j; for(int v=0;v<nv;v++){vector<int> in; for(int e:inc[v])if((a>>e&1)==(E[e][0]==v))in.push_back(e); if(in.size())c.s.push_back({in[0],in[1]});} cov.push_back(c);}
  fprintf(stderr,"coverings %d\n",(int)cov.size()); map<array<int,4>,int> H; int n=1,mx=-99;
  for(auto&c:cov)for(auto&k:cov){ uint32_t X=c.a^k.a; if(!X)continue; int A[24],B[24]; for(int i=0;i<24;i++)A[i]=B[i]=-1; for(auto&s:c.s){A[s[0]]=s[1];A[s[1]]=s[0];} for(auto&s:k.s){B[s[0]]=s[1];B[s[1]]=s[0];}
    uint32_t seen=0; int e2=0; for(int s=0;s<24;s++){ if(seen>>s&1)continue; // open ends first: walk only from ends
        if((A[s]<0)==(B[s]<0))continue; int side=A[s]>=0?0:1,x=s,m=0,last=side; seen|=1u<<x; while(true){int y=side==0?A[x]:B[x]; if(y<0)break; m++; last=side; x=y; seen|=1u<<x; side^=1;} int first=A[s]>=0?0:1; if(m==1)e2+=0; else e2+=-m+(first==last?1:0); }
    for(int s=0;s<24;s++){ if(seen>>s&1)continue; seen|=1u<<s; if(A[s]<0)continue; int x=s,m=0,side=0; do{ x=side==0?A[x]:B[x]; m++; seen|=1u<<x; side^=1; }while(x!=s||side); if(m>2)e2+=2-m; }
    bool w=X&mv[0],nn=X&mv[n]; int cl=w?(nn?2:1):(nn?3:0); H[{c.b,k.b,cl,e2}]++; if(e2>mx)mx=e2; }
  fprintf(stderr,"largest e2 %d\n",mx); for(auto&h:H)printf("%d %d %d %d %d\n",h.first[0],h.first[1],h.first[2],h.first[3],h.second); }
