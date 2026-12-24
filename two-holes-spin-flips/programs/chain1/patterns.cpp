// Chain 1, table for (5.6): flips on the 12 bonds next to the hole. All 2^24 patterns on the 24 sites at distance 1,2,3 from the hole: profile of the flips {y,z}, y next to the hole:
// n_m (m = broken bonds among the five others, 0..5), number of y with q_y=1,2,3 (bonds at the hole not counted), number of flips with q_z=1,2,3
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <unordered_set>
#include <vector>
#include <map>
using namespace std;int main(int c,char**v){vector<pair<int,int>> s;map<pair<int,int>,int> ix;for(int r=1;r<=3;r++)for(int x=-r;x<=r;x++)for(int y=-r;y<=r;y++)if(abs(x)+abs(y)==r){ix[{x,y}]=s.size();s.push_back({x,y});}
 int nb[12][4],k[12];int D[4][2]={{1,0},{0,1},{-1,0},{0,-1}};for(int i=0;i<12;i++){k[i]=0;for(auto&d:D){int x=s[i].first+d[0],y=s[i].second+d[1];if(!x&&!y)continue;nb[i][k[i]++]=ix.at({x,y});}}
 int fy[12],fz[12],nf=0;for(int i=0;i<4;i++)for(int j=0;j<k[i];j++){fy[nf]=i;fz[nf++]=nb[i][j];}
 unordered_set<uint64_t> S;for(uint32_t p=0;p<(1u<<24);p++){int q[12];for(int i=0;i<12;i++){int t=0,a=p>>i&1;for(int j=0;j<k[i];j++)t+=((p>>nb[i][j])&1)!=(unsigned)a;q[i]=t;}uint64_t key=0;for(int i=0;i<4;i++)if(q[i])key+=1ull<<(4*(5+q[i]));
  for(int f=0;f<nf;f++){if((p>>fy[f]&1)!=(p>>fz[f]&1))continue;key+=1ull<<(4*(q[fy[f]]+q[fz[f]]));if(q[fz[f]])key+=1ull<<(4*(8+q[fz[f]]));}S.insert(key);}
 FILE*o=fopen(v[1],"wb");for(uint64_t x:S){uint8_t a[12];for(int i=0;i<12;i++)a[i]=x>>(4*i)&15;fwrite(a,1,12,o);}fclose(o);printf("RESULT patterns 2^%zu, bonds next to the hole %d, profiles %zu\n",s.size(),nf,S.size());}
