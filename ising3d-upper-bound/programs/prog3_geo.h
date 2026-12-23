// Program 3, geometry of the ball |x|_1<=2 : sites sorted lexicographically, orbits of the 18 shell spins (48 signed permutations x flip)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstdint>
#include <vector>
#include <array>
#include <map>
#include <algorithm>
using namespace std;typedef array<int,3> V3;typedef int64_t i64;typedef __int128 i128;
struct Geo{vector<V3> in,sh,all;map<V3,int> id;vector<int> orb;vector<int> osz;int no=0;vector<pair<int,int>> bonds;
 static int n1(V3 a){return abs(a[0])+abs(a[1])+abs(a[2]);}
 Geo(){for(int x=-2;x<=2;x++)for(int y=-2;y<=2;y++)for(int z=-2;z<=2;z++){V3 v{x,y,z};int n=n1(v);if(n<=1)in.push_back(v);else if(n==2)sh.push_back(v);}
  all=sh;all.insert(all.end(),in.begin(),in.end());for(int i=0;i<25;i++)id[all[i]]=i; // bits 0..17 shell, 18..24 inner
  for(int i=0;i<25;i++)for(int j=i+1;j<25;j++){V3 d{all[i][0]-all[j][0],all[i][1]-all[j][1],all[i][2]-all[j][2]};if(n1(d)==1&&(i>=18||j>=18))bonds.push_back({i,j});}
  vector<array<int,18>> gs;int p[3]={0,1,2};do for(int e=0;e<8;e++){array<int,18> q;for(int i=0;i<18;i++){V3 w;for(int j=0;j<3;j++)w[j]=((e>>j)&1?-1:1)*sh[i][p[j]];q[i]=id[w];}gs.push_back(q);}while(next_permutation(p,p+3));
  orb.assign(1<<18,-1);for(int b=0;b<1<<18;b++)if(orb[b]<0){int c=0;for(auto&q:gs){int m=0;for(int i=0;i<18;i++)m|=((b>>i)&1)<<q[i];for(int y:{m,(1<<18)-1-m})if(orb[y]<0){orb[y]=no;c++;}}osz.push_back(c);no++;}}
};
