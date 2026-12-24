// SUMS B: exact sums N,T,B,A of a trial state (Section 4 of the paper), signs taken from ordinary Fock states on a patch of even width:
// basis state = (-1)^(sum|h|) c_h1..c_hn |full with flips F>, holes in increasing order; a hop has the element -(-1)^(electrons between the two sites).
// usage: sums_b FILE...   (files of the folder states, unpacked)
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <algorithm>
#include <unordered_map>
using namespace std;typedef array<int16_t,22> K;const int P=44,OF=20;struct HK{size_t operator()(const K&k)const{uint64_t h=7;for(int16_t z:k){h=(h^(uint16_t)z)*0x9E3779B97F4A7C15ULL;h^=h>>30;}return h;}};
static int id(int x,int y){return (x+OF)*P+y+OF;}static const int NB[4]={P,1,-P,-1};static int nh;
static int norm(vector<int> h,vector<int> f,K&k){int s=1;for(size_t i=0;i<h.size();i++)for(size_t j=i+1;j<h.size();j++)if(h[i]>h[j])s=-s;sort(h.begin(),h.end());sort(f.begin(),f.end());int sh=id(0,0)-h[0];k.fill(0);int m=0;for(int z:h)k[m++]=z+sh;if(m+f.size()>k.size()){puts("size");exit(2);}for(int z:f)k[m++]=z+sh;return s;}
int main(int ac,char**av){for(int q=1;q<ac;q++){FILE*fp=fopen(av[q],"r");if(!fp)return 1;string nm=av[q];nm=nm.substr(nm.rfind('/')+1);nh=nm[0]=='o'?1:4;int rot=nh==1?1:-1;unordered_map<K,long long,HK> X;char ln[1024];int ext=0;long bad=0;
    while(fgets(ln,sizeof ln,fp)){char*p=ln;long long z=strtoll(p,&p,10);vector<array<int,2>> h,f;bool semi=false;for(;;){while(*p==' ')p++;if(*p==';'){semi=true;p++;continue;}if(*p=='\n'||!*p)break;int x=strtol(p,&p,10);p++;int y=strtol(p,&p,10);(semi?f:h).push_back({x,y});ext=max(ext,max(abs(x),abs(y)));}if((int)h.size()!=nh){puts("holes");return 1;}
      for(int g=0;g<8;g++){auto r=[&](array<int,2> a){if(g&4)a[0]=-a[0];for(int i=0;i<(g&3);i++)a={-a[1],a[0]};return id(a[0],a[1]);};vector<int> hh,ff;for(auto&a:h)hh.push_back(r(a));for(auto&a:f)ff.push_back(r(a));K k;int s=norm(hh,ff,k);long long v=z*s*((g&1)?rot:1);auto it=X.find(k);if(it!=X.end()&&it->second!=v)bad++;X[k]=v;}}fclose(fp);
    __int128 N=0,T=0,B=0,A=0;long hop=0;auto ph=[&](const vector<int>&h){int s=0;for(int z:h){int x=z/P-OF,y=z%P-OF;s+=x+y+z;}return (s&1)?-1:1;};
    for(auto&e:X){long long v=e.second;vector<int> h(e.first.begin(),e.first.begin()+nh),f;for(size_t i=nh;i<e.first.size()&&e.first[i];i++)f.push_back(e.first[i]);auto H=[&](int s){return find(h.begin(),h.end(),s)!=h.end();};auto F=[&](int s){return find(f.begin(),f.end(),s)!=f.end();};
      int b=0,a=0;for(int s:f)for(int d:NB)b+=!H(s+d)&&!F(s+d);for(int s:h)a+=H(s+P)+H(s+1);N+=(__int128)v*v;B+=(__int128)v*v*b;A+=(__int128)v*v*a;__int128 t=0;int p0=ph(h);
      for(int i=0;i<nh;i++)for(int d:NB){int x=h[i],y=x+d;if(H(y))continue;int lo=min(x,y),hi=max(x,y),el=hi-lo-1;for(int z:h)el-=z>lo&&z<hi;int elem=(el&1)?1:-1;vector<int> h2=h,f2;h2[i]=y;bool on=false;for(int z:f)if(z==y)on=true;else f2.push_back(z);if(!on)f2.push_back(x);K k;norm(h2,f2,k);auto it=X.find(k);if(it==X.end())continue;hop++;t+=(__int128)(-elem*p0*ph(h2))*it->second;}T+=t*v;}
    printf("CHECK %s configurations %zu extent %d inconsistent %ld hops %ld N %lld T %lld B %lld A %lld\n",nm.c_str(),X.size(),ext,bad,hop,(long long)N,(long long)T,(long long)B,(long long)A);fflush(stdout);}
  puts("RESULT done");}
