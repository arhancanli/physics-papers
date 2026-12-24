// Exact sums N, T, B, A of the trial states with 3 or 4 holes, version B. Every hop sign comes from ordinary Fock states (electrons ordered by rows on a patch; the sign is
// the parity of the number of electrons between the two sites); Lemma 4.2 of the paper is not used, but compared.  A line of a state: amplitude, holes ; flipped sites.
// Spread over the 8 symmetries: 3 holes: rotations +1, reflections -1; 4 holes: rotation by 90 degrees -1.     usage: sums_b FILE...
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <cstring>
#include <sys/resource.h>
using namespace std;typedef pair<int,int> P;typedef unsigned long long U;typedef __int128 LL;struct C{vector<P> h,f;};struct E{U k;unsigned k2;int amp;bool operator<(const E&o)const{return k!=o.k?k<o.k:k2<o.k2;}};
static const P D[4]={P(1,0),P(-1,0),P(0,1),P(0,-1)};static vector<E> M;
static int sortHoles(vector<P>&h){int s=1;for(size_t i=0;i<h.size();i++)for(size_t j=0;j<i;j++)if(h[j]>h[i])s=-s;sort(h.begin(),h.end());return s;}
static E key(const C&c){P o=c.h[0];vector<P> f=c.f;sort(f.begin(),f.end());U a=1469598103934665603ULL,b=99991;auto put=[&](P p){U z=(U)((p.first-o.first+40)*97+(p.second-o.second+40)+1);a=(a^z)*0x9E3779B97F4A7C15ULL;a^=a>>31;b=(b+z)*0xC2B2AE3D27D4EB4FULL;b^=b>>27;};for(P p:c.h)put(p);put(P(o.first+33,o.second+33));for(P p:f)put(p);return E{a,(unsigned)(b>>16),0};}
static int amp(const C&c){E e=key(c);auto it=lower_bound(M.begin(),M.end(),e);return it!=M.end()&&it->k==e.k&&it->k2==e.k2?it->amp:0;}
static int ord(P p){return (p.second+30)*60+p.first+30;}
static int eta(const vector<P>&h){int s=0;for(int i=(int)h.size()-1;i>=0;i--){int q=ord(h[i]);for(size_t j=i+1;j<h.size();j++)q-=ord(h[j])<ord(h[i]);s+=q+h[i].first+h[i].second+200;}return s&1?-1:1;} // (-1)^(sum |h|) c_h1..c_hn |all sites occupied>
static bool in(const vector<P>&v,P p){return find(v.begin(),v.end(),p)!=v.end();}
static bool rd(FILE*f,int&z,C&c){static char l[4096];if(!fgets(l,sizeof l,f))return false;c.h.clear();c.f.clear();char*p=l;z=strtol(p,&p,10);bool semi=false;while(*p){if(*p==';')semi=true;if(*p==';'||*p==' '||*p=='\n'){p++;continue;}int x=strtol(p,&p,10);p++;int y=strtol(p,&p,10);(semi?c.f:c.h).push_back(P(x,y));}return !c.h.empty();}
static C image(const C&c,int s,int&sg){auto t=[&](P p){int x=p.first,y=p.second;if(s&4)x=-x;for(int q=0;q<(s&3);q++){int z=x;x=-y;y=z;}return P(x,y);};C e;for(P p:c.h)e.h.push_back(t(p));for(P p:c.f)e.f.push_back(t(p));sg=sortHoles(e.h);if(c.h.size()==3&&s&4)sg=-sg;if(c.h.size()==4&&s&1)sg=-sg;P o=e.h[0];for(auto&p:e.h)p=P(p.first-o.first,p.second-o.second);for(auto&p:e.f)p=P(p.first-o.first,p.second-o.second);return e;}
int main(int ac,char**av){for(int a=1;a<ac;a++){FILE*f=fopen(av[a],"r");C c;int z;M.clear();long lines=0,clash=0;while(rd(f,z,c)){lines++;for(int s=0;s<8;s++){int sg;C e=image(c,s,sg);E k=key(e);k.amp=sg*z;M.push_back(k);}}sort(M.begin(),M.end());size_t w=0;for(size_t i=0;i<M.size();i++){if(w&&M[w-1].k==M[i].k&&M[w-1].k2==M[i].k2){clash+=M[w-1].amp!=M[i].amp;continue;}M[w++]=M[i];}M.resize(w);
    rewind(f);LL N=0,T=0,B=0,A=0;long hops=0,bad=0,cf=0;int ext=0;while(rd(f,z,c)){vector<E> seen;for(int s=0;s<8;s++){int sg;C e=image(c,s,sg);E k=key(e);bool d=false;for(auto&x:seen)d|=x.k==k.k&&x.k2==k.k2;if(d)continue;seen.push_back(k);cf++;LL v=sg*z;int b=0,aa=0;for(P p:e.f){ext=max(ext,max(abs(p.first),abs(p.second)));for(P q:D){P r(p.first+q.first,p.second+q.second);b+=!in(e.h,r)&&!in(e.f,r);}}for(P p:e.h){ext=max(ext,max(abs(p.first),abs(p.second)));for(P q:D)aa+=in(e.h,P(p.first+q.first,p.second+q.second));}aa/=2;N+=v*v;B+=b*v*v;A+=aa*v*v;int e0=eta(e.h);
        for(size_t i=0;i<e.h.size();i++)for(P q:D){P x=e.h[i],y(x.first+q.first,x.second+q.second);if(in(e.h,y))continue;C n=e;n.h[i]=y;auto it=find(n.f.begin(),n.f.end(),y); /* spin at y is moved to x: with N(x)=-N(y) the site x is flipped iff y was not */ if(it!=n.f.end())n.f.erase(it);else n.f.push_back(x);
          int lo=min(ord(x),ord(y)),hi=max(ord(x),ord(y)),el=hi-lo-1;for(P p:e.h)if(ord(p)>lo&&ord(p)<hi)el--;int m=(el&1)?1:-1; /* -c*_x c_y */ sort(n.h.begin(),n.h.end());int me=eta(n.h)*m*e0;hops++;
          /* me = matrix element between the two sorted basis states; the rule of Lemma 4.2: -1 times the sign that sorts the holes */ vector<P> u=e.h;u[i]=y;int r=-sortHoles(u);bad+=r!=me;T-=(LL)v*amp(n)*me;}}}
    fclose(f);rusage ru;getrusage(RUSAGE_SELF,&ru);const char*nm=strrchr(av[a],'/')?strrchr(av[a],'/')+1:av[a];printf("SUMS %s configurations %zu extent %d N %lld T %lld B %lld A %lld | hops %ld, signs different from the rule %ld, symmetry clashes %ld  %.0f MB\n",nm,M.size(),ext,(long long)N,(long long)T,(long long)B,(long long)A,hops,bad,clash,ru.ru_maxrss/
#ifdef __APPLE__
1048576.
#else
1024.
#endif
);fflush(stdout);if(bad||clash||cf!=(long)M.size()){printf("STOP\n");return 1;}}
  printf("RESULT done\n");return 0;}
