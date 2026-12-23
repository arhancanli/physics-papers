// Program 3, first half: exact integer polynomials in r^(E/2) for every orbit and every family of constraints (128-bit integers).
// It was written from an earlier text of the proof alone, and shares no code with programs 1 and 2. usage: prog3 cert.txt poly.bin
// parts: 0 sets, 1 plane x1=0, 2 plane x1=x2, 3 plane x1=1/2 (E shifted by 1-x), 5 plane x1=x2+1, 6 -sum_{x!=0} c_x s s', 7 s_0 s_e1 (coefficient 1)
#include "prog3_geo.h"
#include <cstring>
struct Bk{int k,nf,nr,s;vector<int> F,R,L;vector<i64> G;};
int main(int ac,char**av){if(ac<3)return 1;Geo g;FILE*f=fopen(av[1],"r");int ns,np=11,nb,ver,sc;long long P,Q;char word[64];if(!f||fscanf(f,"%63s %d %lld %lld %d %d %d",word,&ver,&P,&Q,&sc,&ns,&nb)!=7||strcmp(word,"ISING3D-UPPER-CERTIFICATE")||ver!=1||sc!=34){puts("REFUSED (header)");return 1;}
 auto rd=[&]{V3 v;if(fscanf(f,"%d %d %d",&v[0],&v[1],&v[2])!=3)exit(2);return v;};auto bit=[&](V3 v){auto t=g.id.find(v);if(t==g.id.end()){puts("outside ball");exit(3);}return t->second;};
 vector<uint32_t> ms,mp;vector<i64> cs,cp;map<vector<V3>,i64> cl;
 for(int i=0;i<np;i++){V3 x=rd();long long c;if(fscanf(f,"%lld",&c)!=1)return 14;V3 a=rd(),b=rd(),d{abs(a[0]-b[0]),abs(a[1]-b[1]),abs(a[2]-b[2])};sort(d.rbegin(),d.rend());if(d!=x){puts("REFUSED (pair)");return 15;}if(i){mp.push_back(1u<<bit(a)|1u<<bit(b));cp.push_back(-c);}}np=10;
 for(int i=0;i<ns;i++){int k;long long c;if(fscanf(f,"%d %lld",&k,&c)!=2)return 17;vector<V3> S;uint32_t m=0;for(int j=0;j<k;j++){S.push_back(rd());m^=1u<<bit(S.back());}if(__builtin_popcount(m)!=k)return 4;ms.push_back(m);cs.push_back(c);
  vector<V3> best;int p[3]={0,1,2};do for(int e=0;e<8;e++){vector<V3> T;for(auto v:S){V3 w;for(int j=0;j<3;j++)w[j]=((e>>j)&1?-1:1)*v[p[j]];T.push_back(w);}int lo[3]={99,99,99};for(auto&w:T)for(int j=0;j<3;j++)lo[j]=min(lo[j],w[j]);for(auto&w:T)for(int j=0;j<3;j++)w[j]-=lo[j];sort(T.begin(),T.end());if(best.empty()||T<best)best=T;}while(next_permutation(p,p+3));cl[best]+=c;}
 int bad=0;for(auto&z:cl)bad+=z.second!=0;printf("classes %zu unbalanced %d\n",cl.size(),bad);
 vector<Bk> B(nb);double gm=0;for(auto&b:B){int nv;if(fscanf(f,"%d %d %d %d %d",&b.k,&b.nf,&b.nr,&b.s,&nv)!=5)return 16;if(b.k==3)b.k=4;
  auto th=[&](V3 v)->V3{switch(b.k){case 0:return{-v[0],v[1],v[2]};case 1:return{v[1],v[0],v[2]};case 2:return{1-v[0],v[1],v[2]};case 3:return{2-v[0],v[1],v[2]};default:return{v[1]+1,v[0]-1,v[2]};}};
  auto side=[&](V3 v){int d=b.k==0?2*v[0]:b.k==1?2*(v[0]-v[1]):b.k==2?2*v[0]-1:b.k==3?2*v[0]-2:2*(v[0]-v[1]-1);return d>0?1:d<0?-1:0;};
  for(int i=0;i<b.nf;i++){V3 v=rd();if(side(v)||b.k==2)return 5;b.F.push_back(bit(v));}int sg=0;for(int i=0;i<b.nr;i++){V3 v=rd();int s=side(v);if(!s||(sg&&s!=sg))return 6;sg=s;b.R.push_back(bit(v));b.L.push_back(bit(th(v)));}
  if(b.k==2&&b.nr!=6)return 8;size_t D=1u<<b.nr;vector<i64> W(D*nv);for(auto&x:W){long long y;if(fscanf(f,"%lld",&y)!=1)return 9;x=y;}b.G.assign(D*D,0);vector<double> H(D*D,0);for(int v=0;v<nv;v++)for(size_t i=0;i<D;i++){i64 a=W[v*D+i];if(a)for(size_t j=0;j<D;j++){b.G[i*D+j]+=a*W[v*D+j];H[i*D+j]+=fabs((double)a*W[v*D+j]);}}for(double h:H)gm=max(gm,h);}
 printf("orbits %d bonds %zu sets %d blocks %d max|G| %.3g (int64 limit 9.2e18)\n",g.no,g.bonds.size(),ns,nb,gm);if(bad||gm>4e18){puts("REFUSED (translation classes)");return 10;}
 vector<vector<Bk*>> at(5);vector<Bk*> first(5,nullptr);for(auto&b:B){if(!first[b.k]){first[b.k]=&b;at[b.k].assign(1u<<b.nf,nullptr);}if(b.F!=first[b.k]->F||b.R!=first[b.k]->R||at[b.k][b.s])return 11;at[b.k][b.s]=&b;}
 vector<pair<int,int>> cr;if(first[2])for(int i=0;i<6;i++){pair<int,int> e=minmax(first[2]->R[i],first[2]->L[i]);if(find(g.bonds.begin(),g.bonds.end(),e)!=g.bonds.end())cr.push_back(e);}printf("crossing bonds in ball %zu\n",cr.size());
 // lookup tables for pattern extraction in two 13-bit halves
 vector<vector<uint32_t>> tb(5);for(int k=0;k<5;k++)if(first[k]){tb[k].assign(2<<13,0);for(int h=0;h<2;h++)for(uint32_t x=0;x<1u<<13;x++){uint32_t s=h?x<<13:x,o=0;auto&b=*first[k];int q=0;for(int i:b.L)o|=((s>>i)&1)<<q++;for(int i:b.R)o|=((s>>i)&1)<<q++;for(int i:b.F)o|=((s>>i)&1)<<q++;tb[k][h<<13|x]=o;}}
 uint32_t m7=1u<<bit({0,0,0})|1u<<bit({1,0,0});bool poly=true;const int NE=60,OF=28;vector<i128> A;vector<i64> Zc(g.no*NE,0);
 A.assign((size_t)8*g.no*NE,0);
 for(uint32_t b=0;b<1u<<18;b++){int o=g.orb[b];int Hh[128];for(uint32_t t=0;t<128;t++){uint32_t s=b|t<<18;int H=0;for(auto&e:g.bonds)H+=1-2*(int)(((s>>e.first)^(s>>e.second))&1);Hh[t]=H;}
  for(uint32_t t=0;t<128;t++){uint32_t s=b|t<<18;int H=Hh[t],x=0;for(auto&e:cr)x+=1-2*(int)(((s>>e.first)^(s>>e.second))&1);uint32_t ns_=~s;
   if(poly){i128*a=&A[(size_t)o*NE*8+(H/2+OF)*8];Zc[o*NE+H/2+OF]++;i64 v=0;for(int i=0;i<ns;i++)v+=__builtin_parity(ns_&ms[i])?-cs[i]:cs[i];a[0]+=v;v=0;for(int i=0;i<np;i++)v+=__builtin_parity(ns_&mp[i])?-cp[i]:cp[i];a[6]+=v;a[7]+=__builtin_parity(ns_&m7)?-1:1;}
   for(int k=0;k<5;k++)if(first[k]){uint32_t q=tb[k][s&8191]|tb[k][1<<13|s>>13];Bk*z=at[k][q>>(2*first[k]->nr)];if(!z)continue;i64 v=z->G[q&((1u<<2*first[k]->nr)-1)];
     if(poly){int E=k==2?(H-x+1)/2:H/2;A[(size_t)o*NE*8+(E+OF)*8+1+k]+=v;}}}}
 if(poly){FILE*u=fopen(av[2],"wb");int hd[3]={g.no,NE,OF};fwrite(hd,4,3,u);fwrite(Zc.data(),8,Zc.size(),u);fwrite(g.osz.data(),4,g.no,u);fwrite(A.data(),16,A.size(),u);fclose(u);puts("poly written");}
}
