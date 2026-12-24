// Exact diagonalisation of small boxes with frozen Neel spins outside: E0, E1, E2 with true fermion signs (Jordan-Wigner order) and with the
// sign rule of chain2/pair.cpp (antisymmetric hole pair, amplitude -1); then the trial state Phi of Section 6 (one position) built from the exact vacuum: exact energy against E_X + Delta.
// usage: boxes Lx Ly J lam e_plus_J(or 0) nh2(0/1) hops(for the trial state, 0 = none)
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <map>
#include <set>
#include <algorithm>
#include <random>
using namespace std;int Lx,Ly,n;double J,lam;
int st(int x,int y){return x<0||y<0||x>=Lx||y>=Ly?-1:y*Lx+x;}int nbr(int s,int d){static const int D[4][2]={{1,0},{0,1},{-1,0},{0,-1}};return st(s%Lx+D[d][0],s/Lx+D[d][1]);}
struct Sp{int nh;vector<pair<int,int>> hs;vector<int> ix;// index of (a,b)
 Sp(int k):nh(k),ix(n*n+n+1,-1){if(k==0)hs.push_back({-1,-1});if(k==1)for(int a=0;a<n;a++){ix[a]=hs.size();hs.push_back({a,-1});}if(k==2)for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){ix[a*n+b]=hs.size();hs.push_back({a,b});}}
 size_t dim()const{return hs.size()<<n;}};
// H acts on vectors indexed by (hole set)*2^n + d (bits at holes must be 0); energy relative to E_N, g = 1
void app(const Sp&S,const vector<double>&v,vector<double>&w,bool jw){fill(w.begin(),w.end(),0.);for(size_t h=0;h<S.hs.size();h++){int a=S.hs[h].first,b=S.hs[h].second;unsigned hm=(a>=0?1u<<a:0)|(b>=0?1u<<b:0);int adj=0;if(b>=0)for(int d=0;d<4;d++)adj+=nbr(a,d)==b;double c0=J/2*(4*S.nh-adj);
  for(unsigned m=0;m<(1u<<n);m++){if(m&hm)continue;double x=v[(h<<n)+m];int br=0;double ac=c0*x;for(int s=0;s<n;s++){if(hm>>s&1)continue;int ds=m>>s&1;for(int d=0;d<4;d++){int t=nbr(s,d);if(t<0){br+=2*ds;continue;}if(hm>>t&1)continue;int dt=m>>t&1;br+=ds!=dt;if(d<2&&ds==dt&&lam!=0)ac+=lam*J/2*v[(h<<n)+(m^(1u<<s)^(1u<<t))];}}ac+=J/4*br*x;
   for(int k=0;k<S.nh;k++){int p=k?b:a,o=k?a:b;for(int d=0;d<4;d++){int y=nbr(p,d);if(y<0||y==o)continue;unsigned m2=m&~(1u<<y);if(!(m>>y&1))m2|=1u<<p;int na=y,nb=o,sg=1;if(S.nh==2){if(jw){int lo=min(p,y),hi=max(p,y),c=hi-lo-1;if(o>lo&&o<hi)c--;sg=c&1?-1:1;}else{if(k==0?y>o:y<o)sg=-1;}if(na>nb)swap(na,nb);}else if(jw){int c=abs(p-y)-1;sg=c&1?-1:1;}int j=S.nh==2?S.ix[na*n+nb]:S.ix[na];ac-=sg*v[((size_t)j<<n)+m2];}}
   w[(h<<n)+m]=ac;}}}
double lan(const Sp&S,bool jw,int it,vector<double>*gs=0){size_t N=S.dim();vector<double> v(N,0),p(N,0),w(N);vector<double> al,be;auto init=[&](){mt19937 R(3);double z=0;for(size_t h=0;h<S.hs.size();h++){unsigned hm=(S.hs[h].first>=0?1u<<S.hs[h].first:0)|(S.hs[h].second>=0?1u<<S.hs[h].second:0);for(unsigned m=0;m<(1u<<n);m++){double x=(R()%1000-499.5)*exp(-1.*__builtin_popcount(m));v[(h<<n)+m]=(m&hm)?0:x;}}for(double x:v)z+=x*x;z=sqrt(z);for(auto&x:v)x/=z;fill(p.begin(),p.end(),0.);};
 vector<double> ev;double hi=0;for(int pass=0;pass<(gs?2:1);pass++){init();double bb=0;if(pass){gs->assign(N,0);}for(int i=0;i<it;i++){if(pass)for(size_t k=0;k<N;k++)(*gs)[k]+=ev[i]*v[k];app(S,v,w,jw);double a=0;for(size_t k=0;k<N;k++)a+=w[k]*v[k];double r=0;for(size_t k=0;k<N;k++){w[k]-=a*v[k]+bb*p[k];r+=w[k]*w[k];}r=sqrt(r);if(!pass){al.push_back(a);be.push_back(r);}bb=r;for(size_t k=0;k<N;k++){p[k]=v[k];v[k]=w[k]/r;}}
  if(pass)break;double lo=-200;hi=al[0];for(int q=0;q<200;q++){double m=(lo+hi)/2,d=1;int c=0;for(size_t i=0;i<al.size();i++){d=al[i]-m-(i?be[i-1]*be[i-1]/d:0);if(d==0)d=1e-300;if(d<0)c++;}if(c)hi=m;else lo=m;}
  int m=al.size();ev.assign(m,1.);double sh=lo-1e-10;for(int rep=0;rep<5;rep++){vector<double> d(m),y=ev;d[0]=al[0]-sh;for(int i=1;i<m;i++){double f=be[i-1]/d[i-1];d[i]=al[i]-sh-f*be[i-1];y[i]-=f*y[i-1];}y[m-1]/=d[m-1];for(int i=m-2;i>=0;i--)y[i]=(y[i]-be[i]*y[i+1])/d[i];double q=0;for(double t:y)q+=t*t;q=sqrt(q);for(auto&t:y)t/=q;ev=y;}}return hi;}
int main(int c,char**v){Lx=atoi(v[1]);Ly=atoi(v[2]);J=atof(v[3]);lam=atof(v[4]);double e1=atof(v[5]);int two=atoi(v[6]),nh=atoi(v[7]);n=Lx*Ly;Sp S0(0),S1(1),S2(2);vector<double> g;double E0=lan(S0,false,60,&g),E1=lan(S1,true,130);printf("box %dx%d J %.2f lam %.2f E0 %.6f E1-E0 %.6f certified %.6f %s",Lx,Ly,J,lam,E0,E1-E0,e1,e1==0?"-":E1-E0>=e1?"ok":"VIOLATION");
 if(two){double a=lan(S2,true,130),b=lan(S2,false,130);printf(" | E2-E0 JW %.7f rule %.7f | E2+E0-2E1 %.5f",a-E0,b-E0,a+E0-2*E1);}puts("");
 if(!nh)return 0;double nr=0;for(double x:g)nr+=x*x;for(auto&x:g)x/=sqrt(nr);double sg=g[0]>0?1:-1;for(auto&x:g)x*=sg;
 double qx=0,px=0;for(int s=0;s<n;s++){double t=0;for(unsigned m=0;m<(1u<<n);m++)if(m>>s&1)t+=g[m]*g[m];px=max(px,t);for(int d=0;d<2;d++){int y=nbr(s,d);if(y<0)continue;double u=0;unsigned f=(1u<<s)|(1u<<y);for(unsigned m=0;m<(1u<<n);m++)if(!(m&f))u+=fabs(g[m]*g[m|f]);qx=max(qx,u);}}
 // list: configurations (a<b, F) reached by at most nh hops, every cluster of F next to a hole
 typedef pair<pair<int,int>,unsigned> K;map<K,int> ix;vector<K> L;vector<K> lev={{{st(1,1),st(2,1)},0}};auto att=[&](const K&k){unsigned F=k.second,A=0;for(int s=0;s<n;s++)if(F>>s&1)for(int d=0;d<4;d++){int t=nbr(s,d);if(t>=0&&(t==k.first.first||t==k.first.second))A|=1u<<s;}while(true){unsigned B=A;for(int s=0;s<n;s++)if((F&~A)>>s&1)for(int d=0;d<4;d++){int t=nbr(s,d);if(t>=0&&(A>>t&1))B|=1u<<s;}if(B==A)break;A=B;}return A;};
 auto hops=[&](const K&k,vector<pair<K,int>>&o){o.clear();for(int q=0;q<2;q++){int p=q?k.first.second:k.first.first,r=q?k.first.first:k.first.second;for(int d=0;d<4;d++){int y=nbr(p,d);if(y<0||y==r)continue;unsigned m=k.second&~(1u<<y);if(!(k.second>>y&1))m|=1u<<p;int s=(q==0?y>r:y<r)?-1:1;o.push_back({{{min(y,r),max(y,r)},m},s});}}};vector<pair<K,int>> o;
 for(int l=0;l<=nh;l++){vector<K> nx;for(auto&k:lev){if(ix.count(k)||att(k)!=k.second)continue;ix[k]=L.size();L.push_back(k);hops(k,o);for(auto&t:o)nx.push_back(t.first);}lev=nx;}
 int N=L.size();vector<vector<double>> M(N,vector<double>(N,0));vector<set<int>> R(N);/* sites of the large plane, coded */auto cd=[&](int x,int y){return (y+3)*100+x+3;};struct Tr{int i,j;double h;int E;bool dom;};vector<Tr> det;vector<int> nb(N);vector<array<int,2>> dum;
 for(int i=0;i<N;i++){K k=L[i];set<int> T;for(int s=0;s<n;s++)if((k.second>>s&1)||s==k.first.first||s==k.first.second){int x=s%Lx,y=s/Lx;R[i].insert(cd(x,y));R[i].insert(cd(x+1,y));R[i].insert(cd(x-1,y));R[i].insert(cd(x,y+1));R[i].insert(cd(x,y-1));}set<pair<int,int>> bo;for(int r:R[i])for(int d:{1,-1,100,-100})bo.insert(minmax(r,r+d));nb[i]=bo.size();}
 auto put=[&](int i,K k,double h){unsigned A=att(k),E=k.second&~A;auto it=ix.find({k.first,A});if(it==ix.end())return;if(!E){M[i][it->second]+=h;return;}int bal=0;vector<int> s;for(int q=0;q<n;q++)if(E>>q&1){bal+=(q%Lx+q/Lx)&1?1:-1;s.push_back(q);}if(bal)return;bool dom=false;if(s.size()==2)for(int d=0;d<4;d++)dom|=nbr(s[0],d)==s[1];det.push_back({i,it->second,h,0,dom});};
 for(int i=0;i<N;i++){K k=L[i];unsigned hm=(1u<<k.first.first)|(1u<<k.first.second);int adj=0;for(int d=0;d<4;d++)adj+=nbr(k.first.first,d)==k.first.second;int br=0;for(int s=0;s<n;s++)if(!(hm>>s&1))for(int d=0;d<4;d++){int t=nbr(s,d);if(t<0){br+=2*(k.second>>s&1);continue;}if(!(hm>>t&1))br+=(k.second>>s&1)!=(k.second>>t&1);}M[i][i]+=J/2*(8-adj)+J/4*br;hops(k,o);for(auto&t:o)put(i,t.first,-t.second);
  for(int s=0;s<n;s++)for(int d=0;d<2;d++){int t=nbr(s,d);if(t<0||(hm>>s&1)||(hm>>t&1)||(k.second>>s&1)!=(k.second>>t&1))continue;if(!R[i].count(cd(s%Lx,s/Lx))&&!R[i].count(cd(t%Lx,t/Lx)))continue;put(i,{k.first,k.second^(1u<<s)^(1u<<t)},lam*J/2);}}
 vector<double> x(N,1.);for(int it=0;it<4000;it++){vector<double> y(N);double z=0;for(int i=0;i<N;i++){double s=(30-nb[i]*lam*J/2*qx)*x[i];for(int j=0;j<N;j++)s-=M[i][j]*x[j];y[i]=s;z+=s*s;}for(int i=0;i<N;i++)x[i]=y[i]/sqrt(z);}
 double EX=0;for(int i=0;i<N;i++)for(int j=0;j<N;j++)EX+=x[i]*M[i][j]*x[j];double t1=0,t2=0,t3=0,t4=0;size_t mR=0;for(int i=0;i<N;i++){mR=max(mR,R[i].size());t1+=x[i]*x[i]*nb[i];double r=-EX*x[i];for(int j=0;j<N;j++){r+=M[i][j]*x[j];if(j!=i&&M[i][j]!=0){int nw=0;for(int q:R[j])nw+=!R[i].count(q);t3+=fabs(M[i][j]*x[i]*x[j])*nw;}}t2+=R[i].size()*fabs(r*x[i]);}for(auto&d:det)t4+=2*fabs(d.h*x[d.i]*x[d.j])*(d.dom?qx:sqrt(px));
 double De=(t1*lam*J/2*qx+px*(t2+t3)+t4)/(1-mR*px);
 // the exact energy of Phi
 vector<double> F(S2.dim(),0.),HF(S2.dim());for(int i=0;i<N;i++){unsigned Rm=0;for(int s=0;s<n;s++)if(R[i].count(cd(s%Lx,s/Lx)))Rm|=1u<<s;size_t h=S2.ix[L[i].first.first*n+L[i].first.second];for(unsigned m=0;m<(1u<<n);m++)if(!(m&Rm))F[(h<<n)+(m|L[i].second)]+=x[i]*g[m];}app(S2,F,HF,false);double a=0,b=0;for(size_t k=0;k<F.size();k++){a+=F[k]*HF[k];b+=F[k]*F[k];}
 printf("  trial state: list %d, exact q %.6f p %.6f; exact energy above E0 %.6f <= E_X + Delta = %.6f + %.6f : %s\n",N,qx,px,a/b-E0,EX,De,a/b-E0<=EX+De?"ok":"VIOLATION");}
