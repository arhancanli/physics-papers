// cert2.cpp : program 2, written separately from program 1 (no common code, no LAPACK, no eigenvalue decomposition).
// usage: cert2 N BOXES FROM TO OUT [threads]. BOXES: lines "U1 U2 w1 w2 b"; V = max(U/2,0)+w. Spin ladder form of the half-filled extended Hubbard ring, energies from the ordered state.
// A box counts only if the gap proved on it is at least GMIN (environment, default 0.3, units of t).
// Levels above the two lowest: full trace Tr exp(-b H) at the corner, by Taylor series of exp(-b H/2) on one state of every symmetry orbit, error bound by the same series with absolute values;
// minus the two lowest levels (Rayleigh quotients). Lowest levels at the corners of fine boxes: floating Cholesky of A - m with the usual rounding allowance. Rule: outward-rounded intervals.
#include <algorithm>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <fstream>
#include <functional>
#include <initializer_list>
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <utility>
#include <vector>
#include <chrono>
using namespace std; typedef vector<double> vd; typedef uint32_t u32; const double INF=INFINITY, UR=1.2e-16;
struct Iv{double l,h; Iv(double a=0):l(a),h(a){} Iv(double a,double b):l(a),h(b){}};
static double dn(double x){return nextafter(x,-INF);} static double up(double x){return nextafter(x,INF);}
Iv operator+(Iv a,Iv b){return Iv(dn(a.l+b.l),up(a.h+b.h));} Iv operator-(Iv a,Iv b){return Iv(dn(a.l-b.h),up(a.h-b.l));} Iv operator-(Iv a){return Iv(-a.h,-a.l);}
Iv operator*(Iv a,Iv b){double p[4]={a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h}; return Iv(dn(*min_element(p,p+4)),up(*max_element(p,p+4)));}
Iv inv(Iv a){if(!(a.l>0)) throw runtime_error("inv"); return Iv(dn(1/a.h),up(1/a.l));} Iv operator/(Iv a,Iv b){return a*inv(b);}
Iv Exp(Iv a){return Iv(max(0.,exp(a.l)*(1-1e-15)),exp(a.h)*(1+1e-15)+1e-300);} Iv Log(Iv a){if(!(a.l>0)) throw runtime_error("log"); auto f=[](double x,int s){double y=log(x); return y+s*(fabs(y)*1e-15+1e-300);}; return Iv(f(a.l,-1),f(a.h,1));}
Iv Sqrt(Iv a){return Iv(dn(sqrt(max(0.,a.l))),up(sqrt(max(0.,a.h))));} Iv H(Iv a){return Iv(a.h);} Iv L(Iv a){return Iv(a.l);} Iv sqr(Iv a){if(a.l>=0) return a*a; double m=max(fabs(a.l),fabs(a.h)); return Iv(0,up(m*m));}
// ---- rings
struct Sec{int L,a,b; vector<u32> A,B; vector<vector<int>> ha,hb; vector<uint8_t> c1,c0; vector<int> rep,siz; int nh;};
static vector<u32> conf(int L,int a){vector<u32> r; for(u32 x=0;x<(1u<<L);x++) if(__builtin_popcount(x)==a) r.push_back(x); return r;}
static vector<vector<int>> hops(const vector<u32>&A,int L){map<u32,int> ix; for(size_t i=0;i<A.size();i++) ix[A[i]]=i; vector<vector<int>> h(A.size());
  for(size_t i=0;i<A.size();i++) for(int k=0;k<L;k++){u32 m=(1u<<k)|(1u<<((k+1)%L)); u32 t=A[i]&m; if(t&&t!=m) h[i].push_back(ix[A[i]^m]);} return h;}
static Sec sector(int L,int a,int b){Sec s; s.L=L;s.a=a;s.b=b; s.A=conf(L,a); s.B=conf(L,b); s.ha=hops(s.A,L); s.hb=hops(s.B,L); size_t na=s.A.size(),nb=s.B.size(); s.c1.resize(na*nb); s.c0.resize(na*nb); u32 M=(1u<<L)-1;
  vector<char> seen(na*nb,0); map<u32,int> ia,ib; for(size_t i=0;i<na;i++) ia[s.A[i]]=i; for(size_t j=0;j<nb;j++) ib[s.B[j]]=j;
  auto rot=[&](u32 x){return ((x<<1)&M)|(x>>(L-1));}; auto ref=[&](u32 x){u32 y=0; for(int i=0;i<L;i++) if(x>>i&1) y|=1u<<(L-1-i); return y;}; s.nh=0;
  for(size_t i=0;i<na;i++) for(size_t j=0;j<nb;j++){int q[32],c=0,z=0; for(int k=0;k<L;k++){q[k]=int(s.A[i]>>k&1)+int(s.B[j]>>k&1)-1; z+=q[k]==0;} for(int k=0;k<L;k++) c+=1+q[k]*q[(k+1)%L]; s.c1[i*nb+j]=c; s.c0[i*nb+j]=z; s.nh=max(s.nh,int(s.ha[i].size()+s.hb[j].size()));}
  for(size_t i=0;i<na;i++) for(size_t j=0;j<nb;j++) if(!seen[i*nb+j]){int n=0; for(int f=0;f<2;f++) for(int w=0;w<2;w++) for(int h=0;h<2;h++){if(w!=h&&!(a==b||a+b==L)) continue; u32 x=s.A[i],y=s.B[j]; if(f){x=ref(x);y=ref(y);} if(w) swap(x,y); if(h){x^=M;y^=M;}
        if(__builtin_popcount(x)!=a||__builtin_popcount(y)!=b) continue; for(int r=0;r<L;r++){size_t t=ia[x]*nb+ib[y]; if(!seen[t]){seen[t]=1;n++;} x=rot(x);y=rot(y);}} s.rep.push_back(i*nb+j); s.siz.push_back(n);} return s;}
struct Ring{int L; vector<pair<int,Sec>> S;};
static Ring ring(int L){Ring r; r.L=L; map<pair<int,int>,int> m; for(int a=0;a<=L;a++) for(int b=0;b<=L;b++){pair<int,int> p[4]={{a,b},{b,a},{L-a,L-b},{L-b,L-a}}; m[*min_element(p,p+4)]++;} for(auto&x:m) r.S.push_back({x.second,sector(L,x.first.first,x.first.second)}); return r;}
static double Vof(double U,double w){return max(U/2,0.)+w;}
static int THREADS=1;
// upper bound of Tr exp(-b H) on one sector
static double trace_up(const Sec&s,double U,double w,double b){size_t na=s.A.size(),nb=s.B.size(),n=na*nb; double V=Vof(U,w),tau=b/2,wm=0; vd D(n); for(size_t i=0;i<n;i++){D[i]=V*s.c1[i]-U/2*s.c0[i]; wm=max(wm,D[i]);} double c=wm/2; for(auto&x:D) x=-tau*(x-c);
  double ro=tau*(c+s.nh)*(1+1e-12),lt=0; int K=0; do{K++; lt=K*log(ro)-lgamma(K+1.);}while(K<ro*1.05+4||lt-log(1-ro/(K+1))>tau*c-32); double tail=exp(-32.+1e-9)*1.0;  // terms from K on: below tail*exp(tau c)
  double gam=1.05*UR*(K*(s.nh+6.)+20); atomic<size_t> nx(0); vector<double> R(THREADS,0.); double sc=exp(-tau*c/2);   // scaling keeps numbers in range
  auto work=[&](int id){vd t(n),t2(n),z(n),z2(n),Y(n),Z(n); double tot=0; for(;;){size_t q=nx++; if(q>=s.rep.size()) break; fill(t.begin(),t.end(),0.); fill(z.begin(),z.end(),0.); fill(Y.begin(),Y.end(),0.); fill(Z.begin(),Z.end(),0.); t[s.rep[q]]=sc; z[s.rep[q]]=sc; Y[s.rep[q]]=sc; Z[s.rep[q]]=sc;
      for(int k=1;k<K;k++){double f=1./k; for(size_t i=0;i<na;i++){double*p=&t[i*nb],*pz=&z[i*nb],*o=&t2[i*nb],*oz=&z2[i*nb]; const double*d=&D[i*nb]; for(size_t j=0;j<nb;j++){double x=0,y=0; for(int g:s.hb[j]){x+=p[g]; y+=pz[g];} o[j]=x; oz[j]=y;} for(int g:s.ha[i]){const double*a=&t[g*nb],*az=&z[g*nb]; for(size_t j=0;j<nb;j++){o[j]+=a[j]; oz[j]+=az[j];}}
            for(size_t j=0;j<nb;j++){o[j]=f*(d[j]*p[j]-tau*o[j]); oz[j]=f*(fabs(d[j])*pz[j]+tau*oz[j]);}} t.swap(t2); z.swap(z2); for(size_t i=0;i<n;i++){Y[i]+=t[i]; Z[i]+=z[i];}}
      double y=0,e=0; for(size_t i=0;i<n;i++){y+=Y[i]*Y[i]; e+=Z[i]*Z[i];} double nm=(sqrt(y)+gam*sqrt(e))*(1+1e-10)*exp(-tau*c/2)*(1+1e-12)+tail; tot+=s.siz[q]*nm*nm;} R[id]=tot*(1+1e-10);};
  vector<thread> T; for(int i=1;i<THREADS;i++) T.emplace_back(work,i); work(0); for(auto&x:T) x.join(); double r=0; for(double x:R) r+=x; return r*(1+1e-10);}
// ---- the two ordered blocks: even and odd sum of every orbit under (shift, particle-hole, exchange of the spins) with the sign of the shift and of particle-hole equal (+,+,+) or (-,-,+)
struct Blk{int n; vd T; vector<int> c1,c0;};
static Blk ordered(int L,int sg){Sec s=sector(L,L/2,L/2); size_t nb=s.B.size(),N=s.A.size()*nb; u32 M=(1u<<L)-1; map<u32,int> ix; for(size_t i=0;i<s.A.size();i++) ix[s.A[i]]=i; vector<int> orb(N,-1),sn(N,0); vector<vector<size_t>> O; vector<char> good;
  for(size_t q=0;q<N;q++) if(orb[q]<0){vector<size_t> st={q}; size_t h=0; orb[q]=O.size(); sn[q]=1; bool ok=true; while(h<st.size()){size_t x=st[h++]; u32 a=s.A[x/nb],b=s.B[x%nb]; auto rt=[&](u32 y){return ((y<<1)&M)|(y>>(L-1));}; size_t im[3]={ix[rt(a)]*nb+ix[rt(b)],ix[a^M]*nb+ix[b^M],ix[b]*nb+ix[a]}; int g[3]={sg,sg,1};
        for(int k=0;k<3;k++){if(orb[im[k]]<0){orb[im[k]]=O.size(); sn[im[k]]=sn[x]*g[k]; st.push_back(im[k]);} else if(sn[im[k]]!=sn[x]*g[k]) ok=false;}} O.push_back(st); good.push_back(ok);}
  vector<int> nw(O.size(),-1); Blk B; B.n=0; for(size_t i=0;i<O.size();i++) if(good[i]) nw[i]=B.n++; B.T.assign(size_t(B.n)*B.n,0.); for(size_t i=0;i<O.size();i++) if(good[i]){size_t x=O[i][0]; B.c1.push_back(s.c1[x]); B.c0.push_back(s.c0[x]); auto add=[&](size_t y){int j=orb[y]; if(good[j]) B.T[size_t(nw[j])*B.n+nw[i]]+=sn[y]*sn[x]*sqrt(double(O[i].size())/O[j].size());};
      for(int g:s.ha[x/nb]) add(g*nb+x%nb); for(int g:s.hb[x%nb]) add((x/nb)*nb+g);} return B;}
static bool chol(vd&A,int n){for(int j=0;j<n;j++){double*r=&A[size_t(j)*n]; for(int i=0;i<j;i++){double*q=&A[size_t(i)*n],x=r[i]; for(int k=0;k<i;k++) x-=r[k]*q[k]; r[i]=x/q[i];} double x=r[j]; for(int k=0;k<j;k++) x-=r[k]*r[k]; if(!(x>0)) return false; r[j]=sqrt(x);} return true;}
struct Low{double lo; double t,c1,c0;};   // lo <= lowest level; (t,c1,c0): <T>, <c1>, <c0> in the vector found
static Low lowest(const Blk&B,double U,double w){int n=B.n; double V=Vof(U,w); vd A0=B.T; double tr=0; for(int i=0;i<n;i++){A0[size_t(i)*n+i]+=V*B.c1[i]-U/2*B.c0[i]; tr+=fabs(A0[size_t(i)*n+i]);} tr+=n*4.*16; vd x(n,0.); for(int i=0;i<n;i++) if(B.c1[i]==0) x[i]=1; double sh=-40,rq=0; Low R; vd F;
  for(int o=0;o<3;o++){F=A0; for(int i=0;i<n;i++) F[size_t(i)*n+i]-=sh; if(!chol(F,n)) throw runtime_error("shift"); for(int it=0;it<(o?14:40);it++){for(int i=0;i<n;i++){double y=x[i]; for(int k=0;k<i;k++) y-=F[size_t(i)*n+k]*x[k]; x[i]=y/F[size_t(i)*n+i];} for(int i=n-1;i>=0;i--){double y=x[i]/F[size_t(i)*n+i]; x[i]=y; for(int k=0;k<i;k++) x[k]-=F[size_t(i)*n+k]*y;} double s=0; for(double y:x) s+=y*y; s=1/sqrt(s); for(double&y:x) y*=s;}
    double t=0,c=0,z=0; for(int i=0;i<n;i++){double y=0; for(int k=0;k<n;k++) y+=B.T[size_t(i)*n+k]*x[k]; t+=x[i]*y; c+=x[i]*x[i]*B.c1[i]; z+=x[i]*x[i]*B.c0[i];} rq=t+V*c-U/2*z; R.t=t; R.c1=c; R.c0=z; sh=rq-.3;}
  double al=4*(n+4)*UR*tr+1e-11; F=A0; R.lo=rq-1e-9-2*al; for(int i=0;i<n;i++) F[size_t(i)*n+i]-=rq-1e-9-al; if(!chol(F,n)) throw runtime_error("lowest level"); return R;}
// ---- rule
struct No{}; struct X5{Iv u,d,e1,e2,v;};
static void sq(Iv S1,Iv S2,Iv G,Iv&s,Iv&x0,Iv&x1){G=Iv(max(0.,G.h)); if(!(G.h<.25&&(Iv(3)-Iv(2)*G).l>S1.h)) throw No(); s=H(G/(Iv(1)-Iv(2)*G)); Iv y=S2-s*s-Iv(1); if(!(y.l>0)) throw No(); x1=L(Sqrt(y)); x0=L(Sqrt((S2-s*s)*Iv(.5)));}
static Iv RR(Iv v,Iv e,Iv t){v=Iv(max(0.,v.h)); e=Iv(max(0.,e.h)); t=H(t); if(!(v.h<=.04&&t.h<.55)) throw No(); Iv r(.4),o(1),two(2); for(int i=0;i<30;i++){Iv x=H((v*(o-r)+e*t*t/(o-r))/(o-r-t)); if(x.h<r.h) r=x;} for(int i=0;i<30;i++){Iv x=H((v+Iv(3)*r*r+(e*t*t+two*t*r*r)/sqr(o-r))*Iv(.5)); if(x.h<r.h) r=x;} return r;}
static Iv pw(Iv x,Iv p){return x.h<=0?Iv(0):x.l<=0?Iv(0,Exp(p*Log(H(x))).h):Exp(p*Log(x));}
struct Extra{Iv r5,v5,e5;};
static X5 step(int n,X5 x,double b,double&gap,Extra*ex=nullptr){Iv o(1),two(2),hf(.5),u=x.u,d=x.d,nu=two+o/Iv(n),od=o-d; Iv S1=H((o+x.e1)*sqr(two+u)*hf),S2=L((o-x.v)*sqr(o+sqr(od))*hf),G=S1-S2; if((two*(o-x.v)*od*(o+sqr(od))).l>=((o+x.e1)*(two+u)).h) G=(o+x.e1)*sqr(two-d+u)*hf-S2;
  Iv s,x0,x1; sq(S1,S2,G,s,x0,x1); Iv ob=H(o-pw(od,nu)+pw(u,nu)),sn=pw(s,nu); if(!((pw(x0,nu)+pw(x1,nu)-sn).l>(ob*ob).h)) throw No(); Iv y=L(o-(sn+ob*ob)/pw(x0,nu)); if(!(y.l>0)) throw No(); Iv q=L(pw(y,two/nu)),d_=H(o-q),u_=H(sqr(s/x0)),dnn=o-Sqrt(q);
  Iv t1=H((two+s*s)/sqr(o+sqr(od))),t2=L(o-sqr((o+x.v)/(o-x.v))*hf),s2,e1,r,r_,a0,a1,sr=s/x0; for(int i=0;i<4;i++){Iv A=(o+x.e2)*sqr(two+sr)*hf,B=t2*sqr(o+q),g=A-B; if((Iv(4)*t2*Sqrt(q)*(o+q)).l>=((o+x.e2)*(two+sr)).h) g=(o+x.e2)*sqr(two-dnn+sr)*hf-B; sq(H(A),L(B),g,s2,a0,a1); e1=Iv(max(0.,(two*(two+s2*s2)/sqr(o+q)-o).h)); r=RR(x.v,e1,t1); r_=H(two*r*r/(o-x.v)); Iv z=L(sqr(o-r_)*hf); if(z.l>t2.l) t2=z;}
  if(!(r_.h<.3)) throw No(); Iv DD=e1+o-sqr(o-r_),e2=H(Iv(4)*DD/sqr(o-r_)+Iv(8)*sqr(sqr(r_))/sqr(sqr(o-r_))),v4=Iv(max(0.,(o-sqr(S2-s*s)/sqr(two+sqr(sqr(u)))).h)),t4=H((two+sqr(sqr(s)))/sqr(o+sqr(sqr(od)))),e4=Iv(max(0.,(two*(two+sqr(sqr(s2)))/sqr(o+q*q)-o).h)),r4=RR(v4,e4,t4),p4=H(two*r4*r4/(o-v4));
  Iv v5=Iv(max(0.,(o-sqr((S2-s*s)*hf)/sqr(o+u*u*hf)).h)),t5=H((two+s*s)/sqr(o+sqr(sqr(od)))),e5=Iv(max(0.,(two*(two+s2*s2)/sqr(o+sqr(q))-o).h)),r5=RR(v5,e5,t5); if(ex){ex->r5=r5;ex->v5=v5;ex->e5=e5;} gap=(Log((o-v5)/(two*r5+Iv(1e-300)))/Iv(b)).l; X5 z; z.u=u_; z.d=d_; z.e1=e1; z.e2=e2; z.v=H(o-sqr(o-p4)); return z;}
static double closes(int n,X5 x,double b){double g=INF; try{for(int i=0;i<40;i++){double m=max({x.u.h,x.d.h,x.e1.h,x.e2.h,x.v.h}); if(m<=1e-11) return min(g,(-Log(Iv(2400)*Iv(max(m,1e-200)))/Iv(b)).l); double h; x=step(n,x,b,h); g=min(g,h); n*=2; b*=2;}}catch(No&){}catch(runtime_error&){} return -1;}
// lower bound of the staggered order (Lemmas 6 and 7 of the claim) from the five numbers at (n,b) and an upper bound D of <1+q_0 q_1> on the ring of 4n sites; <= 0: no statement
static double order_from(int n,double b,X5 x,Iv D){Iv o(1),two(2),od=o-x.d,zm=o+sqr(sqr(od)),A(0); for(int y=3;y<n;y+=2){Iv ka=x.u.h>0?H(pw(x.u/od,Iv(y-1)/Iv(n))):Iv(0),nu=o-Iv(y)*D-ka; if(nu.l>0){Iv a=L((zm*nu-two*x.u*x.u*(two+x.u))/(two-ka*zm)); if(a.l>A.l) A=a;}}
  if(!(A.l>0)) return -1; try{for(int i=0;i<40;i++){double m=max({x.u.h,x.d.h,x.e1.h,x.e2.h,x.v.h}); if(m<=1e-11) return A.l-1.1e-6; Extra E; double g; X5 x1=step(n,x,b,g,&E); Iv ro=H(two*E.r5*E.r5/(o-E.v5)),De=H(Sqrt(Iv(max(0.,(E.e5+o-sqr(o-ro)).h)))),tv=De/(o-ro)+two*Iv(max(E.r5.h,ro.h));
      Iv g0=(two*A*sqr(o-x.d)-Iv(3)*(two+x.u)*pw(x.u,Iv(2*n-1)/Iv(n)))/(two+sqr(sqr(x.u))); A=L(((o+sqr(o-x1.d))*(g0-tv)-Iv(3)*(two+x1.u)*pw(x1.u,Iv(2*n-1)/Iv(2*n)))*Iv(.5)); if(!(A.l>0)) return -1; x=x1; n*=2; b*=2;}}catch(No&){}catch(runtime_error&){} return -1;}
int main(int c,char**v){const double ORD=getenv("ORD")?atof(getenv("ORD")):0.4; const double GMIN=getenv("GMIN")?atof(getenv("GMIN")):0.3; int N=atoi(v[1]),from=atoi(v[3]),to=atoi(v[4]); if(c>6) THREADS=atoi(v[6]); vector<vector<string>> Bx; {ifstream f(v[2]); string l; while(getline(f,l)){if(l.empty()||l[0]=='#') continue; stringstream s(l); vector<string> t(5); for(auto&x:t) s>>x; Bx.push_back(t);}}
  set<string> done; {ifstream f(v[5]); string l; while(getline(f,l)) done.insert(l.substr(0,l.find(" | ")));} FILE*out=fopen(v[5],"a"); map<int,vector<Blk>> G; const int n0=min(N,8); for(int k:{N-2,N,n0-2,n0}) if(!G.count(k)) G[k]={ordered(k,1),ordered(k,-1)}; map<int,Ring> Rg; for(int k:{N-2,N-1,N,n0-2,n0-1,n0}) if(!Rg.count(k)) Rg[k]=ring(k); int bad=0,cnt=0; auto now=[]{return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}; double T0=now();
  for(int li=from;li<min<int>(to,Bx.size());li++){auto&t=Bx[li]; string key=t[0]+" "+t[1]+" "+t[2]+" "+t[3]+" "+t[4]; cnt++; if(done.count(key)) continue; double U1=strtod(t[0].c_str(),0),U2=strtod(t[1].c_str(),0),w1=strtod(t[2].c_str(),0),w2=strtod(t[3].c_str(),0),b=strtod(t[4].c_str(),0),t1=now(); bool inf=max({U2,-U1,w2})==INF; double cor=U1>=0?U1:U2,cu=max(-12*w1,min(12*w1,cor));   // cu lies below cor in the cone
    bool ok=true; double gm=INF,od=-1; int nf=0; X5 top,last; try{ map<int,double> X; for(int k:{N-2,N-1,N}){Iv tot(0); for(auto&p:Rg[k].S) tot=tot+Iv(p.first)*Iv(trace_up(p.second,cu,w1,b)); if(k!=N-1) for(auto&B:G[k]){Low r=lowest(B,cu,w1); double rq=r.t+Vof(cu,w1)*r.c1-cu/2*r.c0+1e-9*(1+fabs(cu)+w1); tot=tot-Exp(Iv(-b)*Iv(rq));} X[k]=max(0.,tot.h);}
      map<pair<double,double>,vector<Low>> mem[16]; auto low=[&](int k,double U,double w)->vector<Low>&{auto&m=mem[k]; auto it=m.find({U,w}); if(it!=m.end()) return it->second; vector<Low> r; for(auto&B:G[k]) r.push_back(lowest(B,U,w)); return m[{U,w}]=r;};
      auto F=[&](int k,double U,double w,double b){auto&r=low(k,U,w); return Log(Exp(Iv(-b)*Iv(r[0].lo))+Exp(Iv(-b)*Iv(r[1].lo)));}; const Iv L2=Log(Iv(2)); Iv o(1),two(2),hf(.5);
      auto fin=[&](double a1,double a2,double y1,double y2)->double{ vector<pair<double,double>> P; vector<Low> tr; if(inf) P={{cor,w1}}; else{P={{a1,y1},{a1,y2},{a2,y1},{a2,y2}}; tr=low(N,(a1+a2)/2,(y1+y2)/2);} Iv X6(0,X[N-2]),X8(0,X[N]),Z7(0,X[N-1]),h(N/2.);
        auto lo=[&](double U,double w,double b){if(inf) return L2; Iv s(0); for(auto&r:tr){double er=1e-9; s=s+Iv(r.t-er,r.t+er)+(Iv(max(U/2,0.))+Iv(w))*Iv(r.c1*(1-1e-11),r.c1*(1+1e-11))-Iv(U/2)*Iv(r.c0*(1-1e-11),r.c0*(1+1e-11));} return L2-Iv(b/2)*s;};
        auto mn=[](Iv a,Iv b){return Iv(min(a.l,b.l));}; auto mx=[](Iv a,Iv b){return Iv(max(a.h,b.h));}; Iv Pm(1e9),Vm(-1e9),l8(1e9),Em(-1e9),Fm(-1e9),Tm(1e9); for(auto&p:P){Iv a6=F(N-2,p.first,p.second,b),a8=F(N,p.first,p.second,b),A6=F(N-2,p.first,p.second,2*b),A8=F(N,p.first,p.second,2*b),B8=F(N,p.first,p.second,4*b),e8=lo(p.first,p.second,b),E8=lo(p.first,p.second,2*b);
          Iv tb=inf?L2:(o+h)*e8-h*a6-h*H(X6)*hf, t2=inf?L2:(o+h)*E8-h*A6-h*H(X6)*H(X6)*hf; Pm=mn(Pm,tb-two*a8); Tm=mn(Tm,t2-Iv(4)*a8); Vm=mx(Vm,a6*hf-(hf-o/Iv(N))*e8); l8=mn(l8,e8); Em=mx(Em,A8-two*e8); Fm=mx(Fm,B8-two*E8);}
        Iv q=Iv(N)/Iv(N-1),PP=L(Exp(Pm-H(X8))),V=H(Exp(q*Log((Exp(Vm+H(X6)*Iv(.25))+H(Z7)*Exp(-(l8/q)))*hf))),et=two*V-o; if(!(V.h<1)) return -1; auto hh=[&](Iv y){return (o-PP-two*y*(o-y))/(o-y);}; Iv r=mx(Iv(0),mx(hh(PP),hh(V))),u=H(r/PP),v1=(PP-V*V)/(o-V); if(!(v1.l>0&&V.h<(o-u).l)) return -1; auto z=[](Iv a){return Iv(max(0.,a.h));};
        X5 x; x.u=u; x.d=z(o-v1/V); x.e1=z(two*Exp(Em+sqr(H(X8))*hf)-o); x.e2=z(two*Exp(Fm+sqr(sqr(H(X8)))*hf)-o); x.v=z(o-Iv(8)*Exp(Tm-two*H(X8))/sqr(o+sqr(et))); if(max({x.u.h,x.d.h,x.e1.h,x.e2.h,x.v.h})>.06) return -1; last=x; return closes(N,x,b);};
      function<bool(double,double,double,double,int)> rec=[&](double a1,double a2,double y1,double y2,int dep){double g=-1; try{g=fin(a1,a2,y1,y2);}catch(No&){} if(g>=GMIN){gm=min(gm,g);nf++; top.u=Iv(max(top.u.h,last.u.h)); top.d=Iv(max(top.d.h,last.d.h)); top.e1=Iv(max(top.e1.h,last.e1.h)); top.e2=Iv(max(top.e2.h,last.e2.h)); top.v=Iv(max(top.v.h,last.v.h)); return true;} if(inf||dep>=18) return false; if((a2-a1)/5>y2-y1){double m=(a1+a2)/2; return rec(a1,m,y1,y2,dep+1)&&rec(m,a2,y1,y2,dep+1);} double m=(y1+y2)/2; return rec(a1,a2,y1,m,dep+1)&&rec(a1,a2,m,y2,dep+1);};
      ok=rec(U1,U2,w1,w2,0);
      double X6D=X[n0-2]; if(n0!=N){Iv tot(0); for(auto&p:Rg[n0-2].S) tot=tot+Iv(p.first)*Iv(trace_up(p.second,cu,w1,b)); for(auto&B:G[n0-2]){Low r=lowest(B,cu,w1); double rq=r.t+Vof(cu,w1)*r.c1-cu/2*r.c0+1e-9*(1+fabs(cu)+w1); tot=tot-Exp(Iv(-b)*Iv(rq));} X6D=max(0.,tot.h);}
      map<pair<double,double>,double> UP; auto upper=[&](double U,double w){auto it=UP.find({U,w}); if(it!=UP.end()) return it->second; double u=max(-12*w,min(12*w,U)); double S[3]; for(int k=0;k<3;k++){Iv t(0); for(auto&p:Rg[n0-2+k].S) t=t+Iv(p.first)*Iv(trace_up(p.second,u,w,b)); S[k]=t.h;} return UP[{U,w}]=(Iv(4*N-n0)/Iv(n0-1)*Log((Sqrt(Iv(S[0])*Iv(S[2]))+Iv(S[1]))*hf)+Log(Iv(S[2]))).h;};
      function<double(double,double,double,double,int)> ordr=[&](double a1,double a2,double y1,double y2,int dep)->double{double co=a1>=0?a1:a2,fa=a1>=0?a2:a1,best=-1; Iv lw=L2; if(!inf){auto&r=low(n0,fa,y2); Iv z(0),V2=Iv(max(fa/2,0.))+Iv(y2); Iv e[2]; for(int k=0;k<2;k++) e[k]=Exp(-(Iv(b)*(Iv(r[k].t+1e-9)+V2*Iv(r[k].c1*(1+1e-11))-Iv(fa/2)*(fa>0?Iv(r[k].c0*(1-1e-11)):Iv(r[k].c0*(1+1e-11)))))); Iv l8=Log(e[0]+e[1]),l6=F(n0-2,fa,y2,b)+Iv(X6D)*hf; lw=l8+Iv(4*N-n0)*hf*(l8-l6);}
        for(double f:{.1,.18,.28}){double w=y1-f*y1; Iv D=Iv(max(0.,((Iv(upper(co,w))-lw)/(Iv(4*N)*Iv(b)*(Iv(y1)-Iv(w)))).h)); best=max(best,order_from(N,b,top,D));}
        if(!inf&&dep<6&&best<ORD){double q; if((a2-a1)/4>y2-y1){double m=(a1+a2)/2; q=min(ordr(a1,m,y1,y2,dep+1),ordr(m,a2,y1,y2,dep+1));} else{double m=(y1+y2)/2; q=min(ordr(a1,a2,y1,m,dep+1),ordr(a1,a2,m,y2,dep+1));} best=max(best,q);} return best;}; if(ok) od=ordr(U1,U2,w1,w2,0); if(getenv("SHOW")) printf("rest %d: %.3e  odd ring: %.3e  rest %d: %.3e\n",N-2,X[N-2],X[N-1],N,X[N]);
    }catch(runtime_error&e){ok=false; printf("%s: %s\n",key.c_str(),e.what());} bad+=!ok; fprintf(out,"%s | %s N %d fine %d gap %.4f order %.4f s %.1f\n",key.c_str(),ok?"OK":"FAIL",N,nf,gm,od,now()-t1); fflush(out);}
  printf("lines %d failed %d s %.1f\n",cnt,bad,now()-T0);}
