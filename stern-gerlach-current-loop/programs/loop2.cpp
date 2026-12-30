// PROGRAM 2: the same certified numbers as loop1.py, written separately (no code shared, other field enclosures).  Sections 3 to 5 of the paper.
// Field: natural interval extension of Taylor jets (order 3) on small cells, orders 0 to 2 by the mean value form; no transported jets, no Cauchy estimates.
// c++ -O2 -std=c++17 -ffp-contract=off loop2.cpp -o loop2 ;  ./loop2 H | Huniform | 107Ag | 109Ag | zero ;  ./loop2 field | fieldold  (cells on standard input, for field_check.py)
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <array>
#include <algorithm>
#include <sys/resource.h>
#include <unistd.h>
using namespace std; typedef double D; const D INF = HUGE_VAL;
struct Fail { string s; };
static D lo_(D x) { return nextafter(x, -INF); } static D hi_(D x) { return nextafter(x, INF); }
struct I { D l, h; I(D a = 0) : l(a), h(a) {} I(D a, D b) : l(a), h(b) {} D m() const { return max(fabs(l), fabs(h)); } };
I operator+(I a, I b) { return I(lo_(a.l+b.l), hi_(a.h+b.h)); } I operator-(I a) { return I(-a.h, -a.l); } I operator-(I a, I b) { return a+(-b); }
I operator*(I a, I b) { D p = a.l*b.l, q = a.l*b.h, r = a.h*b.l, s = a.h*b.h; return I(lo_(min(min(p,q),min(r,s))), hi_(max(max(p,q),max(r,s)))); }
I inv(I a) { if (!(a.l > 0 || a.h < 0)) throw Fail{"division by zero"}; return I(lo_(1/a.h), hi_(1/a.l)); }
I sq(I a) { D p = a.l*a.l, q = a.h*a.h; return I(a.l <= 0 && a.h >= 0 ? 0 : lo_(min(p,q)), hi_(max(p,q))); } I sqrtI(I a) { if (!(a.l > 0)) throw Fail{"root of zero"}; return I(lo_(sqrt(a.l)), hi_(sqrt(a.h))); }
I cut(I a, I b) { return I(max(a.l,b.l), min(a.h,b.h)); }
// ---- jets: 20 Taylor coefficients
int ex[20][3], id[4][4][4], np_[20]; int pa[20][20], pb[20][20]; D fac[20];
void tables() { int n = 0; for (int t = 0; t < 4; t++) for (int i = t; i >= 0; i--) for (int j = t-i; j >= 0; j--) { ex[n][0]=i; ex[n][1]=j; ex[n][2]=t-i-j; id[i][j][t-i-j]=n; D f[4]={1,1,2,6}; fac[n]=f[i]*f[j]*f[t-i-j]; n++; }
  for (int c = 0; c < 20; c++) { np_[c]=0; for (int a = 0; a < 20; a++) { int i=ex[c][0]-ex[a][0], j=ex[c][1]-ex[a][1], k=ex[c][2]-ex[a][2]; if (i>=0&&j>=0&&k>=0) { pa[c][np_[c]]=a; pb[c][np_[c]++]=id[i][j][k]; } } } }
struct T { I c[20]; };
T operator+(const T&a, const T&b) { T r; for (int i=0;i<20;i++) r.c[i]=a.c[i]+b.c[i]; return r; } T operator-(const T&a, const T&b) { T r; for (int i=0;i<20;i++) r.c[i]=a.c[i]-b.c[i]; return r; }
T operator*(const T&a, const T&b) { T r; for (int c=0;c<20;c++) { I s; for (int p=0;p<np_[c];p++) s=s+a.c[pa[c][p]]*b.c[pb[c][p]]; r.c[c]=s; } return r; }
T sc(const T&a, I k) { T r; for (int i=0;i<20;i++) r.c[i]=a.c[i]*k; return r; } T cadd(T a, I k) { a.c[0]=a.c[0]+k; return a; }
T sqr(const T&a) { T r=a*a; r.c[0]=cut(r.c[0], sq(a.c[0])); return r; }
T compose(const T&a, const I g[4]) { T d=a; d.c[0]=I(0); T d2=d*d, d3=d2*d; T r=sc(d,g[1])+sc(d2,g[2])+sc(d3,g[3]); r.c[0]=g[0]; return r; }     // g = Taylor coefficients of an outer function on the interval a.c[0]
T tinv(const T&a) { I q=inv(a.c[0]); I g[4]={q,-(q*q),q*q*q,-(q*q*q*q)}; return compose(a,g); }
T tsqrt(const T&a) { I s=sqrtI(a.c[0]), q=inv(a.c[0]); I g[4]={s,s*q*I(.5),-(s*q*q*I(.125)),s*q*q*q*I(.0625)}; return compose(a,g); }
T tisqrt(const T&a) { I s=inv(sqrtI(a.c[0])), q=inv(a.c[0]); I g[4]={s,-(s*q*I(.5)),s*q*q*I(.375),-(s*q*q*q*I(.3125))}; return compose(a,g); }
T var(I v, int ax) { T r; r.c[0]=v; int e[3]={0,0,0}; e[ax]=1; r.c[id[e[0]][e[1]][e[2]]]=I(1); return r; }
I der(const T&a, int p, int q=-1, int r=-1) { int e[3]={0,0,0}; e[p]++; if(q>=0)e[q]++; if(r>=0)e[r]++; int n=id[e[0]][e[1]][e[2]]; return a.c[n]*I(fac[n]); }
// ---- magnet (mm, T)
struct Mag { D a=1.4, h=1.6, Lam=45, rw=1.2, k, extra=0; } M;
// one straight side: coordinates u (along the current, from its start), p, q (across), length Lg: F = int_0^Lg ds/((u-s)^2+p^2+q^2)^{3/2};  B = k (t x d) F
bool OLD=false;
T side(const T&u, const T&p, const T&q, D Lg) { T d2=sqr(p)+sqr(q), v=cadd(u,I(-Lg)); T R1=tsqrt(sqr(u)+d2), R2=tsqrt(sqr(v)+d2); T i1=tisqrt(sqr(u)+d2), i2=tisqrt(sqr(v)+d2);
  if (u.c[0].h < 0) { T N=i1*tinv(R1-u), Fa=i2*tinv(R2-v); return OLD ? Fa-N : N-Fa; }                      // before the start of the side: near end minus far end (OLD = wrong sign, control only)
  if (u.c[0].l > 0) return sc(tinv(d2),I(2))-i1*tinv(R1+u)-i2*tinv(R2-v);                                   // alongside
  return (u*i1-v*i2)*tinv(d2); }
void field(I X, I Y, I Z, T B[3]) { T x=var(X,0), y=var(Y,1), z=var(Z,2); I k(M.k); T zero; for (int i=0;i<20;i++) zero.c[i]=I(0);
  T xp=cadd(x,I(-M.a)), xm=cadd(x,I(M.a)), y2=cadd(y,I(-M.Lam)); T Fr=side(y,xp,z,M.Lam), Fl=side(y,xm,z,M.Lam);           // right side: current +y, left side: -y ;  e_y x (dx,0,z) = (z,0,-dx)
  B[0]=sc(z*(Fr-Fl),k); B[2]=sc(xm*Fl-xp*Fr,k);
  T Ff=side(xm,y,z,2*M.a), Fb=side(xm,y2,z,2*M.a);                                                          // front side (y=0): current +x, back side: -x ;  e_x x (0,dy,z) = (0,-z,dy)
  B[1]=sc(z*(Fb-Ff),k); B[2]=B[2]+sc(y*Ff-y2*Fb,k); B[2].c[0]=B[2].c[0]+I(M.extra); }
// orders 0, 1, 2 improved by the mean value form: coefficient at the centre of the cell + radius x next order on the cell
void fieldmv(I X, I Y, I Z, T B[3]) { field(X,Y,Z,B); T Q[3]; I v[3]={X,Y,Z}; D m[3], w[3]; for(int a=0;a<3;a++){ m[a]=(v[a].l+v[a].h)/2; w[a]=hi_(max(v[a].h-m[a],m[a]-v[a].l)); } field(I(m[0]),I(m[1]),I(m[2]),Q);
  for(int o=2;o>=0;o--) for(int g=0;g<20;g++) if(ex[g][0]+ex[g][1]+ex[g][2]==o) for(int i=0;i<3;i++){ I s=Q[i].c[g]; for(int a=0;a<3;a++){ int e[3]={ex[g][0],ex[g][1],ex[g][2]}; e[a]++; s=s+I(-w[a],w[a])*I(e[a])*B[i].c[id[e[0]][e[1]][e[2]]]; } B[i].c[g]=cut(B[i].c[g],s); } }
struct Cell { D r1[3], r2[3][3], r3[3][3][3], s1[3], s2[3][3], s3[3][3][3], b0, b1, dz0, dz1, dx, dB[3], h2, h3; bool bad; };
D nrm(const I v[3]) { return hi_(hi_(sqrt(hi_(hi_(v[0].m()*v[0].m())+hi_(hi_(v[1].m()*v[1].m())+hi_(v[2].m()*v[2].m()))))))*(1+1e-15); }
D perp(const I v[3], const I n[3]) { I t=v[0]*n[0]+v[1]*n[1]+v[2]*n[2]; I w[3]; for(int i=0;i<3;i++) w[i]=v[i]-t*n[i]; return min(nrm(w),nrm(v)); }
Cell make(I X, I Y, I Z, bool full) { Cell c; memset(&c,0,sizeof c); T B[3]; fieldmv(X,Y,Z,B); I bb=sq(B[0].c[0])+sq(B[1].c[0])+sq(B[2].c[0]); I DB[3][3], H[3][3][3]; D q2=0,q3=0;
  for(int a=0;a<3;a++){ for(int i=0;i<3;i++) DB[a][i]=der(B[i],a); c.dB[a]=nrm(DB[a]); for(int b=0;b<3;b++) for(int i=0;i<3;i++){ H[a][b][i]=der(B[i],a,b); q2+=H[a][b][i].m()*H[a][b][i].m(); if(full) for(int e=0;e<3;e++){ D t=der(B[i],a,b,e).m(); q3+=t*t; } } } c.h2=sqrt(q2)*(1+1e-12); c.h3=sqrt(q3)*(1+1e-12);
  if(!(bb.l>0)){ c.bad=true; c.b1=sqrt(bb.h)*(1+1e-12); return c; } I be=sqrtI(bb), ib=inv(be), n[3], db[3], Dn[3][3]; for(int i=0;i<3;i++) n[i]=cut(B[i].c[0]*ib, I(-1,1)); c.b0=be.l; c.b1=be.h;
  for(int a=0;a<3;a++){ I t; for(int i=0;i<3;i++) t=t+n[i]*DB[a][i]; db[a]=t; for(int i=0;i<3;i++) Dn[a][i]=(DB[a][i]-n[i]*t)*ib; c.r1[a]=nrm(Dn[a]); c.s1[a]=t.m(); } c.dz0=db[2].l; c.dz1=db[2].h; c.dx=db[0].m(); if(!full) return c;
  I dd[3][3], Hn[3][3][3]; for(int a=0;a<3;a++) for(int b=a;b<3;b++){ I t; for(int i=0;i<3;i++) t=t+DB[a][i]*DB[b][i]+B[i].c[0]*H[a][b][i]; t=(t-db[a]*db[b])*ib; dd[a][b]=dd[b][a]=t; I v[3]; for(int i=0;i<3;i++){ v[i]=(H[a][b][i]-n[i]*t-db[a]*Dn[b][i]-db[b]*Dn[a][i])*ib; Hn[a][b][i]=Hn[b][a][i]=v[i]; } c.r2[a][b]=c.r2[b][a]=perp(v,n); c.s2[a][b]=c.s2[b][a]=t.m(); }
  // third order: beta d_abe beta = sum of products ... ; n_abe = (B_abe - n b_abe - sum b_ab n_e - sum b_a n_be)/beta
  for(int a=0;a<3;a++) for(int b=a;b<3;b++) for(int e=0;e<3;e++){ I t; for(int i=0;i<3;i++) t=t+H[a][e][i]*DB[b][i]+DB[a][i]*H[b][e][i]+DB[e][i]*H[a][b][i]+B[i].c[0]*der(B[i],a,b,e); t=(t-dd[a][e]*db[b]-db[a]*dd[b][e]-db[e]*dd[a][b])*ib; I v[3];
    for(int i=0;i<3;i++) v[i]=(der(B[i],a,b,e)-n[i]*t-dd[a][b]*Dn[e][i]-dd[a][e]*Dn[b][i]-dd[b][e]*Dn[a][i]-db[a]*Hn[b][e][i]-db[b]*Hn[a][e][i]-db[e]*Hn[a][b][i])*ib; c.r3[a][b][e]=c.r3[b][a][e]=(perp(v,n)+c.r1[a]*c.r1[b]*c.r1[e])*(1+1e-14); c.s3[a][b][e]=c.s3[b][a][e]=t.m(); }
  return c; }
// ---- constants
const D pi=3.141592653589793, hb=1.054571817e-34, h_=2*pi*hb, qe=1.602176634e-19, me=9.1093837e-31, mp=1.67262192e-27, u_=1.66053907e-27, eps0=8.8541878e-12, kB=1.380649e-23, mue=9.2740101e-24*1.00115966, muN=5.05078374e-27, mr=me*mp/(me+mp), a0=4*pi*eps0*hb*hb/(mr*qe*qe);
struct Atom { D M, A, mn, d; bool H; } At;
Atom pick(string s) { if (s=="H") return {me+mp, h_*1.420405752e9, 2.79284734*muN, qe*qe*a0*a0/(4*mr), true}; if (s=="107Ag"||s=="zero") return {106.905*u_, -h_*1.7125e9, -.11368*muN, 1e-27, false}; return {108.905*u_, -h_*1.9769e9, -.13069*muN, 1e-27, false}; }
struct Spin { D gR, gJ, LR, LR2, LJ, LJ2, t1, t2, t3, m0, m1; };
Spin spin(D bl, D bh) { bl*=1-1e-12; bh*=1+1e-12; D A=At.A, S=fabs(A), P=mue+At.mn, N=mue-At.mn; Spin s; auto rt=[&](D b){ return sqrt(A*A+4*P*P*b*b); };
  auto e12=[&](D b){ return A/2-2*At.mn*b-A*A/(2*(rt(b)+2*P*b)); }; auto e43=[&](D b){ return A/2+2*At.mn*b+A*A/(2*(rt(b)+2*P*b)); }; auto e13=[&](D b){ return A/2+N*b+rt(b)/2; }; auto e42=[&](D b){ return A/2-N*b-rt(b)/2; };
  // enclosures on [bl,bh]: value at the middle plus sup|derivative| x half width
  D bm=(bl+bh)/2, w=(bh-bl)/2, d1=max(fabs(N-2*P*P*bl/rt(bl)), fabs(N-2*P*P*bh/rt(bh))), d3=N+2*P*P*bh/rt(bh), dd=2*P*P*A*A/pow(rt(bl),3); D v[4]={e12(bm),e43(bm),e13(bm),e42(bm)}, dv[4]={d1,d1,d3,d3}; s.gR=INF; s.LR=s.LR2=0;
  for(int i=0;i<4;i++){ D g=(fabs(v[i])-dv[i]*w)*(1-1e-11)-1e-12*S; if(!(g>0)) throw Fail{"levels not separated"}; s.gR=min(s.gR,g); s.LR=max(s.LR,dv[i]/g); s.LR2=max(s.LR2,dd/g); }
  s.gJ=rt(bl); s.LJ=4*P*P*bh/(rt(bl)*rt(bl)); s.LJ2=4*P*P*A*A/pow(rt(bl),4); D q=2*P/S, x0=bl*q, x1=bh*q, y=1+x0*x0; s.t1=q/(2*y); s.t2=q*q*min(x1/(y*y),.3248); s.t3=q*q*q*min(1.,max(1.,3*x1*x1-1)/(y*y*y)); s.m0=min(N,2*P*P*bl/rt(bl)); s.m1=max(N,2*P*P*bh/rt(bh)); return s; }
struct Str { D G1[3], G2[3][3], G3[3][3][3], h1[3], h2[3][3], h3[3][3][3], E[3], r1[3], r2[3][3], s1[3], hess, b0; };
void structure(const Cell&c, Str&o) { Spin s=spin(c.b0,c.b1); const D q2=1.4142135623730951; D H1=s.t1+s.LR, H2=s.t1*s.t1+s.t2+2*s.t1*s.LR+s.LR2+2*s.LR*s.LR, K2=s.t2+s.t1*s.LJ, K3=s.t3+2*s.t2*s.LJ+s.t1*(s.LJ2+2*s.LJ*s.LJ); D r1[3],s1[3],r2[3][3],s2[3][3]; const D up=1+1e-9;
  auto mx=[&](D&a, D b){ a=max(a,b*up); }; o.b0=min(o.b0,c.b0); for(int a=0;a<3;a++){ r1[a]=c.r1[a]*1e3; s1[a]=c.s1[a]*1e3; for(int b=0;b<3;b++){ r2[a][b]=c.r2[a][b]*1e6; s2[a][b]=c.s2[a][b]*1e6; } }
  for(int a=0;a<3;a++){ mx(o.r1[a],r1[a]); mx(o.s1[a],s1[a]); mx(o.G1[a],r1[a]+s.t1*s1[a]); mx(o.h1[a],q2*(r1[a]/s.gR+s.t1*s1[a]/s.gJ)); mx(o.E[a],q2*(r2[a][a]+H1*r1[a]*s1[a]+s.t1*s2[a][a]+K2*s1[a]*s1[a]));
    for(int b=0;b<3;b++){ mx(o.r2[a][b],r2[a][b]); mx(o.G2[a][b],r2[a][b]+s.t1*r1[a]*s1[b]+s.t2*s1[a]*s1[b]+s.t1*s2[a][b]); mx(o.h2[a][b],q2*((r2[a][b]+H1*r1[a]*s1[b])/s.gR+(s.t1*s2[a][b]+K2*s1[a]*s1[b])/s.gJ));
      for(int e=0;e<3;e++){ D R=c.r3[a][b][e]*1e9, S3=c.s3[a][b][e]*1e9, mix=s2[a][b]*s1[e]+s2[a][e]*s1[b]+s1[a]*s2[b][e], cr=r2[a][b]*s1[e]+r2[a][e]*s1[b], ss=s1[b]*s1[e], sss=s1[a]*ss;
        mx(o.G3[a][b][e],R+s.t1*cr+r1[a]*((s.t1*s.t1+s.t2)*ss+s.t1*s2[b][e])+s.t1*S3+s.t2*mix+s.t3*sss); mx(o.h3[a][b][e],q2*((R+H1*cr+r1[a]*(H2*ss+H1*s2[b][e]))/s.gR+(s.t1*S3+K2*mix+K3*sss)/s.gJ)); } } }
  D row=0, fr=0, g2=0, P=mue+At.mn; for(int a=0;a<3;a++){ D t=0; for(int b=0;b<3;b++){ t+=s2[a][b]; fr+=s2[a][b]*s2[a][b]; } row=max(row,t); g2+=s1[a]*s1[a]; } mx(o.hess,(s.m1+2*At.d*c.b1)*min(row,sqrt(fr))+(2*P*P*At.A*At.A/pow(At.A*At.A+4*P*P*c.b0*c.b0,1.5)+2*At.d)*g2); }
// ---- whole space (Section 3.2 of the paper): smearing density c (1-(r/rw)^24)^4
struct Glob { D b, g1, g1h, g2, g3; } GL;
void whole() { const int n=2000; vector<D> q(n+1); D N=0, co[5], bi[5]={1,-4,6,-4,1}; for(int m=0;m<5;m++){ co[m]=bi[m]/(3+24*m); N+=co[m]; } auto Q=[&](D t){ D s=0; for(int m=0;m<5;m++) s+=co[m]*pow(t,24*m); return s/N; };
  for(int i=0;i<=n;i++) q[i]=Q((D)i/n)*(1+1e-9); for(int i=n-1;i>=0;i--) q[i]=max(q[i],q[i+1]); auto qf=[&](D r){ return r<1 ? q[(int)floor(r*n)] : 1/(r*r*r); }; const D ds=.02, SM=40; D A=M.a/M.rw;
  auto G=[&](D d, D y0, D y1){ D s=0; for(D t=0;t<SM;t+=ds){ D v=qf(sqrt(d*d+t*t)); D w=(t<y0?min(ds,y0-t):0)+(t<y1?min(ds,y1-t):0); s+=v*w; } return s+((y0>SM)+(y1>SM))*.5/(SM*SM); };
  auto Tn=[&](D d0, D d1, D y0, D y1){ D s=0; for(D t=0;t<SM;t+=ds){ D v=qf(sqrt(d0*d0+t*t))*max(0.,3*d1*d1/(d1*d1+t*t)-1); D w=(t<y0?min(ds,y0-t):0)+(t<y1?min(ds,y1-t):0); s+=v*w; } return max(G(d0,y0,y1),s+2*1.5*d1*d1/pow(SM,4)); };
  D best=0, bb=0, lng=0; const D L=1e9; vector<D> sT, sF, e; for(D d=0;d<6;d+=.05){ e.push_back(d); sT.push_back(Tn(d,d+.05,A,A)); sF.push_back((d+.05)*G(d,A,A)); } for(int i=(int)e.size()-2;i>=0;i--){ sT[i]=max(sT[i],sT[i+1]); sF[i]=max(sF[i],sF[i+1]); }
  for(D y=0;y<5;y+=.25){ int iy=(int)(y/.05); D y1=y+.25>=5-1e-9?L:y+.25; for(D d=0;d<A-1e-12;d+=A/30){ D d1=d+A/30, f=0, t=0; for(D p=2*A-d1;p<6;p+=.1){ t=max(t,Tn(p,p+.1,L,y1)); f=max(f,(p+.1)*G(p,L,y1)); } f=max(f,2./6*1.05); D l=Tn(d,d1,L,y1)+t; lng=max(lng,l); best=max(best,l+sT[iy]); bb=max(bb,d1*G(d,L,y1)+f+sF[iy]); } }
  D far=6*A/pow(M.Lam/2/M.rw,2), k=M.k*1e-3, w=M.rw*1e-3; GL.g1=max(max(best+far,lng+1.0001+far),2*sT[0]+2.0002)*k/(w*w)*(1+1e-6); GL.g1h=GL.g1*sqrt(3.); GL.b=(bb+far)*k/w*(1+1e-6);
  // second and third derivatives, crude: HS norms of D^2, D^3 of the radial kernel r Q/r^3 inside (bounded by term-by-term sums), outside sqrt90/r^4, sqrt2520/r^5
  D m2=sqrt(90.), m3=sqrt(2520.); for(int i=0;i<n;i++){ D t0=(D)i/n, t1=(D)(i+1)/n; auto rg=[&](auto cf, int sh){ D l=0,h=0; for(int m=1;m<5;m++){ D c=co[m]*cf(24.*m)/N; int p=24*m-sh; D x=c*pow(t0,p), y=c*pow(t1,p); l+=min(x,y); h+=max(x,y); } return max(fabs(l),fabs(h)); };
    D F2=rg([](D e){return (1+e)*e;},1), F3=rg([](D e){return (1+e)*e*(e-1);},2), aa=rg([](D e){return e;},1), a1=rg([](D e){return e*(e-1);},2), ar=rg([](D e){return e;},2); m2=max(m2,sqrt(F2*F2+6*aa*aa)); m3=max(m3,sqrt(F3*F3+12*a1*a1+24*ar*ar)); }
  GL.g2=4*k/pow(w,3)*2*(m2+sqrt(90.)/3)*(1+1e-6); GL.g3=4*k/pow(w,4)*2*(m3+sqrt(2520.)/4)*(1+1e-6); }
// ---- Section 2 of the paper: rate of the error of the reduction (hydrogen)
D Mo(int j){ D f=1; for(int i=2;i<=j+2;i++) f*=i; return f/pow(2.,j+1); } D Mr(int k){ return sqrt(Mo(2*k)); }
void smooth(const D f[4], D n[4], D m[3]) { D S=8./3, ft[4]={f[0]}; for(int k=1;k<4;k++) ft[k]=f[k]+Mr(k)*f[0]; n[0]=S*f[0]; m[0]=n[0]+sqrt(2*n[0]*ft[0]); for(int k=1;k<4;k++){ D R=ft[k]+(k==1?3*m[0]:k*(k+1)/2.*n[k-2]+k*m[k-1]); n[k]=S*R+Mr(k)*n[0]; if(k<3) m[k]=n[k]+sqrt(2*n[k]*R)+k*n[k-1]; } }
void rate(D b, D b1, D b2, D b3, D V1, D V2, D&per, D&end) { D v0=hb/(mr*a0), t0=mr*a0*a0/hb, B0=hb/(qe*a0*a0), Mt=At.M/mr, Ah=At.A/(hb*hb/(mr*a0*a0)), mu=.51, r3=sqrt(3.); b/=B0; b1*=a0/B0; b2*=a0*a0/B0; b3*=a0*a0*a0/B0; V1/=v0; V2/=v0*v0; D tot=sqrt(2.)/(2*Mt)+sqrt(2.)/6+mu;
  D NZ[4], MZ[3]; for(int k=0;k<4;k++) NZ[k]=sqrt(Mo(2*k+2)+Mo(2*k+3)+Mo(2*k+4)/4); D g[5]={3*1.,3*1.+2*(-.5),3*.25+2*(-.75)+.25,2*(-.25)+.5,.25}; for(int k=0;k<3;k++){ D s=0; for(int j=0;j<5;j++) s+=g[j]*Mo(j+2*k); MZ[k]=sqrt(s); } D z=NZ[0]/r3;
  auto W=[&](const D*n,const D*m,const D*w,bool L,bool F){ return (F?b*w[1]:0)+b*b*(n[2]/8+n[0]/4)+b1*(w[2]/2+m[2]/3+tot*n[1])+b*b1*n[3]/6+(L?b*m[1]/2:0); }; auto FG=[&](D B1,D BB,D x1,D x0,D*f){ for(int k=0;k<4;k++) f[k]=B1*(Mr(k+2)/2*x1+tot*Mr(k+1)*x0)+BB*Mr(k+3)/6*x0; };
  D QD[4],f[4],f2[4],nD[4],mD[3],wD[4],nG[4],mG[3],wG[4],dm[3],nS[4],mS[3],wS[4],n2[4],m2[3],w2[4]; for(int k=0;k<4;k++) QD[k]=Mr(k+2)/8+Mr(k)/4; for(int k=0;k<4;k++) f[k]=b*b*QD[k]; smooth(f,nD,mD); for(int k=0;k<4;k++) f[k]=(b*b*V1+2*b*b1/Mt)*QD[k]; smooth(f,wD,dm);
  FG(b1,b*b1,V1,1,f); smooth(f,nG,mG); FG(b1,b*b1,V2,V1,f); FG(b2,b1*b1+b*b2,V1,1,f2); for(int k=0;k<4;k++) f[k]+=f2[k]/Mt; smooth(f,wG,dm); D e=b*V2+b1*V1/Mt; for(int k=0;k<4;k++){ nS[k]=b*V1*NZ[k]; wS[k]=e*NZ[k]; if(k<3) mS[k]=b*V1*MZ[k]; }
  for(int k=0;k<4;k++) f[k]=b*b*V1/2*NZ[k]; smooth(f,n2,m2); for(int k=0;k<4;k++) f[k]=(b*b*V2+2*b*b1*V1/Mt)/2*NZ[k]; smooth(f,w2,dm); D dV=.52*b1/Mt, p=.765*b2+b1*V1/sqrt(2.)+1.25*b2*V1+2.13*b2/(2*Mt)+1.25*b*b1; p+=z*(b1*V2+r3*b2*V1/(2*Mt)+b*dV)+8./3*QD[0]*(2*b*b1*V1+(2*b1*b1+2*r3*b*b2)/(2*Mt));
  FG(b2,b1*b1+b*b2,V2,V1,f); FG(r3*b3,r3*(3*b1*b2+b*b3),V1,1,f2); p+=8./3*(f[0]+f2[0]/(2*Mt)+b1*Mr(2)/2*dV)+2*(mu*b+Ah)*nG[0]; p+=b*e*sqrt(60.)+W(nS,mS,wS,false,false)+W(nD,mD,wD,false,true)+W(nG,mG,wG,true,true); p+=8./3*z/2*(2*b*b1*V2+(2*r3*b*b2+2*b1*b1)*V1/(2*Mt)+b*b*dV)+W(n2,m2,w2,true,true); per=p/t0*(1+1e-9); end=(z*b*V1+nD[0]+nG[0]+n2[0])*(1+1e-9); }
// ---- cells
vector<D> Yg; D zK=.62; const D dxC=.05, dzC=.04, xB=.30; int nx, nz; vector<Cell> C; const D dzF=.02, xP=.18; int nzf; vector<array<D,6>> FN; D dmin=1e9;                    // FN: dz0, dz1, dx, s1y, b0, b1
D wire(I x, I y, I z) { auto g=[](I a, D p, D q){ return max(0.,max(p-a.h,a.l-q)); }; D s=INF, zz=pow(g(z,0,0),2); s=min(s,pow(g(x,M.a,M.a),2)+pow(g(y,0,M.Lam),2)+zz); s=min(s,pow(g(x,-M.a,M.a),2)+pow(g(y,0,0),2)+zz); s=min(s,pow(g(x,-M.a,M.a),2)+pow(g(y,M.Lam,M.Lam),2)+zz); return sqrt(s)*(1-1e-12); }
void cells() { nx=(int)lround(xB/dxC); nz=(int)lround(2*zK/dzC); nzf=(int)lround(2*zK/dzF); int ny=Yg.size()-1; C.resize((size_t)ny*nx*nz); FN.resize((size_t)ny*nzf*2); D z0=M.h-zK;
  for(int j=0;j<ny;j++){ I y(Yg[j],Yg[j+1]); for(int k=0;k<nz;k++) for(int i=0;i<nx;i++) C[((size_t)j*nz+k)*nx+i]=make(I(i*dxC,(i+1)*dxC+1e-12),y,I(z0+k*dzC,z0+(k+1)*dzC+1e-12),true);
    for(int k=0;k<nzf;k++) for(int i=0;i<2;i++){ Cell c=make(I(i*xP/2,(i+1)*xP/2+1e-12),y,I(z0+k*dzF,z0+(k+1)*dzF+1e-12),false); FN[((size_t)j*nzf+k)*2+i]={c.dz0,c.dz1,c.dx,c.s1[1],c.bad?-1:c.b0,c.b1}; } } }
struct Rng { int j0,j1,k0,k1; }; Rng range(int j, D ey, D zl, D zh, int n, D dz) { Rng r; r.j0=j; while(r.j0>0&&Yg[r.j0]>Yg[j]-ey) r.j0--; r.j1=j+1; while(r.j1<(int)Yg.size()-1&&Yg[r.j1]<Yg[j+1]+ey) r.j1++; r.k0=(int)floor((zl-(M.h-zK))/dz-1e-9); r.k1=(int)ceil((zh-(M.h-zK))/dz+1e-9); if(r.k0<0||r.k1>n||Yg[r.j0]>Yg[j]-ey||Yg[r.j1]<Yg[j+1]+ey) throw Fail{"paths leave the corridor"}; return r; }
template<class Fn> void each(const Rng&r, Fn f) { for(int j=r.j0;j<r.j1;j++) for(int k=r.k0;k<r.k1;k++) for(int i=0;i<nx;i++){ const Cell&c=C[((size_t)j*nz+k)*nx+i]; if(c.bad) throw Fail{"|B| may vanish in the region"}; D d=wire(I(i*dxC,(i+1)*dxC),I(Yg[j],Yg[j+1]),I(M.h-zK+k*dzC,M.h-zK+(k+1)*dzC)); if(d<=M.rw) throw Fail{"region touches the wires"}; dmin=min(dmin,d); f(c); } }
struct Out { D loss, D2, e1, dA, zl[2], zh[2], rho; };
Out flight(D v1, D v2, D yc, D ys, D pw, D rho, D xs, D zs, D al, D yslit) { const D mm=1e-3; D eps=hb/At.M, mS=mue+fabs(At.mn), MF=mS+2*At.d*GL.b, sv=eps/(2*pw), r=rho*1e3, f=MF*GL.g1, f2=mS*GL.g2+2*At.d*(GL.g1*GL.g1+GL.b*GL.g2), h1t=16/(3*rho), h2t=60/rho/rho; int ny=Yg.size()-1, ic=0, ie=0; for(int j=0;j<=ny;j++){ if(fabs(Yg[j]-yc)<1e-9) ic=j; if(fabs(Yg[j]-ys)<1e-9) ie=j; } if(!ic||!ie) throw Fail{"nodes"};
  auto wd=[&](D t){ return sqrt(pw*pw+sv*sv*t*t); }; D q0[3]={pow(3.,.25)*sv+al*v2, v2+2*sv, pow(3.,.25)*sv+al*v2}; auto V2of=[&](const D*q, D ex){ D s=0; for(int a=0;a<3;a++) for(int b=0;b<3;b++) s+=pow(q[a]*q[b]+ex,2); return sqrt(s); }; auto V1of=[&](const D*q){ return sqrt(q[0]*q[0]+q[1]*q[1]+q[2]*q[2]); };
  D V1n=V1of(q0), V2n=V2of(q0,0), e1=0, dA=0, p, en=0;                                                     // before the clock
  for(int j=0;j<ic;j++){ D s=wd((yc-Yg[j])*mm/v1), w=12*s*1e3, tr=al*max(fabs(Yg[j]-yslit),fabs(yc-yslit)), dt=(Yg[j+1]-Yg[j])*mm/v1, B1[3]={0,0,0}, b=0, g1=0, g2=0, g3=0; if(xs+tr+w>xB) throw Fail{"packet too wide"};
    each(range(j,j?w:0,M.h-zs-tr-w,M.h+zs+tr+w,nz,dzC),[&](const Cell&c){ for(int a=0;a<3;a++) B1[a]=max(B1[a],c.dB[a]); b=max(b,c.b1); g1=max(g1,sqrt(c.dB[0]*c.dB[0]+c.dB[1]*c.dB[1]+c.dB[2]*c.dB[2])); g2=max(g2,c.h2); g3=max(g3,c.h3); }); e1+=MF/hb*(B1[0]+B1[1]+B1[2])*1e3*s*dt;
    if(At.H){ rate(b+1e-15*GL.b,g1*1e3+1e-15*GL.g1h,g2*1e6+1e-15*GL.g2,g3*1e9+1e-15*GL.g3,V1n,V2n,p,en); dA+=p*dt; } } dA+=en;
  D k=M.k*1e-3, w2=2*M.a*mm, L=M.Lam*mm, y=-Yg[0]*mm*(1-1e-3); auto far=[&](int m, D c, D Y){ return c*k*w2/m*(pow(Y,-m)-pow(Y+L,-m)); };
  while(y<5){ D yn=y*1.03, dt=(yn-y)/v1; e1+=MF/hb*far(3,7.8,y)*wd((yn*1.01+yc*mm)/v1)*dt; if(At.H){ rate(far(2,2,y),far(3,sqrt(90.),y),far(4,sqrt(2520.),y),far(5,sqrt(113400.),y),V1n,V2n,p,en); dA+=p*dt; } y=yn; } D A6=k*w2*L; e1+=MF/hb*7.8*A6*(pw/(3*v1*y*y*y)+sv*1.01/(2*v1*v1*y*y)); if(At.H){ rate(2*A6/pow(y,3),10*A6/pow(y,4),51*A6/pow(y,5),340*A6/pow(y,6),V1n,V2n,p,en); dA+=2*p*y/v1; }
  // classical paths
  D tr=al*max(fabs(yc-yslit),fabs(yc)), X=xs+tr, VX=al*v2, Dy=0, Vy=0, zl[2], zh[2], vl[2], vh[2]; for(int i=0;i<2;i++){ zl[i]=M.h-zs-tr; zh[i]=M.h+zs+tr; vl[i]=-al*v2; vh[i]=al*v2; } struct E{D a,b,e;}; vector<E> ext;
  for(int j=ic;j<ie;j++){ D tu=(Yg[j+1]-Yg[j])*mm/v1, tl=(Yg[j+1]-Yg[j])*mm/v2, m=2e-4, a0_[2], a1_[2], ax=0, ay=0, pl[2], ph[2]; int it=0; for(;;it++){ if(it>40) throw Fail{"no enclosure of the paths"}; ax=ay=0; D am=0;
      for(int i=0;i<2;i++){ pl[i]=zl[i]+min(0.,vl[i])*tu*1e3-m; ph[i]=zh[i]+max(0.,vh[i])*tu*1e3+m; Rng q=range(j,Dy+Vy*tu*1e3+m,pl[i],ph[i],nzf,dzF); D lo=INF, hi=-INF; for(int jj=q.j0;jj<q.j1;jj++) for(int kk=q.k0;kk<q.k1;kk++) for(int x=0;x<2;x++){ auto&c=FN[((size_t)jj*nzf+kk)*2+x]; if(c[4]<0) throw Fail{"|B| may vanish on the path"}; Spin s=spin(c[4],c[5]); D e0=s.m0-2*At.d*c[5], e9=s.m1+2*At.d*c[5]; for(D e:{e0,e9}) for(D g:{c[0],c[1]}){ D v=-e*g*1e3/At.M; lo=min(lo,v); hi=max(hi,v); } ax=max(ax,e9*c[2]*1e3/At.M); ay=max(ay,e9*c[3]*1e3/At.M); }
        if(i==0){ a0_[0]=lo; a1_[0]=hi; } else { a0_[1]=-hi; a1_[1]=-lo; } am=max(am,max(fabs(lo),fabs(hi))); } D nd=max(am,max(ax,ay))*tu*tu/2*1e3*1.0001+1e-9; if(nd<=m&&X+VX*tu*1e3+m<=xP) break; m=nd*1.05; }
    for(int i=0;i<2;i++){ zl[i]+=min(vl[i]*tl,vl[i]*tu)*1e3+min(a0_[i]*tl*tl,a0_[i]*tu*tu)/2*1e3-1e-9; zh[i]+=max(vh[i]*tl,vh[i]*tu)*1e3+max(a1_[i]*tl*tl,a1_[i]*tu*tu)/2*1e3+1e-9; vl[i]+=min(a0_[i]*tl,a0_[i]*tu)-1e-9; vh[i]+=max(a1_[i]*tl,a1_[i]*tu)+1e-9; }
    X+=VX*tu*1e3+ax*tu*tu/2*1e3+1e-9; VX+=ax*tu+1e-9; Dy+=Vy*tu*1e3+ay*tu*tu/2*1e3+1e-9; Vy+=ay*tu+1e-9; if(X+r>xB) throw Fail{"balls leave the cells"}; ext.push_back({min(min(pl[0],pl[1]),min(zl[0],zl[1]))-r, max(max(ph[0],ph[1]),max(zh[0],zh[1]))+r, Dy+r}); }
  // convex set K
  auto fr=[&](D q){ return min(1.,max(0.,(q-yc)/(ys-yc))); }; D K0=.13, K1; for(size_t n=0;n<ext.size();n++){ D w=fr(Yg[ic+n]), q=max(M.h-ext[n].a,ext[n].b-M.h)+.1*r; if(w<.15) K0=max(K0,q); } K1=K0; for(size_t n=0;n<ext.size();n++){ D w=fr(Yg[ic+n]), q=max(M.h-ext[n].a,ext[n].b-M.h)+.1*r; if(w>=.15) K1=max(K1,K0+(q-K0)/w); }
  D RK=0, R2=0, eymax=0; for(auto&e:ext) eymax=max(eymax,e.e); for(int j=ic;j<ie;j++){ D zt=1.001*(K0+(K1-K0)*fr(Yg[j+1])); each(range(j,1.1*r+eymax,M.h-zt,M.h+zt,nz,dzC),[&](const Cell&c){ RK=max(RK,sqrt(c.r1[0]*c.r1[0]+c.r1[1]*c.r1[1]+c.r1[2]*c.r1[2])*1e3); D s=0; for(auto&u:c.r2) for(D v:u) s+=v*v; R2=max(R2,sqrt(s)*1e6); }); }
  D Tt=(ys-yc)*mm/v1, gam=eps*RK*RK*(v2*(1+2*al)+2*f*Tt/At.M)+eps*eps*(210*RK*RK/rho+6*RK*R2);
  // estimates along the flight
  D N=0, Y=0, bi=0, wu=0, c=0, cd=0, sm=0, t=0, G0=0, e2=0, sp0=0, spm=0, U=0, q[3];
  for(int j=ic;j<ie;j++){ Str s; memset(&s,0,sizeof s); s.b0=INF; D tu=(Yg[j+1]-Yg[j])*mm/v1; E&x_=ext[j-ic]; each(range(j,x_.e,x_.a,x_.b,nz,dzC),[&](const Cell&cc){ structure(cc,s); }); t+=tu; D V[3], VV[3][3], om[3][3]; for(int a=0;a<3;a++){ q[a]=q0[a]+f*t/At.M; V[a]=q[a]+eps*s.G1[a]; }
    for(int a=0;a<3;a++) for(int b=0;b<3;b++){ VV[a][b]=q[a]*q[b]+hb*f2*t/At.M/At.M+eps*(s.G1[a]*q[b]+s.G1[b]*q[a])+eps*eps*(s.G2[b][a]+3*s.G1[a]*s.G1[b]); om[a][b]=s.r1[a]*s.r1[b]; } auto om3=[&](int a,int b,int e){ return s.r2[a][e]*s.r1[b]+s.r1[a]*s.r2[b][e]; };
    D g2=0,tr2=0,x=0,y1=0,s1=0,S=0,Sh=0,tE=0,th=0; for(int a=0;a<3;a++){ g2+=s.G1[a]*s.G1[a]; tr2+=s.G2[a][a]; S+=s.G1[a]; Sh+=s.h1[a]; tE+=s.E[a]; th+=s.h2[a][a]; s1+=hb*s.h1[a]*V[a]; } x=eps/2*(2*g2+tr2);
    for(int a=0;a<3;a++){ x+=eps*s.h1[a]*MF*s.s1[a]; D W=0, Cc=0, in=0; for(int b=0;b<3;b++){ x+=hb*s.h2[a][b]*VV[a][b]+(a!=b?eps*hb*s.h1[a]*om[b][a]*V[b]:0)+eps/2*hb*s.h3[a][b][b]*V[a]+eps*eps/2*hb*(2*s.h2[a][b]*om[a][b]+s.h1[a]*om3(b,a,b)); W+=2*s.G1[b]*s.G2[b][a]; Cc+=s.G3[b][b][a]; in+=s.G1[b]*VV[a][b]+eps*s.G2[b][a]*V[b];
          y1+=eps/2*hb*s.h3[a][a][b]*(V[b]+eps*h1t)+eps*hb/2*(h1t*s.h2[a][b]*(V[a]+V[b])+(a==b?3:2)*h2t*s.h1[a]*V[b])+eps*eps*hb/2*(h2t/2*s.h2[a][b]+h1t*s.h1[a]*om[a][b]); }
      y1+=hb*s.h1[a]*(eps/2*g2*V[a]+eps*eps/2*W+in+eps/2*((tr2+g2)*V[a]+eps*(Cc+W))); } y1+=eps/2*tE+eps*h1t*S; N+=x*tu; Y+=y1*tu; sm=max(sm,s1); D sp=eps/2*hb*(h1t*Sh+th); if(j==ic){ sp0=sp; G0=sqrt(g2); e2=S*pw; } spm=max(spm,sp);
    D k2=s.hess/At.M, den=1-k2*tu*tu/2; if(den<=.5) throw Fail{"time step"}; U=(sqrt(3.)*wd(t)+t*eps*G0+c+cd*tu+gam*tu*tu/2)/den; D dd=(k2*U+gam)*tu; c+=cd*tu+dd*tu/2; cd+=dd; D w=sqrt(3.)*sv+eps*G0+cd; if(!(w<f*Tt/At.M)) throw Fail{"curvature force not covered"}; bi+=4/(3*rho)*w*tu; wu+=w*U*tu; if(At.H){ rate(GL.b,GL.g1h,GL.g2,GL.g3,V1of(q),V2of(q,hb*f2*t/At.M/At.M),p,en); dA+=p*tu; } }
  if(At.H) dA+=2*en; D b=bi+8*eps*t/rho/rho, NN=N+2*sm, A=Y+sp0+spm+8*pw*pw/rho/rho+16./3*wu/rho/rho+b*sm+4./3*U/rho*NN, B=b+NN, d=(sqrt(2.)*B+sqrt(2*B*B+4*A))/2; Out o; o.D2=2*d*d; D dl=sqrt(o.D2)+e1+e2+dA; o.loss=dl*dl*(1+1e-6); o.e1=e1; o.dA=dA; for(int i=0;i<2;i++){ o.zl[i]=zl[i]-M.h; o.zh[i]=zh[i]-M.h; } if(!(o.loss<1)) throw Fail{"bound above 1"}; return o; }
D U4(D x, D p=1e4) { return ceil(x*p+1e-6)/p; } D L4(D x, D p=1e4) { return floor(x*p-1e-6)/p; }      // printed numbers are rounded outward
D flux(D v, D Te) { D x=At.M*v*v/(2*kB*Te); return 1-(1+x)*exp(-x); }
int main(int ac, char**av) { tables(); string s=ac>1?av[1]:"107Ag"; D kk=1.406*pow(M.a*M.a+M.h*M.h,2)/(8*M.a*M.h); char bf[32]; snprintf(bf,32,"%.6g",kk); M.k=atof(bf);
  if(s=="field"||s=="fieldold"){ OLD=s=="fieldold"; D v[6]; while(scanf("%lf %lf %lf %lf %lf %lf",v,v+1,v+2,v+3,v+4,v+5)==6){ I X(v[0],v[1]),Y(v[2],v[3]),Z(v[4],v[5]); T B[3]; fieldmv(X,Y,Z,B); Cell q=make(X,Y,Z,true); for(int i=0;i<3;i++) for(int g=0;g<20;g++) printf("%.17g %.17g ",B[i].c[g].l,B[i].c[g].h);   // for field_check.py: enclosures on cells
      printf("%d %.17g %.17g ",(int)q.bad,q.b0,q.b1); for(int a=0;a<3;a++) printf("%.17g ",q.r1[a]); for(auto&u:q.r2) for(D w:u) printf("%.17g ",w); for(auto&t:q.r3) for(auto&u:t) for(D w:u) printf("%.17g ",w); for(int a=0;a<3;a++) printf("%.17g ",q.s1[a]); for(auto&u:q.s2) for(D w:u) printf("%.17g ",w); for(auto&t:q.s3) for(auto&u:t) for(D w:u) printf("%.17g ",w); printf("\n"); } return 0; }
  D la[3]; getloadavg(la,1); const char*sf=getenv("STOPFILE"); if(la[0]>=max(48L,sysconf(_SC_NPROCESSORS_ONLN))||(sf&&access(sf,F_OK)==0)){ printf("REFUSED: load or stop file\n"); return 75; }
#ifdef __APPLE__
  { FILE*pf=popen("/usr/bin/memory_pressure | tail -1 | grep -o '[0-9]*' | tail -1","r"); int fm=0; if(fscanf(pf,"%d",&fm)!=1) fm=0; pclose(pf); if(fm<40){ printf("REFUSED: memory\n"); return 75; } }
#endif
  bool uni=s=="Huniform"; At=pick(uni?"H":s); if(s=="zero") M.extra=-4*M.k*M.a/(M.a*M.a+M.h*M.h); vector<D> nd={-75,-55,-37,-30,0,30,35,36}; Yg={-90}; while(Yg.back()<36-1e-9){ D c=Yg.back(), st=c<0?min(.3,max(.05,.007*fabs(c))):c<6?.05:.15, n=36; for(D q:nd) if(q>c+1e-9){ n=q; break; } Yg.push_back(n-c<1.5*st?n:c+st); }
  whole(); printf("PROGRAM 2, %s: k %.6g, whole space |B| <= %.2f T, |d_aB| <= %.0f T/m, HS %.3g %.3g; %zu y cells\n",s.c_str(),M.k,GL.b,GL.g1,GL.g2,GL.g3,Yg.size()-1); fflush(stdout); cells();
  D Te=At.H?663:1323, vmin=At.H?3000:350, vmax=At.H?8000:1100, ys=At.H?30:35, good=0, tot=0; int n=(int)ceil(log(vmax/vmin)/log(1.04)); for(int i=0;i<n;i++){ D v1=vmin*pow(vmax/vmin,(D)i/n), v2=vmin*pow(vmax/vmin,(D)(i+1)/n), v=sqrt(v1*v2), w=flux(v2,Te)-flux(v1,Te)-1e-12; tot+=w; Out bo; bo.loss=2; string msg; vector<array<D,3>> tr;
    if(At.H){ vector<array<D,2>> a; if(uni) a={{-30,.6e-6}}; else if(v<5000) a={{-30,.6e-6},{-37,.65e-6}}; else a={{-30,.5e-6}}; for(auto&q:a){ if(v<4900) tr.push_back({q[0],q[1],75e-6}); else if(v<6500) for(D g:{55e-6,45e-6}) tr.push_back({q[0],q[1],g}); else for(D g:{35e-6,27e-6,20e-6}) tr.push_back({q[0],q[1],g}); } } else { vector<D> yy; if(v<390) yy={-55,-37}; else yy={-75}; for(D q:yy){ if(v<555) tr.push_back({q,.18e-6,70e-6}); else if(v<720) for(D g:{55e-6,40e-6}) tr.push_back({q,.18e-6,g}); else if(v<790) for(D g:{30e-6,25e-6}) tr.push_back({q,.18e-6,g}); else for(D g:{20e-6,15e-6,12e-6,9e-6}) tr.push_back({q,.18e-6,g}); } }
    for(auto&q:tr) try { Out o=flight(v1,v2,q[0],ys,q[1],q[2],.1,.0075,1e-4,-20); if(o.zl[0]-q[2]*1e3<.015||o.zh[1]+q[2]*1e3>-.015){ msg="dark strip reached"; continue; } o.rho=q[2]; if(o.loss<bo.loss) bo=o; } catch(Fail&e){ msg=e.s; }
    if(bo.loss>1){ printf("%8.2f..%-8.2f share %.4f not certified: %s\n",v1,v2,w,msg.c_str()); continue; } good+=w*(1-bo.loss); printf("%8.2f..%-8.2f share %.4f loss <= %.4f (2D %.4f eps1 %.4f atom %.4f) ball %2.0f um, up %+.3f..%+.3f down %+.3f..%+.3f\n",v1,v2,w,U4(bo.loss),U4(bo.D2),U4(bo.e1),U4(bo.dA),bo.rho*1e6,L4(bo.zl[0],1e3),U4(bo.zh[0],1e3),L4(bo.zl[1],1e3),U4(bo.zh[1],1e3)); }
  struct rusage ru; getrusage(RUSAGE_SELF,&ru); printf("RESULT program 2 %s: share certified %.4f; in the two spots, all speeds >= %.4f; of the certified speeds >= %.4f; dmin %.3f; RSS MB %.0f\n",s.c_str(),tot,L4(good*(1-1e-6)),tot>0?L4(good/tot*(1-1e-6)):0,dmin,ru.ru_maxrss/1e6); return 0; }
