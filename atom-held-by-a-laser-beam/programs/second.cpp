// Program 2, written from the text of the paper and not from bound.py: long double, sums of positive terms.  It shares the physical input constants with program 1.
// alpha: tridiagonal system in a Laguerre basis; beam moments: Gauss-Legendre quadrature; field outside Omega: corner bounds on another grid.
#include <cstdio>
#include <cmath>
#include <vector>
#include <array>
#include <algorithm>
using namespace std; typedef long double D;
const D PI = acosl(-1.0L), Ee = expl(1.0L), C = 137.035999L, RAT = 1836.152673426L, ke = 1/(RAT+1), kp = 1-ke, M = 1/(kp*ke), s0 = 0.7087L;
D om, k, F, G, alpha; int N, N1; vector<D> b;
const int S = 12;                                   // frequency index m + S
struct Sym { D x[2][2*S+1]; D g[2][2*S+1]; Sym(){ for (auto&r : x) for (D&v : r) v = 0; for (auto&r : g) for (D&v : r) v = 0; } D sum(int a) const { D s = 0; for (D v : x[a]) s += v; return s; } D sumg(int a) const { D s = 0; for (D v : g[a]) s += v; return s; } };
D at(const D*r, int m){ return m < -S || m > S ? 0 : r[m+S]; }
D cinv(int m, D B){ D z = (1+B)/((1+B/2)*(1+B/2)); return 0.375L*z*z*z-B*B/2-m*om; }
D pw(D x, D e){ return powl(x, e); }
struct Out { D R[3], c[3], d, w, V[12]; };
Out bounds(){
  vector<Sym> T(N+1), X(N1+1); vector<D> V(N+1, 0), tau(N+1, 0), v0(N1+1, 0), v1(N1+1, 0);
  for (int n = 1; n <= N; n++) for (int l = 0; l <= (n <= N1 ? 1 : 0); l++) {
    D B = b[n]; auto &Z = l ? X : T; int na = l ? 2 : 1;
    // y = weighted norm of Y, o = overlap with u
    vector<array<D,2>> y(2*S+1, {0,0}), o(2*S+1, {0,0});
    for (int a = 0; a < na; a++) for (int m = -n; m <= n; m++) for (int sg = -1; sg <= 1; sg += 2) {
      int p = m+sg;
      if (n-1 >= 1) { D v = at(Z[n-1].x[a], p); y[m+S][a] += F/2/(Ee*(b[n-1]-B))*v; o[m+S][a] += F/2*pw(1+b[n-1], -2.5L)*v; }
      if (n-2 >= 1) { D v = at(Z[n-2].x[a], p), gg = at(Z[n-2].g[a], p); y[m+S][a] += G/2*(gg/(Ee*(b[n-2]-B))+s0*v); o[m+S][a] += G/2*(sqrtl(0.2L)*pw(1+b[n-2], -2.5L)+s0*pw(1+b[n-2], -1.5L))*v; }
      if (n-4 >= 1) { D v = at(Z[n-4].x[a], m+2*sg)+at(Z[n-4].x[a], m), q = 2/(Ee*(b[n-4]-B)); y[m+S][a] += G*G/8*q*q*v; o[m+S][a] += G*G/8*sqrtl(22.5L)*pw(1+b[n-4], -3.5L)*v; }
    }
    if (l == 0) {
      for (int sg = -1; sg <= 1; sg += 2) {
        if (n == 1) y[sg+S][0] += F/2*pw(1-B, -2.5L);
        if (n == 2) { y[sg+S][0] += G/2*(sqrtl(0.2L)*pw(1-B, -2.5L)+s0*pw(1-B, -1.5L)); o[sg+S][0] += G/2*s0; }
        if (n == 4) { y[2*sg+S][0] += G*G/8*sqrtl(22.5L)*pw(1-B, -3.5L); o[2*sg+S][0] += 3*G*G/8; }
      }
      if (n == 4) { y[S][0] += G*G/4*sqrtl(22.5L)*pw(1-B, -3.5L); o[S][0] += 3*G*G/4; }
      for (int j = 2; j < n; j++) for (int m = -n; m <= n; m++) { D v = at(T[n-j].x[0], m)*V[j]; y[m+S][0] += v; o[m+S][0] += (m == 0 ? tau[n-j]*V[j] : v); }
      V[n] = n == 2 ? alpha*F*F/4 : n == 3 ? 2*(F/2)*(G/2)*k/cinv(1, 0)*(sqrtl(22.5L)+2*sqrtl(3.0L)*s0) : n == 1 ? 0 : o[S][0];
      D s = 0; for (int j = 1; j < n; j++) for (int m = -S; m <= S; m++) s += T[j].x[0][m+S]*T[n-j].x[0][m+S]; tau[n] = s/2;
    } else {
      for (int m = -n; m <= n; m++) {
        if (n >= 3) { D h = G/2*sqrtl(2.0L)/(Ee*(b[n-2]-B))*(at(T[n-2].x[0], m-1)+at(T[n-2].x[0], m+1)); y[m+S][1] += h; o[m+S][1] += h; h *= (n-1.5L)*k/M; y[m+S][0] += h; o[m+S][0] += h; }
        if (n == 2 && abs(m) == 1) { D h = G/2*sqrtl(3.0L)*pw(1-B, -2.5L); y[m+S][1] += h; y[m+S][0] += h*k/(2*M); o[m+S][1] += G/2*k/2; }
        D t = T[n].x[0][m+S], tu = m ? t : tau[n]; y[m+S][1] += n*k*t; y[m+S][0] += n*n*k*k/(2*M)*t; o[m+S][1] += n*k*tu; o[m+S][0] += n*n*k*k/(2*M)*tu;
        for (int i = 1; i <= n-2; i++) { int j = n-i; D a0 = (at(X[i].x[0], m)+at(X[i].x[1], m)*j*k/M)*V[j]+at(T[i].x[0], m)*v0[j], a1 = at(X[i].x[1], m)*V[j]+at(T[i].x[0], m)*v1[j]; y[m+S][0] += a0; o[m+S][0] += a0; y[m+S][1] += a1; o[m+S][1] += a1; }
      }
      v0[n] = o[S][0]; v1[n] = o[S][1]; D z0 = 0, z1 = 0;
      for (int j = 1; j < n; j++) for (int m = -S; m <= S; m++) { D a = T[j].x[0][m+S], c0 = X[n-j].x[0][m+S], c1 = X[n-j].x[1][m+S]; z0 += a*c0+a*(c0+n*k/M*c1); z1 += 2*a*c1; }
      o[S] = {z0/2, z1/2};
    }
    for (int m = -n; m <= n; m++) for (int a = 0; a < na; a++) {
      D den = cinv(m, B); if (den <= 0) { printf("denominator\n"); exit(1); }
      D f = y[m+S][a]*(n == 1 && l == 0 ? 1 : pw(1-B*B, -1.5L)), g = f/den, t = l == 0 && m == 0 ? tau[n] : m == 0 ? o[S][a] : (n == 1 && l == 0 ? 0 : o[m+S][a]/(abs(m)*om));
      if (l == 0 && n == 1 && m == 0) t = 0;
      Z[n].x[a][m+S] = g+t*pw(1-B, -1.5L); Z[n].g[a][m+S] = 2*sqrtl(g*f+(0.5L+B*B/2+m*om)*g*g)+B*g+t*pw(1-B, -1.5L);
    }
  }
  Out r{}; for (int n = 0; n <= N; n++) r.V[n] = V[n];
  auto rr = [&](int n, int j){ return n == 0 ? sqrtl(3.0L) : pw(j/(Ee*b[n]), j); };
  // residual: all pairs, order tested
  for (int n = 1; n <= N; n++) {
    D t = T[n].sum(0), g = T[n].sumg(0);
    if (n+1 > N) r.R[0] += F*rr(n, 1)*t; if (n+2 > N) r.R[0] += G*(rr(n, 1)*g+s0*t); if (n+4 > N) r.R[0] += G*G/2*rr(n, 2)*t;
    for (int j = 2; j <= N; j++) if (n+j > N) r.R[0] += t*V[j];
    if (n+2 > N1) { D h = G*sqrtl(2.0L)*rr(n, 1)*t; r.R[1] += h; r.R[0] += h*(n+0.5L)*k/M; }
    if (n > N1) { r.R[1] += n*k*t; r.R[0] += n*n*k*k/(2*M)*t; }
    for (int j = 2; j <= N1; j++) if (n+j > N1) { r.R[0] += t*v0[j]; r.R[1] += t*v1[j]; }
    r.c[0] += n == 1 ? F/2*(1/cinv(1, 0)+1/cinv(-1, 0)) : t; r.d += n > 2 ? V[n] : 0;
  }
  if (N < 4) r.R[0] += G*G/2*sqrtl(22.5L);          // w_4 T_0
  if (2 > N1) { D h = G*sqrtl(3.0L); r.R[1] += h; r.R[0] += h*k/(2*M); }
  for (int n = 1; n <= N1; n++) {
    D x[2] = {X[n].sum(0), X[n].sum(1)}, g[2] = {X[n].sumg(0), X[n].sumg(1)};
    for (int a = 0; a < 2; a++) { if (n+1 > N1) r.R[a] += F*rr(n, 1)*x[a]; if (n+2 > N1) r.R[a] += G*(rr(n, 1)*g[a]+s0*x[a]); if (n+4 > N1) r.R[a] += G*G/2*rr(n, 2)*x[a]; }
    for (int j = 2; j <= N; j++) if (n+j > N1) { r.R[0] += (x[0]+x[1]*j*k/M)*V[j]; r.R[1] += x[1]*V[j]; }
    for (int j = 2; j <= N1; j++) { r.R[0] += (x[0]+x[1]*j*k/M)*v0[j]; r.R[1] += x[1]*v0[j]+(x[0]+x[1]*j*k/M)*v1[j]; r.R[2] += x[1]*v1[j]; }
    D q = n*k, e2 = q*q/(2*M), h = G*sqrtl(2.0L)*rr(n, 1), q2 = (n+0.5L)*k/M;
    r.R[0] += e2*x[0]+h*q2*x[0]; r.R[1] += q*x[0]+e2*x[1]+h*(x[0]+q2*x[1]); r.R[2] += q*x[1]+h*x[1];
    r.c[1] += x[0]; r.c[2] += x[1]; r.d += v0[n]; r.w += v1[n];
  }
  return r;
}
D alphaf(){   // (h_c -+ om) g = z u; radial basis r e^{-r} L_n^3(2r): <n|1/r-weight|n> = (n+1)(n+2)(n+3)/16, overlap with r^2 tridiagonal
  D s = 0; const int K = 60;
  for (int sg = -1; sg <= 1; sg += 2) { vector<D> a(K), c(K), f(K, 0);      // t = 2r: int t^3 e^{-t} L_n L_m = h_n; int t^4 e^{-t}L_nL_m: diag (2n+4)h_n, off -(n+1)h_{n+1}... = -(n+4)h_n
    for (int n = 0; n < K; n++) { D h = (n+1.L)*(n+2)*(n+3); a[n] = (n+1)*h/16-sg*om*(2*n+4)*h/32; c[n] = sg*om*(n+4)*h/32; }
    // right side: radial part of z u is 2 r e^{-r}/sqrt3; <n| r e^{-r}> = int t^4 e^{-t} L_n^3 /32 = (24, -24, 0..)/32
    D nf = 2/sqrtl(3.0L)/32; f[0] = 24*nf; f[1] = -24*nf; vector<D> f0 = f;
    for (int n = 1; n < K; n++) { D q = c[n-1]/a[n-1]; a[n] -= q*c[n-1]; f[n] -= q*f[n-1]; }
    vector<D> g(K); for (int n = K-1; n >= 0; n--) g[n] = (f[n]-(n+1 < K ? c[n]*g[n+1] : 0))/a[n];
    s += g[0]*f0[0]+g[1]*f0[1]; }
  return s;
}
int main(){
  const D mr = RAT/(RAT+1), lam = 1064e-9L, a0 = 5.29177210544e-11L/mr, EK = 315775.02480L*mr*1e6L, tau = 2.4188843265864e-17L/mr, EF = 5.14220674763e11L*mr*mr, Z0 = 376.730313412L;
  om = 45.5633525291L/1064/mr; alpha = alphaf(); D kS = 2*PI/lam, w = 1e-6L, s = kS*kS*w*w/2, bb = s/kS;
  // quadrature: 40 panels x 5 Gauss points in C
  D X5[5] = {0, .5384693101056830910363L, -.5384693101056830910363L, .9061798459386639927976L, -.9061798459386639927976L}, W5[5] = {.5688888888888888888889L, .4786286704993664680413L, .4786286704993664680413L, .2369268850561890875143L, .2369268850561890875143L};
  auto I = [&](auto f){ D r = 0; int P = 4000; for (int i = 0; i < P; i++) for (int j = 0; j < 5; j++) { D c = -1+(2.0L*i+1+X5[j])/P; r += W5[j]/P*f(c); } return r; };
  auto E = [&](D c){ return expl(s*(c-1)); };
  D Nn = sqrtl(2*Z0*1.0L*kS*kS/(4*PI*PI)/(2*PI*I([&](D c){ return (1+c)*(1+c)*E(c)*E(c); }))), q = 2*PI*Nn/EF;
  D E0 = q/2*I([&](D c){ return (1+c)*(1+c)*E(c); }); F = q*I([&](D c){ return (1+c)*E(c); });
  D F1 = q*I([&](D c){ return c*(1+c)*E(c); }), F2 = q*I([&](D c){ return c*c*(1+c)*E(c); }), F3 = q*I([&](D c){ return c*c*c*(1+c)*E(c); }), Fs = F-F2, Fm = q*1.5L*expl(-s/2)/s;
  k = om/C; G = F/C; D ks = kS*a0; printf("alpha %.8Lf  F %.7Le  k: omega/c %.7Le, 2 pi/lambda %.7Le\n", alpha, F, k, ks);
  D U = alpha/4*powl(E0+2*Fm, 2), U0 = alpha/4*E0*E0, Kx = alpha/8*ks*ks*F*Fs, Kz = alpha/4*ks*ks*(F*F2-F1*F1), Ox = sqrtl(2*Kx/M), Oz = sqrtl(2*Kz/M), e0 = Ox+Oz/2, Dd = alpha/2*ks*ks*(F*F-F1*F1);
  D Sx = 1/(2*M*Ox), Sz = 1/(2*M*Oz), J4 = 4*(F*F-2*F1*F1+F2*F2+Fs*Fs/2), Jz = 4*(F*F2-F1*F1)-4*(F3*F1-F2*F2);
  D dl = alpha/4*ks*ks*(2*(F*F-F1*F1)-2*(E0*E0-Fs*Fs/4-powl(F1+F2, 2)/4)+ks*ks/2*(Sx*J4+Sz*Jz)), y0 = sqrtl(powl(e0+U-U0, 2)+dl/(2*M));
  D g = 0;       // sup outside Omega (lengths in b): corner bounds, other grid than program 1
  auto cb = [&](D s1, D s2, D e1, D e2){ D ch = coshl(s*e2), z = s*sqrtl(s1*s1+e1*e1), r2 = (s2*s2+1)*(1-e1*e1), Z = sqrtl(1+s2*s2*e2*e2), i = z > 0 ? 1/z : 1e9L; D j0 = min<D>(1, i), j1 = min<D>(1/3.0L, i*i*(1+i)), j2 = min<D>(1/15.0L, i*i*i*(1+3*i+3*i*i));
    D x = j0+j1+s*s*r2*j2+s*Z*j1, yy = s*s*r2*j2/2, zz = sqrtl(r2)*(s*s*Z*j2+s*j1); return ch*sqrtl(x*x+yy*yy+zz*zz); };
  for (int i = 0; i < 12000; i++) for (int j = 0; j < 300; j++) g = max(g, cb(i*.005L, (i+1)*.005L, .9L*j/300, .9L*(j+1)/300));
  for (int i = 800; i < 12000; i++) for (int j = 0; j < 100; j++) g = max(g, cb(i*.005L, (i+1)*.005L, .9L+.001L*j, .9L+.001L*(j+1)));
  g *= 4*PI*Nn/EF*expl(-s)/E0; D U1 = U0*g*g;
  N = 8; N1 = 5; b = {0, .2454L, .2071L, .1598L, .113L, .0775L, .0616L, .0518L, .0443L}; Out r = bounds();
  D y = y0; for (int i = 0; i < 100; i++) y = y0+2*(r.d+r.w*sqrtl(2*y/M));
  D v1 = sqrtl(2*y/M), v2 = 2*sqrtl(y*y+Dd/(2*M))/M, c0 = r.c[0]+r.c[1]+r.c[2]*v1, rate = (r.R[0]+r.R[1]*v1+r.R[2]*v2)/tau, p = sqrtl(y*y+Dd/(2*M))/(U-U1), De = 2*c0+rate;
  printf("depth %.5Lf uK, periods %.5Lf %.5Lf us, e0 %.5Lf, y0 %.5Lf, y_t %.5Lf uK, sqrt(D/2M) %.4Lf uK\n", U0*EK, 2*PI/Ox*tau*1e6L, 2*PI/Oz*tau*1e6L, e0*EK, y0*EK, y*EK, sqrtl(Dd/(2*M))*EK);
  printf("V bounds:"); for (int n = 2; n <= N; n++) printf(" %.4Le", r.V[n]); printf("\n");
  printf("c0 %.8Le  rate per s %.8Le  d/depth %.6Le  w %.6Le  sup outside %.5Lf  Delta(1 s) %.8Le  P(outside) %.8Lf\n", c0, rate, r.d/U0, r.w, g, De, (p+De)*(p+De));
  printf("photon scattering estimate per s: %.5Lf\nRESULT second done\n", 8*PI/3*alpha*alpha*powl(k, 4)*C*E0*E0/(8*PI)/om/tau);
}
