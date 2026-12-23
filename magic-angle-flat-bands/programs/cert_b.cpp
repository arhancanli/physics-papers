// Program B: bands of the Bistritzer-MacDonald model near the magic angle. No code shared with program A.
// Windows: interval arithmetic, inertia by block LDL^T. K point, Euler number, count of Dirac points: double precision with bounds of all residuals.
//   cert_b row NAME | range NAME I N | gamma | controls            (meaning as in program A)
// c++ -std=c++17 -O3 -ffp-contract=off cert_b.cpp -framework Accelerate -o cert_b      (Linux: -llapack -lblas instead of -framework Accelerate)
#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <functional>
#include <map>
#include <string>
#include <vector>
using namespace std; typedef double D;
extern "C" void dsyevd_(const char*, const char*, int*, D*, int*, D*, D*, int*, int*, int*, int*);
struct Row { const char* name; D w, ratio, hv, theta, A, B, rho0; bool count; };          // meV, -, meV Angstrom, degrees, meV, meV
static const Row ROWS[] = {{"105-70", 110, .7, 5944, 1.05, 4.6, 36.0, .0012, true}, {"105-80", 110, .8, 5944, 1.05, 5.2, 22.2, .0010, true}, {"108-70", 110, .7, 5944, 1.08, 2.6, 40.2, .0010, true},
  {"108-80", 110, .8, 5944, 1.08, 2.9, 26.3, .0010, false}, {"110-70", 110, .7, 5944, 1.10, 4.4, 42.8, .0020, true}, {"110-80", 110, .8, 5944, 1.10, 3.9, 28.9, .0020, true}, {"105-82", 97.5, 79.7 / 97.5, 5253, 1.05, 5.1, 17.1, .0010, true}};
struct Range { const char* name; D a0, a1, k0, k1, p0, p1, c; int na, nk; };
static const Range RANGES[] = {{"E1", .55, .61, .6, .82, 0, .011, .068, 6, 11}, {"E2", .55, .61, 0, .6, 0, .011, .12, 3, 10}, {"E3", .50, .55, 0, .82, 0, .011, .136, 3, 12}};
static const D KD = 1.703, EPS = 1.0 / (1LL << 52), TINY = 1e-300, UN = 1.0 / (1 << 20), R3 = sqrt(3.);
// ------------------------------------------------------------------ intervals
struct I { D l, u; I() {} I(D a) : l(a), u(a) {} I(D a, D b) : l(a), u(b) {} };
static inline D dn(D x) { return x - fabs(x) * EPS - TINY; }
static inline D up(D x) { return x + fabs(x) * EPS + TINY; }
static inline I operator+(I a, I b) { return I(dn(a.l + b.l), up(a.u + b.u)); }
static inline I operator-(I a, I b) { return I(dn(a.l - b.u), up(a.u - b.l)); }
static inline I operator*(I a, I b) { D p = a.l * b.l, q = a.l * b.u, r = a.u * b.l, s = a.u * b.u; return I(dn(min(min(p, q), min(r, s))), up(max(max(p, q), max(r, s)))); }
static bool DIV0; static inline I inv(I a) { if (a.l <= 0 && a.u >= 0) { DIV0 = true; return I(-1, 1); } return I(dn(1 / a.u), up(1 / a.l)); }
static I wide(D x) { return I(x - fabs(x) * 1e-14, x + fabs(x) * 1e-14); }                 // encloses a value computed with less than 40 rounding errors
static const I H3(dn(R3 / 2), up(R3 / 2));
struct Par { I al, kc, ks, ka; };                                                          // alpha, alpha kappa cos(phi), alpha kappa sin(phi), kappa
static Par par(I al, I ka, D phi) { D c = cos(phi), s = sin(phi); return {al, al * ka * I(c - 1e-14, c + 1e-14), al * ka * I(s - 1e-14, s + 1e-14), ka}; }
static Par physical(D w, D ratio, D hv, D theta, D& unit) { D half = theta * M_PI / 360; unit = hv * KD * 2 * sin(half); return par(wide(w / unit), wide(ratio), half); }
// ------------------------------------------------------------------ finite matrices; site Q = (sqrt3/2 u, w/2); layer 0: 3|w, w/3+u even; layer 1: the same shifted by (0,-1)
struct Site { int u, w, l; D d2; };
struct Mat { int n; vector<Site> s; vector<I> a; vector<int> deg; };
static int ORDER = 0;                                                                       // order of elimination of the last eight sites, free
static void build(Mat& M, D kx, D ky, const Par& p, D R, D Emax, int sign) {                // P H P + sign W, W = 9 alpha^2/(R-3 alpha-Emax) on sites with a missing neighbour
  M.s.clear(); int N = 3 * (int(R / 1.5) + 4), cu = lrint(kx * 2 / R3), cw = lrint(ky * 2);
  for (int l = 0; l < 2; l++) for (int u = cu - N; u <= cu + N; u++) for (int w = cw - N; w <= cw + N; w++) {
    int W = w + 2 * l; if (W % 3 || (W / 3 + u) % 2) continue; D x = kx - R3 / 2 * u, y = ky - .5 * w, d = x * x + y * y; if (d <= R * R) M.s.push_back({u, w, l, d}); }
  sort(M.s.begin(), M.s.end(), [](const Site& a, const Site& b) { return a.d2 != b.d2 ? a.d2 > b.d2 : (a.u != b.u ? a.u < b.u : a.w < b.w); });
  if (ORDER) rotate(M.s.end() - 8, M.s.end() - 8 + (3 * ORDER) % 8, M.s.end());
  int n = M.n = M.s.size(), m = 2 * n; M.a.assign(m * m, I(0, 0)); M.deg.assign(n, 0);
  static const int du[3] = {0, 1, -1}, dw[3] = {-2, 1, 1}; I hm = p.al * I(-.5), hs = p.al * H3, C[3] = {p.al, hm, hm}, S[3] = {I(0, 0), hs, I(0, 0) - hs};
  for (int i = 0; i < n; i++) {
    I x = I(kx) - H3 * I(M.s[i].u), y = I(ky) - I(.5 * M.s[i].w); M.a[2 * i * m + 2 * i] = x; M.a[(2 * i + 1) * m + 2 * i + 1] = I(0, 0) - x; M.a[2 * i * m + 2 * i + 1] = M.a[(2 * i + 1) * m + 2 * i] = y;
    if (!M.s[i].l) for (int j = 0; j < n; j++) if (M.s[j].l) for (int q = 0; q < 3; q++) if (M.s[j].u == M.s[i].u + du[q] && M.s[j].w == M.s[i].w + dw[q]) {
      M.deg[i]++; M.deg[j]++; I b[4] = {p.kc + C[q], S[q] - p.ks, S[q] + p.ks, p.kc - C[q]};
      for (int r = 0; r < 2; r++) for (int c = 0; c < 2; c++) M.a[(2 * i + r) * m + 2 * j + c] = M.a[(2 * j + c) * m + 2 * i + r] = b[2 * r + c]; } }
  if (!sign) return;
  D de = R * (1 - 1e-12) - 3 * p.al.u * (1 + 1e-12) - Emax; if (de < .3) { puts("cut-off too small"); exit(1); } D W = 9 * p.al.u * p.al.u / de * (1 + 1e-12);
  for (int i = 0; i < n; i++) if (M.deg[i] < 3) for (int r = 0; r < 2; r++) { I& x = M.a[(2 * i + r) * m + 2 * i + r]; x = x + I(sign * W); }
}
static vector<I> WK;
static int below(const Mat& M, D s) {                                                       // number of eigenvalues below s, or -1 (undecided)
  int n = M.n, m = 2 * n, neg = 0; WK = M.a; I* a = WK.data(); DIV0 = false; vector<int> nz; vector<I> L(2 * m); for (int i = 0; i < m; i++) a[i * m + i] = a[i * m + i] - I(s);
  for (int p = 0; p < n; p++) {
    I A = a[2 * p * m + 2 * p], B = a[2 * p * m + 2 * p + 1], C = a[(2 * p + 1) * m + 2 * p + 1], d = A * C - B * B;
    if (d.u < 0) neg++; else if (d.l > 0) { if (A.u < 0) neg += 2; else if (!(A.l > 0)) return -1; } else return -1;
    I e = inv(d), a1 = C * e, a2 = (I(0, 0) - B) * e, a3 = A * e; nz.clear();
    for (int j = 2 * p + 2; j < m; j++) { I x = a[2 * p * m + j], y = a[(2 * p + 1) * m + j]; if (x.l != 0 || x.u != 0 || y.l != 0 || y.u != 0) { nz.push_back(j); L[2 * j] = x * a1 + y * a2; L[2 * j + 1] = x * a2 + y * a3; } }
    for (int i : nz) for (int j : nz) if (j >= i) { I& t = a[i * m + j]; t = t - (L[2 * i] * a[2 * p * m + j] + L[2 * i + 1] * a[(2 * p + 1) * m + j]); }
    if (DIV0) return -1; }
  return neg; }
// The counting function N(E) = (negative eigenvalues of the Schur complement at E) - (number of sites) does not depend on the cut-off (Lemma 3.3); it rises at every energy by its multiplicity.
// atmost: N(E)<=c is certified, atleast: N(E)>=c is certified. A repetition (other cut-off, order, E moved by e in the safe direction) is needed only when a pivot is undecided.
static long NEV = 0;
static bool certify(D kx, D ky, const Par& p, D E, int c, bool most, D Emax, D R) {
  static const D dR[6] = {0, 0, .3, .6, -.5, .9};
  for (int q = 0; q < 6; q++) { if (R + dR[q] < 3 * p.al.u + Emax + .5) continue; D e = 3e-5 * q; Mat M; ORDER = q; build(M, kx, ky, p, R + dR[q], Emax, most ? -1 : 1); ORDER = 0; NEV++;
    int z = below(M, most ? E + e : E - e); if (z < 0) continue; return most ? z - M.n <= c : z - M.n >= c; }
  return false; }
static bool window(D x, D y, const Par& p, D a, D b, D R) {                                  // exactly two energies in (-b,b), and they lie in (-a,a)
  return certify(x, y, p, b, 1, true, b + .001, R) && certify(x, y, p, -b, -1, false, b + .001, R) && certify(x, y, p, -a, -1, true, b + .001, R) && certify(x, y, p, a, 1, false, b + .001, R); }
// ------------------------------------------------------------------ squares, half side h, unit 2^-20
struct Sq { long x, y, h; };
static bool outside(D x, D y, D h) { D px = x + R3 / 2, py = y + .5, r = R3 / 2, e = 1e-9; return py + h < -e || r * (px + h) - .5 * (py - h) < -e || px - h > r + e || .5 * (px - h) + r * (py - h) > r + e; }
static vector<Sq> start(bool cell) { vector<Sq> v; long h = 1 << 15; for (long x = -(1 << 20) - h; x < (1 << 20); x += 2 * h) for (long y = -(3 << 19) - h; y < (3 << 18); y += 2 * h) {
    if (cell && !(fabs(x * UN) <= .8661 + h * UN && y * UN <= h * UN && y * UN >= -1.5 - h * UN)) continue; v.push_back({x, y, h}); } return v; }
static void quarter(vector<Sq>& v, Sq s) { long h = s.h / 2; for (int i = -1; i < 2; i += 2) for (int j = -1; j < 2; j += 2) v.push_back({s.x + i * h, s.y + j * h, h}); }
static bool cover(const Par& p, D rp, D A, D B, D R, bool cell, long& tiles, Sq& bad) {
  vector<Sq> v = start(cell); tiles = 0;
  while (v.size()) { Sq s = v.back(); v.pop_back(); D x = s.x * UN, y = s.y * UN, h = s.h * UN; if (!cell && outside(x, y, h)) continue; D r = (h * sqrt(2.) + rp) * (1 + 1e-12), r0 = rp * (1 + 1e-12);
    if (A - r > 0 && window(x, y, p, A - r, B + r, R)) { tiles++; continue; }
    if (s.h <= 64 || A - r0 <= 0 || (s.h <= 8192 && !window(x, y, p, A - r0, B + r0, R))) { bad = s; return false; } quarter(v, s); }
  return true; }
// ------------------------------------------------------------------ trial pair with residual, matrices A0, Ax, Ay = (11, 22, 12) entries
typedef map<pair<int, int>, array<D, 4>> Frame;
struct Pair { D a0[3], ax[3], ay[3], r; Frame f; };
static Pair trial(D x, D y, const Par& p, D R, bool keep) {
  Mat M; build(M, x, y, p, R, 0, 0); int N = 2 * M.n; vector<D> a(N * N), h(N * N), w(N); for (int i = 0; i < N * N; i++) h[i] = a[i] = (M.a[i].l + M.a[i].u) / 2;
  int lw = 1 + 6 * N + 2 * N * N, li = 3 + 5 * N, info; vector<D> wk(lw); vector<int> iw(li); dsyevd_("V", "U", &N, a.data(), &N, w.data(), wk.data(), &lw, iw.data(), &li, &info);
  D* V[2] = {&a[(size_t)N * (N / 2 - 1)], &a[(size_t)N * (N / 2)]}; vector<D> g[2]; Pair P; D r2 = 0;
  for (int c = 0; c < 2; c++) { g[c].assign(N, 0); for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) g[c][i] += h[i * N + j] * V[c][j]; }
  for (int t = 0; t < 3; t++) { int c = t == 1, d = t != 0; P.a0[t] = P.ax[t] = P.ay[t] = 0; for (int i = 0; i < N; i++) P.a0[t] += V[c][i] * g[d][i];
    for (int i = 0; i < N; i += 2) { P.ax[t] += V[c][i] * V[d][i] - V[c][i + 1] * V[d][i + 1]; P.ay[t] += V[c][i] * V[d][i + 1] + V[c][i + 1] * V[d][i]; } }
  for (int c = 0; c < 2; c++) for (int i = 0; i < N; i++) { D s = g[c][i] - P.a0[c] * V[c][i] - P.a0[2] * V[1 - c][i]; r2 += s * s; if (M.deg[i / 2] < 3) r2 += 9 * p.al.u * p.al.u * V[c][i] * V[c][i]; }
  P.r = sqrt(r2) + 1e-9; if (keep) for (int i = 0; i < M.n; i++) P.f[{M.s[i].u, M.s[i].w}] = {V[0][2 * i], V[1][2 * i], V[0][2 * i + 1], V[1][2 * i + 1]};
  return P; }
static D normA(const Pair& P) { return fabs(P.a0[0] + P.a0[1]) / 2 + hypot((P.a0[0] - P.a0[1]) / 2, P.a0[2]); }
// E_+>E_- on the kite outside |k|<rho0; uses that the window (A,B) is proved for every k (second-order test, Section 4)
static bool splitting(const Par& p, D A, D B, D rho0, long& tiles, Sq& bad) {
  vector<Sq> v = start(false); tiles = 0;
  while (v.size()) { Sq s = v.back(); v.pop_back(); D x = s.x * UN, y = s.y * UN, h = s.h * UN; if (outside(x, y, h)) continue; D rho = h * sqrt(2.) * (1 + 1e-12), d = hypot(x, y); if ((d + rho) * (1 + 1e-12) < rho0) { tiles++; continue; }
    Pair P = trial(x, y, p, d < .3 ? 8.4 : 6.8, false); D beta = B - P.r - rho; bool ok = beta > A && A + P.r < B - P.r && normA(P) < B - P.r;
    if (ok) { D e2 = (P.r + rho) * (P.r + rho) / (beta - A) + 1e-9, j1 = (P.ax[0] - P.ax[1]) / 2, j2 = (P.ay[0] - P.ay[1]) / 2, nJ = sqrt(j1 * j1 + j2 * j2 + P.ax[2] * P.ax[2] + P.ay[2] * P.ay[2]); ok = hypot((P.a0[0] - P.a0[1]) / 2, P.a0[2]) - nJ * rho - e2 > 0; }
    if (ok) { tiles++; continue; } if (s.h <= 8) { bad = s; return false; } quarter(v, s); }
  return true; }
static bool pointK(const Par& p, D A, D B, D rho0, bool count, bool& cone) {
  D bK = .4; if (!window(0, 0, p, A, bK, 6.8)) bK = B; Pair P = trial(0, 0, p, 9.2, true); D dP = P.r / (bK - normA(P)), t = 0; const D cs = -.5, sn = -R3 / 2;    // turn by 120 degrees, spinor by 240 degrees
  for (auto& e : P.f) { int u = e.first.first, w = e.first.second; auto it = P.f.find({(-u - w) / 2, (3 * u - w) / 2}); if (it == P.f.end()) continue; auto &a = e.second, &b = it->second; for (int c = 0; c < 2; c++) t += b[c] * (cs * a[c] - sn * a[2 + c]) + b[2 + c] * (sn * a[c] + cs * a[2 + c]); }
  D j1 = (P.ax[0] - P.ax[1]) / 2, j2 = (P.ay[0] - P.ay[1]) / 2, j3 = P.ax[2], j4 = P.ay[2], F = j1 * j1 + j2 * j2 + j3 * j3 + j4 * j4, dt = fabs(j1 * j4 - j2 * j3), v0 = (sqrt(max(0., F + 2 * dt)) - sqrt(max(0., F - 2 * dt))) / 2 - 4 * dP, need = rho0 / (bK - rho0 - A);
  bool touch = fabs(t + 1) + 4 * dP < 1; cone = need > 0 && v0 > need; printf("K: touching %s, cone %s; trace of C3 %.6f +- %.1e; other energies at K beyond %.3f; v0 >= %.6f, needed %.6f\n", touch ? "PROVED" : "NOT PROVED", cone ? "PROVED" : count ? "NOT PROVED" : "not used", t, 4 * dP, bK, v0, need); return touch; }
// Euler number on an n x n mesh cut along the long diagonal; uses that the window (A,B) is proved for every k
static bool euler(const Par& p, D A, D B, int n) {
  vector<Frame> f(n * n); D dP = 0; for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { Pair P = trial((i - j) * R3 / 2 / n, 1.5 * (i + j) / n, p, 7.5, true); dP = max(dP, P.r / (B - normA(P))); f[i * n + j] = P.f; }
  auto md = [&](int a) { return ((a % n) + n) % n; }; auto fl = [&](int a) { return (a - md(a)) / n; };
  auto ov = [&](int i, int j, int k, int l, D* o) { Frame &a = f[md(i) * n + md(j)], &b = f[md(k) * n + md(l)]; int g1 = fl(i) - fl(k), g2 = fl(j) - fl(l); o[0] = o[1] = o[2] = o[3] = 0;
    for (auto& e : a) { auto it = b.find({e.first.first + g1 - g2, e.first.second + 3 * (g1 + g2)}); if (it == b.end()) continue; for (int r = 0; r < 2; r++) for (int s = 0; s < 2; s++) for (int c = 0; c < 2; c++) o[2 * r + s] += e.second[2 * c + r] * it->second[2 * c + s]; } };
  vector<int> sg(n * n, 0); sg[0] = 1; vector<pair<int, int>> st = {{0, 0}}; static const int dx[6] = {1, 0, 1, -1, 0, -1}, dy[6] = {0, 1, 1, 0, -1, -1};
  while (st.size()) { auto u = st.back(); st.pop_back(); for (int d = 0; d < 6; d++) { int k = u.first + dx[d], l = u.second + dy[d], id = md(k) * n + md(l); if (!sg[id]) { D o[4]; ov(u.first, u.second, k, l, o); sg[id] = sg[md(u.first) * n + md(u.second)] * (o[0] * o[3] - o[1] * o[2] > 0 ? 1 : -1); st.push_back({md(k), md(l)}); } } }
  bool orient = true; D smin = 9, total = 0, big = 0;
  auto link = [&](int i, int j, int k, int l) { D o[4]; ov(i, j, k, l, o); int s = sg[md(i) * n + md(j)], t = sg[md(k) * n + md(l)]; o[2] *= s; o[3] *= s; o[1] *= t; o[3] *= t; D dt = o[0] * o[3] - o[1] * o[2], F = o[0] * o[0] + o[1] * o[1] + o[2] * o[2] + o[3] * o[3];
    if (dt <= 0) orient = false; smin = min(smin, (sqrt(max(0., F + 2 * dt)) - sqrt(max(0., F - 2 * dt))) / 2); complex<D> z(o[0] + o[3], o[2] - o[1]); return z / abs(z); };
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { D w = arg(link(i, j, i + 1, j) * link(i + 1, j, i + 1, j + 1) * link(i + 1, j + 1, i, j)); total += w; big = max(big, fabs(w)); w = arg(link(i, j, i + 1, j + 1) * link(i + 1, j + 1, i, j + 1) * link(i, j + 1, i, j)); total += w; big = max(big, fabs(w)); }
  D delta = 3. / n / (B - A) * (1 + 1e-12), err = 3 * asin(min(1., (4 * dP + 4 * dP * dP) / smin)), e = fabs(total / 2 / M_PI); bool ok = orient && delta <= .7 && big + err < M_PI && fabs(e - 1) < 1e-6;
  printf("Euler number: %s; |e| = %.6f; projections in a triangle differ by <= %.3f; largest angle %.4f + %.4f\n", ok ? "PROVED" : "NOT PROVED", e, delta, big, err); return ok; }
// ------------------------------------------------------------------ commands
static D secs() { return D(clock()) / CLOCKS_PER_SEC; }
static int row(const char* name) {
  for (auto& r : ROWS) if (!strcmp(r.name, name)) { D un; Par p = physical(r.w, r.ratio, r.hv, r.theta, un); D A = r.A / un * (1 - 1e-13), B = r.B / un * (1 + 1e-13); long n, m = 0; Sq b;
    printf("row %s: w_AB %.1f meV, ratio %.6f, hbar v %.0f meV A, theta %.2f; alpha %.7f unit %.4f meV; A %.2f B %.2f meV\n", name, r.w, r.ratio, r.hv, r.theta, p.al.l, un, r.A, r.B);
    bool w = cover(p, 0, A, B, 6.2, true, n, b); printf("window on a whole cell of the zone: %s, %ld squares, %.0f s\n", w ? "PROVED" : "NOT PROVED", n, secs()); fflush(stdout); if (!w) printf("stopped at %.6f %.6f h %.6f\n", b.x * UN, b.y * UN, b.h * UN);
    bool cone, k = w && pointK(p, A, B, r.rho0, r.count, cone), e = w && euler(p, A, B, 60), s = true; if (r.count && w) { s = splitting(p, A, B, r.rho0, m, b); printf("splitting outside the disc: %s, %ld squares, %.0f s\n", s ? "PROVED" : "NOT PROVED", m, secs()); if (!s) printf("stopped at %.6f %.6f h %.6f\n", b.x * UN, b.y * UN, b.h * UN); }
    bool ok = w && k && e && s && (cone || !r.count); printf("RESULT B row %s %s %s\n", name, r.count ? "with exactly two Dirac points" : "without count", ok ? "OK" : "FAILED"); return !ok; }
  puts("unknown row"); return 1; }
static int range(const char* name, int I0, int N) {
  for (auto& g : RANGES) if (!strcmp(g.name, name)) { struct Box { D a, da, k, dk; int d; }; vector<Box> st; long nb = 0, m = 0; for (int i = 0; i < g.na; i++) for (int j = 0; j < g.nk; j++) if ((i * g.nk + j) % N == I0) { m++; st.push_back({g.a0 + (i + .5) * (g.a1 - g.a0) / g.na, (g.a1 - g.a0) / g.na / 2 * (1 + 1e-9), g.k0 + (j + .5) * (g.k1 - g.k0) / g.nk, (g.k1 - g.k0) / g.nk / 2 * (1 + 1e-9), 0}); }
    bool ok = true; while (st.size() && ok) { Box b = st.back(); st.pop_back(); D pc = (g.p0 + g.p1) / 2, ra = 3 * b.da, rk = 3 * b.a * b.dk, rp = 3 * b.a * (b.k + b.dk) * (g.p1 - g.p0) / 2 * (1 + 1e-9), r = (ra + rk + rp) * (1 + 1e-12); long n; Sq q;
      if (r < g.c && cover(par(I(b.a), I(b.k), pc), r, g.c, g.c, 5.0, false, n, q)) { nb++; continue; } if (b.d > 8) { ok = false; printf("stopped at alpha %.6f kappa %.6f\n", b.a, b.k); break; }
      b.d++; Box c = b; if (ra > rk) { b.da /= 2; c.da = b.da; b.a -= b.da; c.a += c.da; } else { b.dk /= 2; c.dk = b.dk; b.k -= b.dk; c.k += c.dk; } st.push_back(b); st.push_back(c); }
    printf("RESULT B range %s piece %d of %d: %ld boxes of the grid, %ld after division, %ld counts, %.0f s %s\n", name, I0, N, m, nb, NEV, secs(), ok ? "OK" : "FAILED"); return !ok; }
  puts("unknown range"); return 1; }
static int gamma_() { bool all = true; struct G { D ratio, e[2], d[2]; }; for (G g : {G{.8, {3.697, 24.75}, {.0005, .005}}, G{.7, {3.248, 39.11}, {.0005, .005}}}) { D un; Par p = physical(110, g.ratio, 5944, 1.05, un); p = par(p.al, p.ka, 0); D x = -R3 / 2, y = -.5; bool ok = true;
    for (int t = 0; t < 2; t++) { D lo = (g.e[t] - g.d[t]) / un * (1 + 1e-13), hi = (g.e[t] + g.d[t]) / un * (1 - 1e-13); int c = t ? 1 : 0, m = t ? 3 : 1;           // N rises from c to m between lo and hi: m-c energies there; mirror image at negative energy
      ok &= certify(x, y, p, lo, c, true, .5, 8) && certify(x, y, p, hi, m, false, .5, 8) && certify(x, y, p, -hi, -m, true, .5, 8) && certify(x, y, p, -lo, -c, false, .5, 8); }
    printf("ratio %.1f, no rotation, Gamma: pair at +-%.3f(+-%.4f), next energies, double, at +-%.2f(+-%.3f) meV: %s\n", g.ratio, g.e[0], g.d[0], g.e[1], g.d[1], ok ? "PROVED" : "NOT PROVED"); all &= ok; }
  printf("RESULT B gamma: agreement with the printed values 3.697, 24.75 and 3.248, 39.11 to all printed digits %s\n", all ? "OK" : "FAILED"); return !all; }
static int controls() { struct C { const char* s; D w, ratio, hv, th, A, B; }; bool all = true;
  for (C c : {C{"angle 1.5 degrees", 110, .8, 5944, 1.5, 5.2, 22.2}, C{"ratio 1", 110, 1, 5944, 1.05, 5.2, 22.2}, C{"w_AB 125 meV", 125, .8, 5944, 1.05, 5.2, 22.2}, C{"A below the true width", 110, .8, 5944, 1.05, 5.0, 22.2}, C{"B above the true gap", 110, .8, 5944, 1.05, 5.2, 22.6}}) {
    D un; Par p = physical(c.w, c.ratio, c.hv, c.th, un); D A = c.A / un, B = c.B / un; long n; Sq b; bool acc = cover(p, 0, A, B, 6.6, true, n, b); string why = "no certified reason"; D X = 0, Y = 0;
    if (!acc) for (int i = 0; i < 169 && why[0] == 'n'; i++) { int j = (i + 84) % 169; X = b.x * UN + .01 * (j / 13 - 6); Y = b.y * UN + .01 * (j % 13 - 6);
      if (certify(X, Y, p, A, 0, true, B + .01, 6.8) || certify(X, Y, p, -A, 0, false, B + .01, 6.8)) why = "certified: an energy of the pair is outside [-A,A]";
      else if (certify(X, Y, p, B, 2, false, B + .01, 6.8) || certify(X, Y, p, -B, -2, true, B + .01, 6.8)) why = "certified: another energy is inside (-B,B)"; }
    printf("control %s (A %.1f, B %.1f meV): %s; at k = (%.4f, %.4f) %s\n", c.s, c.A, c.B, acc ? "ACCEPTED" : "refused", X, Y, why.c_str()); fflush(stdout); all &= !acc && why[0] == 'c'; }
  printf("RESULT B controls: all false statements refuted %s\n", all ? "OK" : "FAILED"); return !all; }
int main(int c, char** v) { string m = c > 1 ? v[1] : ""; if (m == "row" && c > 2) return row(v[2]); if (m == "range" && c > 4) return range(v[2], atoi(v[3]), atoi(v[4])); if (m == "gamma") return gamma_(); if (m == "controls") return controls(); puts("cert_b row NAME | range NAME I N | gamma | controls"); return 1; }
