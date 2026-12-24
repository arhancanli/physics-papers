// Exact sums on the 4x4 torus (one space, one time direction), antiperiodic in both, SU(3), beta = 0, one staggered field.
// Z(D) = sum over families of disjoint baryon loops (with signs) x monomer-dimer sum, for all 65536 subsets D of sites.
// Tests: chessboard bound (Lemma 4.1) for every D and both parities; Z(D) > 0; Jensen bound (4.1); formula (2.3) against the direct sum;
// canonical sums Z_N >= 0 and Z_4 = 1; the bounds of Theorem 1.1(a).      usage: loops_4x4 M
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std; typedef double D; typedef vector<D> V;
static int id(int x, int t) { return ((t + 4) % 4) * 4 + ((x + 4) % 4); }
static int ls(int s, int dir) { int x = s % 4, t = s / 4; if (dir == 0) return t == 3 ? -1 : 1; int e = (t % 2) ? -1 : 1; return x == 3 ? -e : e; }   // eta and antiperiodic signs
static int nb(int s, int dir, int g) { int x = s % 4, t = s / 4; return dir == 0 ? id(x, t + g) : id(x + g, t); }
struct Loop { int mask, sign, w; }; static vector<Loop> loops; static int st;
static void dfs(int s, int mask, int sg, int h, int len) {                 // directed loops, started at their smallest site
  for (int d = 0; d < 2; d++) for (int g = -1; g <= 1; g += 2) { int y = nb(s, d, g), l = g > 0 ? ls(s, d) : -ls(y, d), hh = h + (d == 0 ? g : 0);
    if (y == st && len >= 3) { loops.push_back({mask, -sg * l, hh / 4}); continue; }
    if (y <= st || (mask >> y & 1)) continue;
    dfs(y, mask | 1 << y, sg * l, hh, len + 1); } }
int main(int c, char **v) {
  D M = c > 1 ? atof(v[1]) : 2; const D al[4] = {1, 1. / 3, 1. / 12, 1. / 36}, f[4] = {1, 1, 2, 6}; int bad = 0;
  for (st = 0; st < 16; st++) dfs(st, 1 << st, 1, 0, 1);
  vector<V> F(9, V(65536, 0.)); F[4][0] = 1;                               // F[w+4][mask]: families with total winding w
  vector<vector<Loop>> by(16); for (auto &q : loops) by[__builtin_ctz(q.mask)].push_back(q);
  for (int s = 15; s >= 0; s--) { vector<V> G = F; for (auto &q : by[s]) for (int w = 0; w < 9; w++) { int w2 = w + q.w; if (w2 < 0 || w2 > 8) continue;
      for (int m = 0; m < 65536; m++) if (F[w][m] != 0 && !(m & q.mask)) G[w2][m | q.mask] += q.sign * F[w][m]; } F = G; }
  // monomer-dimer sums by a symmetric transfer matrix in time; p, q = patterns of present sites in a slice
  vector<V> T(16, V(65536, 0.));
  for (int p = 0; p < 16; p++) for (int a = 0; a < 256; a++) for (int b = a; b < 256; b++) { int A[4], B[4]; bool ok = true; D wt = 1;
      for (int i = 0; i < 4; i++) { A[i] = a >> 2 * i & 3; B[i] = b >> 2 * i & 3; if (!(p >> i & 1) && (A[i] || B[i])) ok = false; if (A[i] + B[i] > 3) ok = false; wt *= al[A[i]] * al[B[i]]; }
      if (!ok) continue; D tot = 0;
      for (int k = 0; k < 256; k++) { D w = 1; for (int i = 0; i < 4 && w != 0; i++) { int l = k >> 2 * ((i + 3) % 4) & 3, r = k >> 2 * i & 3, e = A[i] + B[i] + l + r;
          if (!(p >> i & 1)) w = e ? 0 : w; else w = e > 3 ? 0 : w * 6 / f[3 - e] * pow(M, 3 - e); w *= al[r]; } tot += w; }
      T[p][a * 256 + b] = T[p][b * 256 + a] = tot * sqrt(wt); }
  auto ix = [](int p, int q) { return q * (q + 1) / 2 + p; };
  vector<V> PP(136, V(65536, 0.));                                         // T_p T_q for p <= q; T_q T_p is the transpose
  for (int q = 0; q < 16; q++) for (int p = 0; p <= q; p++) { V &R = PP[ix(p, q)]; for (int a = 0; a < 256; a++) for (int k = 0; k < 256; k++) { D x = T[p][a * 256 + k]; if (x == 0) continue; for (int b = 0; b < 256; b++) R[a * 256 + b] += x * T[q][k * 256 + b]; } }
  auto el = [&](int p, int q, int a, int b) { return p <= q ? PP[ix(p, q)][a * 256 + b] : PP[ix(q, p)][b * 256 + a]; };
  V MD(65536); for (int m = 0; m < 65536; m++) { int p = m & 15, q = m >> 4 & 15, r = m >> 8 & 15, s = m >> 12; D z = 0; for (int a = 0; a < 256; a++) for (int b = 0; b < 256; b++) z += el(p, q, a, b) * el(r, s, b, a); MD[m] = z; }
  V F0(65536, 0.); for (int w = 0; w < 9; w++) for (int m = 0; m < 65536; m++) F0[m] += F[w][m];
  V Z(65536, 0.); for (int m = 0; m < 65536; m++) { D s = 0; for (int g = m;; g = (g - 1) & m) { if (F0[g] != 0) s += F0[g] * MD[m ^ g]; if (!g) break; } Z[m] = s; }
  const int all = 65535; D P0 = log(Z[all]) / 16; printf("M = %g: directed loops %zu, P0 = %.8f, Z(0) = %.12e\n", M, loops.size(), P0, Z[all]);
  printf("Z_N, N=0..4:"); for (int w = 4; w < 9; w++) { D s = 0; for (int m = 0; m < 65536; m++) if (F[w][m] != 0) s += F[w][m] * MD[all ^ m]; printf(" %.12e", s); bad += s <= 0; if (w == 8) bad += fabs(s - 1) > 1e-12; } puts("");
  int s1 = 0, s2 = 0; for (int t = 0; t < 4; t++) { s1 |= (1 << id(0, t)) | (1 << id(1, t)); s2 |= (1 << id(1, t)) | (1 << id(2, t)); }
  D G = P0 - log(Z[s1]) / 8, G2 = P0 - log(Z[s2]) / 8, c1 = 1 / sqrt(M * M + 1), ga = (-c1 - log(1 - c1)) / c1 / c1, d = 3, J = 1.5 * log(1 + 1 / (M * M + d)) - 3 * ga * d / (M * M + 1) / (M * M + 1 + d);
  printf("P0 - Ps = %.8f (other parity %.8f), Jensen bound G_3 = %.8f\n", G, G2, J); bad += J > G || fabs(G - G2) > 1e-9;
  D worst = 1e99, least = 1e99; for (int m = 0; m < 65536; m++) { least = min(least, Z[m]); int n = __builtin_popcount(m); for (int p = 0; p < 2; p++) { int k = 0; for (int t = 0; t < 4; t++) for (int j = 0; j < 2; j++) k += (m >> id(2 * j + p, t) & 1) != (m >> id(2 * j + p + 1, t) & 1); worst = min(worst, P0 * n - G * k - log(Z[m])); } }
  printf("chessboard bound: minimum over all D of [P0|D| - (P0-Ps) n - ln Z(D)] = %.2e; min Z(D) = %.4e\n", worst, least); bad += worst < -1e-9 || least <= 0;
  for (D mu3 : {0.5 * P0, P0, 1.3 * P0}) { D e[9]; for (int w = -4; w <= 4; w++) e[w + 4] = exp(4 * mu3 * w) - 1; V H(65536, 0.); H[0] = 1;
    for (int s = 15; s >= 0; s--) { V K = H; for (auto &q : by[s]) if (q.w) for (int m = 0; m < 65536; m++) if (H[m] != 0 && !(m & q.mask)) K[m | q.mask] += q.sign * e[q.w + 4] * H[m]; H = K; }
    D a = 0, b = 0; for (int m = 0; m < 65536; m++) a += H[m] * Z[all ^ m]; for (int w = 0; w < 9; w++) for (int m = 0; m < 65536; m++) if (F[w][m] != 0) b += exp(4 * mu3 * (w - 4)) * F[w][m] * MD[all ^ m];
    D x = 4 * (log(b) / 16 - max(P0, mu3)), y = log(1 + exp(4 * (mu3 - P0)) + exp(-4 * P0)) - 4 * max(0., mu3 - P0);
    printf("3mu/P0 = %.1f: formula (2.3) %.12e, direct %.12e; N_t[P - max(P0,3mu)] = %.6f, bound %.6f\n", mu3 / P0, a, b, x, y); bad += fabs(a / b - 1) > 1e-10 || x < 0 || x > y; }
  printf("RESULT loops M=%g %s\n", M, bad ? "FAIL" : "PASS"); return bad != 0;
}
