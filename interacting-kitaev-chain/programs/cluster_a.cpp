// Program A for the cluster certificate.  usage: cluster_a N g,lam,m1[,m2...] ...      (decimals; g, lam, m are multiples of 1/200)
// Works with 200*H_C in the basis of products of sigma^x eigenvectors (subsets s of {0..N-1}): diagonal -200(N-2|s|), off-diagonal -J.
// Trial vectors come from floating-point conjugate gradients.  Everything that is claimed is then checked in exact 128-bit integers:
//   E_up  = Rayleigh quotient, rounded up;                      E_up >= E_0
//   y > 0,  (H-E_up) y >= 0 off the empty set, y(empty)=1   =>  y >= psi        (psi = ground vector with psi(empty)=1)
//   E_lo = -N - sum J y(bond) <= E_0;  z >= 0, (H-E_lo) z <= 0 off the empty set, z(empty)=1  =>  z <= psi
//   X > 0,  (H-E_up-m) X >= B y,  (H-E_up+m) X' >= B y      =>  X >= (H-E_0-m)^{-1} B psi, X' >= (H-E_0+m)^{-1} B psi
//   phi_m <= sum_s y(s^centre) (X+X')(s) / sum_s z(s)^2
// Size of the numbers: entries of y, z are at most about 2^40 and entries of X less than 2^61 (x < 10^6 is tested), rows of 200*H_C sum to less than 2^14,
// energies are below 2^45 in units 2^-32, there are 2^16 terms: every sum stays below 2^120.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;
typedef __int128 I; typedef vector<double> V; typedef vector<long long> W;
const int P = 40, DEN = 200;                        // vectors in units 2^-40
static int N; static long n; static vector<pair<long, long long>> bonds;
static int size_of(long s) { return __builtin_popcountl(s); }
template <class T, class U> static U applyH(const T& v, long s) {
  U r = (U)(-DEN * (N - 2 * size_of(s))) * (U)v[s];
  for (auto& e : bonds) r -= (U)e.second * (U)v[s ^ e.first];
  return r; }
static bool in(long s, int parity, bool drop_empty) { return (size_of(s) & 1) == parity && !(drop_empty && s == 0); }
static void cg(int parity, bool drop, double E, const V& b, V& x) {
  V r(n, 0), d, q(n, 0); double rr = 0, r0 = 0;
  for (long s = 0; s < n; s++) if (in(s, parity, drop)) { r[s] = b[s] - applyH<V, double>(x, s) + E * x[s]; rr += r[s] * r[s]; r0 += b[s] * b[s]; }
  d = r;
  for (int k = 0; k < 3000 && rr > 1e-27 * r0; k++) {
    double dq = 0, m = 0;
    for (long s = 0; s < n; s++) if (in(s, parity, drop)) { q[s] = applyH<V, double>(d, s) - E * d[s]; dq += d[s] * q[s]; }
    if (!(dq > 0)) { x[0] = NAN; return; }
    double a = rr / dq;
    for (long s = 0; s < n; s++) if (in(s, parity, drop)) { x[s] += a * d[s]; r[s] -= a * q[s]; m += r[s] * r[s]; }
    for (long s = 0; s < n; s++) if (in(s, parity, drop)) d[s] = r[s] + m / rr * d[s];
    rr = m; } }
static long long fl(double x) { return (long long)floor(ldexp(x, P)); }
int main(int argc, char** argv) {
  N = atoi(argv[1]); n = 1L << N; int good_rows = 0, rows = 0;
  for (int k = 2; k < argc; k++) {
    vector<double> f; string t = argv[k];
    for (size_t i = 0; i <= t.size();) { size_t j = min(t.find(',', i), t.size()); f.push_back(atof(t.substr(i, j - i).c_str())); i = j + 1; }
    long long G = llround(f[0] * DEN), L = llround(f[1] * DEN), sJ = 0; vector<double> ms(f.begin() + 2, f.end());
    for (double x : f) if (fabs(x * DEN - llround(x * DEN)) > 1e-9) { printf("input is not a multiple of 1/200\nRESULT cluster_a FAIL\n"); return 1; }
    bonds.clear();
    for (int i = 0; i + 1 < N; i++) if (G) bonds.push_back({3L << i, G}), sJ += G;
    for (int i = 0; i + 2 < N; i++) if (L) bonds.push_back({5L << i, L}), sJ += L;
    // floating point: energy by a safeguarded Newton iteration on E = -N - sum J v_E(bond), then the vectors
    V h(n, 0), v(n, 0), om(n, 0), one(n, (double)DEN); for (auto& e : bonds) h[e.first] = e.second;
    double E = -(double)DEN * N - 0.6 * sJ, lo = E, hi = 0;
    for (int it = 0; it < 80; it++) {
      fill(v.begin(), v.end(), 0.); cg(0, true, E, h, v); double F = -(double)DEN * N, s2 = 1, mn = 0;
      for (auto& e : bonds) F -= e.second * v[e.first];
      for (long s = 1; s < n; s++) { s2 += v[s] * v[s]; mn = min(mn, v[s]); }
      if (!(mn > -1e-9) || !isfinite(F) || !isfinite(s2)) { hi = min(hi, E); E = (lo + E) / 2; continue; }
      if (F > E) lo = max(lo, E);
      double En = E + (F - E) / s2; if (En >= hi) En = (lo + hi) / 2;
      bool stop = fabs(En - E) < 1e-12 * fabs(E); E = En; if (stop) break; }
    cg(0, true, E, h, v); cg(0, true, E, one, om);
    // exact part
    W y(n, 0), z(n, 0), fz(n, 0); bool ok = true;
    for (long s = 1; s < n; s++) if (in(s, 0, true)) { y[s] = fl(v[s] + 1e-10 * om[s]) + 1; fz[s] = fl(v[s]); z[s] = max(0LL, fl(v[s] - 1e-7 * om[s])); }
    y[0] = z[0] = fz[0] = 1LL << P;
    I num = 0, den = 0, de = 0;
    for (long s = 0; s < n; s++) if (in(s, 0, false)) { num += applyH<W, I>(fz, s) * (I)fz[s]; de += (I)fz[s] * (I)fz[s]; den += (I)z[s] * (I)z[s]; }
    if (!(num < 0) || de >= ((I)1 << 94)) ok = false;                         // the next line needs num < 0 and must not overflow
    I q0 = num / de, rem = num - q0 * de, Eu = q0 * ((I)1 << 32) + rem * ((I)1 << 32) / de + 1;      // units 2^-32; truncation is upwards here
    for (long s = 1; s < n; s++) if (in(s, 0, true)) { if (y[s] <= 0 || (applyH<W, I>(y, s) << 32) - Eu * (I)y[s] < 0) ok = false; }
    I El = -(I)DEN * N * ((I)1 << 32); for (auto& e : bonds) El -= ((I)e.second * (I)y[e.first] >> 8) + 1;   // rounded down
    for (long s = 1; s < n; s++) if (in(s, 0, true) && z[s] > 0) { if ((applyH<W, I>(z, s) << 32) - El * (I)z[s] > 0) ok = false; }
    int c0 = N / 2; vector<pair<int, long long>> b = {{0, G + L}, {1, L}, {N - 1, G + L}, {N - 2, L}};
    for (double mass : ms) {
      long long M = llround(mass * DEN); bool good = ok, positive = true; I S = 0;
      for (int sg = 1; sg >= -1 && good; sg -= 2) {
        V bf(n, 0), x(n, 0), w(n, 0); vector<I> bi(n, 0); W X(n, 0);
        for (long s = 0; s < n; s++) if (in(s, 1, false)) { for (auto& e : b) bi[s] += (I)e.second * (I)y[s ^ (1L << e.first)]; bf[s] = ldexp((double)bi[s], -P); }
        double Es = E + sg * (double)M; cg(1, false, Es, bf, x); cg(1, false, Es, one, w);
        for (long s = 0; s < n; s++) if (in(s, 1, false)) { if (!(x[s] > 0 && x[s] < 1e6 && w[s] > 0)) { positive = good = false; break; } X[s] = fl(x[s] + 1e-8 * w[s]) + 1; }
        if (!good) break;
        I Ex = Eu + (I)(sg * M) * ((I)1 << 32);
        for (long s = 0; s < n; s++) if (in(s, 1, false)) {
          if (X[s] <= 0 || (applyH<W, I>(X, s) << 32) - Ex * (I)X[s] - (bi[s] << 32) < 0) good = false;
          S += (I)y[s ^ (1L << c0)] * (I)X[s]; } }
      double phi = good ? ((double)S / (double)den) * (1 + 1e-12) : NAN; bool cert = good && S < den; rows++; good_rows += cert;
      const char* why = cert ? "CERTIFIED" : !positive ? "REFUSED, no positive solution in the odd sector: m is above the gap of the cluster" : good ? "REFUSED, phi is not below 1" : "REFUSED, an exact check failed";
      printf("N=%d g=%.3f lam=%.3f m=%.3f phi <= %.6f %s\n", N, (double)G / DEN, (double)L / DEN, (double)M / DEN, phi + 5e-7, why); fflush(stdout); } }
  printf("RESULT cluster_a %d of %d certified %s\n", good_rows, rows, good_rows == rows ? "OK" : "FAIL"); return good_rows != rows; }
