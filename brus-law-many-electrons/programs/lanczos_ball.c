/* Lowest eigenvalue of the pair of particles coupled to n four-level atoms (Section 2), matrix-free Lanczos, double precision.
   usage: lanczos_ball MODEL t_e t_h omega d v_0 lambda n x1 y1 z1 ... ;  MODEL 0: no pair (energy E_0), A: Model A, B: Model B.  E_g = 0.
   A state is (x, z, c): electron on atom x, hole on atom z, c = base-4 number, digit y = state of atom y (0 = s, 1..3 = p_1..p_3). */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n, pairs, site[12][3]; static char model; static double te, th, omega, d, v0, lambda, G[12][12][3], T[12][12][3][3], r1[12][12];
static long conf, pw[13]; static unsigned char *number;
static int digit(long c, int y) { return (int)(c / pw[y] % 4); }
static void apply(const double *u, double *w) {
  memset(w, 0, sizeof(double) * pairs * conf);
  for (int b = 0; b < pairs; b++) {
    int x = b / n, z = b % n; const double *U = u + b * conf; double *W = w + b * conf, e = 0;
    if (model != '0') e = 6 * (te + th) - lambda * (x == z ? v0 : r1[x][z]);
    for (long c = 0; c < conf; c++) W[c] += (e + omega * number[c]) * U[c];
    if (model != '0') for (int s = 0; s < n; s++) {                              /* hops */
      if (fabs(r1[x][s] - 1) < 1e-9) { const double *S = u + (s * n + z) * conf; for (long c = 0; c < conf; c++) W[c] -= te * S[c]; }
      if (fabs(r1[z][s] - 1) < 1e-9) { const double *S = u + (x * n + s) * conf; for (long c = 0; c < conf; c++) W[c] -= th * S[c]; } }
    for (int y = 0; y < n; y++) {
      if (model != '0') for (long c = 0; c < conf; c++) if (digit(c, y) == 0) for (int k = 0; k < 3; k++) {   /* -lambda f_y.A_y */
        double f = lambda * d * (G[y][z][k] - G[y][x][k]); long c1 = c + (k + 1) * pw[y]; W[c1] -= f * U[c]; W[c] -= f * U[c1]; }
      for (int q = y + 1; q < n; q++) for (long c = 0; c < conf; c++) if (digit(c, y) == 0 && digit(c, q) == 0)    /* dipole-dipole */
        for (int k = 0; k < 3; k++) for (int l = 0; l < 3; l++) { double t = lambda * d * d * T[y][q][k][l]; if (t == 0) continue;
          long a = (k + 1) * pw[y], e2 = (l + 1) * pw[q]; W[c + a + e2] += t * U[c]; W[c] += t * U[c + a + e2]; W[c + e2] += t * U[c + a]; W[c + a] += t * U[c + e2]; } }
    if (model == 'B') for (long c = 0; c < conf; c++) if (digit(c, z)) W[c] = 0;           /* projection Q: the atom of the hole is not excited */
  } }
static double smallest(const double *a, const double *b, int m) {                              /* tridiagonal matrix, bisection with Sturm sequences */
  double hi = a[0], lo = hi; for (int i = 0; i < m; i++) { double s = a[i] - (i ? fabs(b[i-1]) : 0) - (i < m - 1 ? fabs(b[i]) : 0); if (s < lo) lo = s; }
  for (int it = 0; it < 120; it++) { double mid = (lo + hi) / 2, q = a[0] - mid; int neg = q < 0;
    for (int i = 1; i < m && !neg; i++) { if (q == 0) q = 1e-300; q = a[i] - mid - b[i-1] * b[i-1] / q; neg = q < 0; } if (neg) hi = mid; else lo = mid; }
  return (lo + hi) / 2; }
int main(int argc, char **v) {
  if (argc < 9) return 2; model = v[1][0]; te = atof(v[2]); th = atof(v[3]); omega = atof(v[4]); d = atof(v[5]); v0 = atof(v[6]); lambda = atof(v[7]); n = atoi(v[8]);
  if (n > 7 || argc != 9 + 3 * n) return 2;
  for (int i = 0; i < n; i++) for (int k = 0; k < 3; k++) site[i][k] = atoi(v[9 + 3 * i + k]);
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (i != j) { double r[3], s = 0; for (int k = 0; k < 3; k++) { r[k] = site[i][k] - site[j][k]; s += r[k] * r[k]; }
    r1[i][j] = 1 / sqrt(s); for (int k = 0; k < 3; k++) { G[i][j][k] = r[k] * pow(s, -1.5); for (int l = 0; l < 3; l++) T[i][j][k][l] = ((k == l) - 3 * r[k] * r[l] / s) * pow(s, -1.5); } }
  pw[0] = 1; for (int i = 0; i < 12; i++) pw[i + 1] = 4 * pw[i]; conf = pw[n]; pairs = model == '0' ? 1 : n * n;
  number = malloc(conf); for (long c = 0; c < conf; c++) { number[c] = 0; for (int y = 0; y < n; y++) number[c] += digit(c, y) > 0; }
  long N = pairs * conf; double *p = calloc(N, 8), *q = calloc(N, 8), *w = calloc(N, 8), a[400], b[400], s = 0, old = 0, e = 0; int m;
  for (int i = 0; i < pairs; i++) { q[i * conf] = 1; s += 1; } for (long i = 0; i < N; i++) q[i] /= sqrt(s);
  for (m = 0; m < 400;) { apply(q, w); s = 0; for (long i = 0; i < N; i++) s += w[i] * q[i]; a[m] = s; double t = 0, before = m ? b[m-1] : 0;
    for (long i = 0; i < N; i++) { w[i] -= s * q[i] + before * p[i]; t += w[i] * w[i]; } b[m++] = t = sqrt(t); e = smallest(a, b, m);
    if (t < 1e-12 || (m > 15 && fabs(e - old) < 2e-14 * (1 + fabs(e)))) break; old = e; double *h = p; p = q; q = w; w = h; for (long i = 0; i < N; i++) q[i] /= t; }
  printf("%.15g %ld %d\n", e, N, m); return 0; }
