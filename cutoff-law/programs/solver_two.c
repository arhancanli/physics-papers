/* Program two, solver (written separately from solver_one.c).
   phi(t) = f0(t) + i k int_{t0}^t K phi ds,   psi'(t) = g0(t) - k int v K phi ds,   K = (2 pi i u)^(-1/2) exp(-i S).
   Near part 0 <= u <= m h: product integration against u^(-1/2) (degree m).  Far part: trapezoid rule with end corrections. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
#undef I
static const double complex I_ = _Complex_I;
typedef double complex cd;
int main(int ac, char **av) {
  if (ac < 3) return 1;
  FILE *f = fopen(av[1], "rb"); double hd[5]; if (fread(hd, 8, 5, f) != 5) return 1;
  int n = hd[0], m = hd[1], q = hd[2]; double h = hd[3], k = hd[4], I = k * k / 2;
  double *a = malloc(8 * (m + 1)), *c = malloc(8 * q), *A = malloc(8 * n), *P = malloc(8 * n), *Q = malloc(8 * n);
  cd *f0 = malloc(16 * n), *g0 = malloc(16 * n), *y = malloc(16 * n), *x = malloc(16 * n);
  size_t r = fread(a, 8, m + 1, f); r += fread(c, 8, q, f); r += fread(A, 8, n, f); r += fread(P, 8, n, f); r += fread(Q, 8, n, f); r += fread(f0, 16, n, f); r += fread(g0, 16, n, f);
  fclose(f); if (r != (size_t)(m + 1 + q + 5 * (long)n)) return 2;
  double *yr = malloc(8 * n), *yi = malloc(8 * n), *ru = malloc(8 * n), *iu = malloc(8 * n);
  for (int j = 1; j < n; j++) { iu[j] = 1 / (j * h); ru[j] = sqrt(iu[j]); }
  cd pre = 1 / csqrt(2 * M_PI * I_); int st = m + 2 * q + 2;
  for (int i = 0; i < n; i++) {
    if (i < st) { y[i] = sqrt(k) * cexp(I_ * I * (i * h)); x[i] = 0; yr[i] = creal(y[i]); yi[i] = cimag(y[i]); continue; }
    double p = P[i], Qi = Q[i], Ai = A[i], s1 = 0, s2 = 0, s3 = 0, s4 = 0; int jm = i - m;
    #pragma clang loop vectorize(enable) interleave(enable)
    for (int j = 0; j <= jm; j++) {
      double d = p - P[j], b = d * iu[i - j], S = Qi - Q[j] - .5 * d * b, C = cos(S), s = sin(S), g = ru[i - j], v = b - Ai;
      double re = g * (C * yr[j] + s * yi[j]), im = g * (C * yi[j] - s * yr[j]); s1 += re; s2 += im; s3 += v * re; s4 += v * im; }
    cd T = s1 + I_ * s2, X = s3 + I_ * s4;
    for (int e = 0; e < 2; e++) for (int l = 0; l < q; l++) { int j = e ? jm - l : l; double d = p - P[j], b = d * iu[i - j], S = Qi - Q[j] - .5 * d * b;
      cd z = c[l] * ru[i - j] * cexp(-I_ * S) * y[j]; T += z; X += (b - Ai) * z; }
    T *= h; X *= h;
    for (int l = 1; l <= m; l++) { int j = i - l; double d = p - P[j], b = d * iu[l], S = Qi - Q[j] - .5 * d * b;
      cd z = sqrt(h) * a[l] * cexp(-I_ * S) * y[j]; T += z; X += (b - Ai) * z; }
    y[i] = (f0[i] + I_ * k * pre * T) / (1 - I_ * k * pre * sqrt(h) * a[0]);
    x[i] = g0[i] - k * pre * X; yr[i] = creal(y[i]); yi[i] = cimag(y[i]); }
  f = fopen(av[2], "wb"); fwrite(y, 16, n, f); fwrite(x, 16, n, f); fclose(f); return 0; }
