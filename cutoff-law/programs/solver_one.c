/* Program one, solver: wave function at the origin of
      i psi_t = -psi''/2 - kappa delta(x) psi + E(t) x psi
   from the Volterra equation  phi(t) = f0(t) + i kappa int K(t,s) phi(s) ds,
   K(t,s) = (2 pi i u)^(-1/2) exp(-i S),  u = t-s,  S = Q(t)-Q(s)-(P(t)-P(s))^2/(2u),  P = int A,  Q = int A^2/2,
   and the mean of the two one-sided derivatives  psi'(t) = g0(t) - kappa int v K phi ds,  v = (P(t)-P(s))/u - A(t).
   Quadrature: trapezoid rule with end corrections of Gregory type (order m) at both ends, singular weights at s = t.
   Input: header n, h, kappa, m; weights (2 m numbers); A, P, Q; f0, g0 (complex).  Output: phi, psi' (complex). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
int main(int c, char **a) {
  if (c < 3) return 1;
  FILE *f = fopen(a[1], "rb"); double hd[4]; size_t r = fread(hd, 8, 4, f);
  int n = (int)hd[0], m = (int)hd[3]; double h = hd[1], k = hd[2];
  double *w = malloc(16 * m), *A = malloc(8 * n), *P = malloc(8 * n), *Q = malloc(8 * n);
  double complex *f0 = malloc(16 * n), *g0 = malloc(16 * n), *y = malloc(16 * n), *x = malloc(16 * n);
  r += fread(w, 8, 2 * m, f); r += fread(A, 8, n, f); r += fread(P, 8, n, f); r += fread(Q, 8, n, f);
  r += fread(f0, 16, n, f); r += fread(g0, 16, n, f); fclose(f);
  if (r != (size_t)(4 + 2 * m + 5 * (long)n)) return 2;
  double *yr = malloc(8 * n), *yi = malloc(8 * n), *is = malloc(8 * (n + 1)), *iu = malloc(8 * (n + 1));
  for (int j = 1; j <= n; j++) { is[j] = 1 / sqrt(j * h); iu[j] = 1 / (j * h); }
  double complex pre = I * k / csqrt(2 * M_PI * I);
  int start = 2 * m;                                       /* the field is still zero there */
  for (int i = 0; i < n; i++) {
    if (i < start) { y[i] = sqrt(k) * cexp(I * k * k / 2 * (i * h)); x[i] = 0; yr[i] = creal(y[i]); yi[i] = cimag(y[i]); continue; }
    double sr = 0, si = 0, xr = 0, xi = 0, pt = P[i], qt = Q[i], at = A[i];
    #pragma clang loop vectorize(enable)
    for (int j = 0; j < i; j++) {
      double u = iu[i - j], d = pt - P[j], S = qt - Q[j] - 0.5 * d * d * u, co = cos(S), sn = sin(S), b = is[i - j];
      double gr = b * (co * yr[j] + sn * yi[j]), gi = b * (co * yi[j] - sn * yr[j]), v = d * u - at;
      sr += gr; si += gi; xr += v * gr; xi += v * gi; }
    double complex s = (sr + I * si) * h, xx = (xr + I * xi) * h;
    for (int q = 1; q < m; q++) { int j = i - q; double u = iu[q], d = pt - P[j], S = qt - Q[j] - 0.5 * d * d * u;
      double complex G = cexp(-I * S) * y[j]; s += sqrt(h) * w[q] * G; xx += sqrt(h) * w[q] * (d * u - at) * G; }
    for (int j = 0; j < m; j++) { double u = iu[i - j], d = pt - P[j], S = qt - Q[j] - 0.5 * d * d * u;
      double complex G = cexp(-I * S) * y[j] * is[i - j]; s += h * w[m + j] * G; xx += h * w[m + j] * (d * u - at) * G; }
    y[i] = (f0[i] + pre * s) / (1 - pre * sqrt(h) * w[0]);
    x[i] = g0[i] + I * pre * xx;
    yr[i] = creal(y[i]); yi[i] = cimag(y[i]); }
  f = fopen(a[2], "wb"); fwrite(y, 16, n, f); fwrite(x, 16, n, f); fclose(f);
  return 0; }
