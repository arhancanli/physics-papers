/* Monte Carlo for one repton chain in equilibrium (floating point; a test, not part of any proof).
   usage: chain_mc n z units seed      n = number of links, z = number of directions, units = length of the run in units of z n^3/pi^2
   Every link carries its time of birth. From one long run in equilibrium the program computes
   (1) tau * pi^2/(z n^2 W): the longest relaxation time, from the decay of the correlation function of u = cos(pi Phi/(rho n)),
       summed over the links that are present at both times;
   (2) R = V * 12/(z n^2 W): the viscosity over the modulus, from the identity  qbar I = E sum (Phi_exit^2 - Phi_start^2) - E sum int (q - qbar) dt.
   Errors: one standard deviation from 20 blocks. Time is counted in events divided by the total rate of the clocks. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#define NB 20
#define MM 20
#define PI 3.14159265358979323846
static uint64_t s[4];
static inline uint64_t rot(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t next(void) {            /* xoshiro256** */
  uint64_t a = rot(s[1] * 5, 7) * 9, t = s[1] << 17;
  s[2] ^= s[0]; s[3] ^= s[1]; s[1] ^= s[2]; s[0] ^= s[3]; s[2] ^= t; s[3] = rot(s[3], 45); return a; }
static inline double U(void) { return (next() >> 11) * 0x1.0p-53; }

int main(int argc, char **argv) {
  if (argc < 5) { printf("usage: chain_mc n z units seed\n"); return 2; }
  int n = atoi(argv[1]), z = atoi(argv[2]); double units = atof(argv[3]); uint64_t seed = strtoull(argv[4], 0, 10);
  for (int i = 0; i < 4; i++) { seed += 0x9e3779b97f4a7c15ULL; uint64_t y = seed;
    y = (y ^ (y >> 30)) * 0xbf58476d1ce4e5b9ULL; y = (y ^ (y >> 27)) * 0x94d049bb133111ebULL; s[i] = y ^ (y >> 31); }
  double r = z + 1.0, rho = z / r, W = n - 1 + 2 / r, w = 1 / W, w0 = w / r, Sb = rho * n / 2, c1 = 0.5 - w0, qb = 2 * rho * (1 - rho) * w;
  double rate = (n - 1) + 2 * r, unit = z * (double)n * n * W / (PI * PI);
  /* o[i] = 0 (stored length) or 1 + slot of the link */
  int *o = calloc(n, sizeof(int)), *freeslot = calloc(n, sizeof(int)), nf = 0;
  double *born = calloc(n, 8), *q1b = calloc(n, 8), *q2b = calloc(n, 8), *hist = calloc((size_t)n * MM, 8); int *nh = calloc(n, sizeof(int));
  double S = 0; int M = 0, D = 0;
  for (int i = 0; i < n; i++) { if (U() < rho) { o[i] = 1 + i; S += 1 - w0 - w * i; M++; } else freeslot[nf++] = i; born[i] = -1; }
  for (int i = 0; i + 1 < n; i++) D += (o[i] != 0) != (o[i + 1] != 0);
  double var = 0, k3 = 0;
  for (int i = 0; i < n; i++) { double a = 1 - w0 - w * i; var += a * a * rho * (1 - rho); k3 += a * a * a * rho * (1 - rho) * (1 - 2 * rho); }
  double phi0 = 2 * (Sb * Sb * Sb + 3 * Sb * var + k3) / 3 - rho * n / 12;      /* E sum_x Phi^2, exact */
  uint64_t grid = (uint64_t)(0.04 * unit * rate), warm = 3 * 25 * grid, blk = (uint64_t)(units * 25 / NB) * grid, ev = 0;
  double R[NB]; static double C[NB][MM + 1];
  double Q1 = 0, Q2 = 0, q0 = w * w * 2 * z / (r * r) - qb, qe = w * w * (z - 1) / (r * r), w2 = w * w;
  for (int k = -1; k < NB; k++) {
    uint64_t end = k < 0 ? warm : warm + blk * (k + 1); double a0 = 0, a2 = 0, a3 = 0;
    while (ev < end) {
      double u = U() * rate, q = q0 + w2 * D - qe * ((o[0] != 0) + (o[n - 1] != 0)); Q1 += q; Q2 += q * (double)ev; ev++;
      if (u < n - 1) { int i = (int)u; int a = o[i], b = o[i + 1];
        if ((a != 0) != (b != 0)) {
          if (i > 0) D += (o[i - 1] != 0) == (a != 0) ? 1 : -1;
          if (i + 2 < n) D += (o[i + 2] != 0) == (b != 0) ? 1 : -1;
          S += a ? -w : w; o[i] = b; o[i + 1] = a; } }
      else { double q3 = u - (n - 1); int left = q3 < r; if (!left) q3 -= r; int i = left ? 0 : n - 1, j = left ? 1 : n - 2; double a = left ? 1 - w0 : w0;
        if (o[i]) { if (q3 < 1) { int k0 = o[i] - 1;
            if (born[k0] >= 0) { double T = (double)ev - born[k0], P = (left ? S : M - S) - c1;
              a0 += T; a2 += T * P * P; a3 += ((Q2 - q2b[k0]) - born[k0] * (Q1 - q1b[k0])) / rate; }
            o[i] = 0; freeslot[nf++] = k0; S -= a; M--; D += o[j] ? 1 : -1; } }
        else if (q3 < z) { int k0 = freeslot[--nf]; o[i] = k0 + 1; born[k0] = (double)ev; q1b[k0] = Q1; q2b[k0] = Q2; nh[k0] = 0; S += a; M++; D += o[j] ? -1 : 1; } }
      if (ev % grid == 0) { int K = 0, g = (int)((ev / grid) % MM);
        for (int i = 0; i < n; i++) if (o[i]) { int k0 = o[i] - 1; double c = cos(PI * (K + 0.5 - S) / (rho * n)); K++;
            if (k >= 0) { C[k][0] += c * c; for (int m = 1; m <= nh[k0] && m < MM; m++) C[k][m] += c * hist[k0 * MM + (g - m + MM) % MM]; }
            hist[k0 * MM + g] = c; if (nh[k0] < MM) nh[k0]++; } } }
    if (k >= 0) R[k] = 6 / pow(rho * n, 3) * (rho * n * (a2 - a3) / a0 - phi0); }
  double a = 0, q = 0, T[MM] = {0};
  for (int k = 0; k < NB; k++) { a += R[k] / NB; for (int m = 0; m < MM; m++) T[m] += C[k][m]; }
  for (int k = 0; k < NB; k++) q += (R[k] - a) * (R[k] - a);
  q = sqrt(q / NB / (NB - 1));
  int A = 6, B = 18; double dt = (B - A) * (double)grid / rate / unit, l = dt / log(T[A] / T[B]), m1 = 0, m2 = 0;      /* tau in units of z n^2 W/pi^2 */
  for (int k = 0; k < NB; k++) { double x = dt / log((T[A] - C[k][A]) / (T[B] - C[k][B])); m1 += x / NB; m2 += x * x / NB; }
  double el = sqrt((m2 - m1 * m1) * (NB - 1)), sn = sqrt(n);
  printf("MC z=%d n=%d units=%g seed=%s | tau ratio %.4f +- %.4f | R %.4f +- %.4f | (1-R)sqrt(n) %.3f | (1/tau ratio) R^(2/3) %.4f\n",
         z, n, units, argv[4], l, el, a, q, (1 - a) * sn, pow(a, 2. / 3) / l);
  return 0; }
