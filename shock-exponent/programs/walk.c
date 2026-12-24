/* Test program 3: the walk of single particles, isotropic scattering, speed of light, clock of the shock frame.
   usage: walk u1 r particles seed.  Free paths are exponential with mean 1 in the fluid frame of each side.
   A particle that is more than 16 diffusion lengths behind the shock counts as escaped (chance to return below e^-16).
   Output: number of escaped particles above ln(p/p0) = 2, sum of the excess of ln p (Hill estimator: s = 3 + number/sum),
   and the mean time of the passages of ln(p/p0) = 2 and 4 divided by t0 = [3/(u1-u2)] [1/(3u1) + 1/(3u2)]. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
static uint64_t S[4];
static inline uint64_t rot(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline double U(void) {          /* xoshiro256**, open interval (0,1) */
  uint64_t r = rot(S[1] * 5, 7) * 9, t = S[1] << 17;
  S[2] ^= S[0]; S[3] ^= S[1]; S[1] ^= S[2]; S[0] ^= S[3]; S[2] ^= t; S[3] = rot(S[3], 45);
  return ((double)(r >> 12) + 0.5) * (1.0 / 4503599627370496.0);
}
int main(int argc, char **argv) {
  if (argc != 5) { fprintf(stderr, "usage: walk u1 r particles seed\n"); return 2; }
  double u1 = atof(argv[1]), r = atof(argv[2]), u2 = u1 / r; long n = atol(argv[3]); uint64_t z = strtoull(argv[4], 0, 10);
  for (int i = 0; i < 4; i++) {         /* splitmix64 */
    z += 0x9e3779b97f4a7c15ULL; uint64_t y = z; y = (y ^ (y >> 30)) * 0xbf58476d1ce4e5b9ULL; y = (y ^ (y >> 27)) * 0x94d049bb133111ebULL; S[i] = y ^ (y >> 31);
  }
  double w = (u1 - u2) / (1 - u1 * u2), G = 1 / sqrt(1 - w * w), g1 = 1 / sqrt(1 - u1 * u1), g2 = 1 / sqrt(1 - u2 * u2), cut = 16 / (3 * u2);
  double number = 0, excess = 0, level[2] = {2, 4}, pass[2] = {0, 0}, time[2] = {0, 0};
  for (long i = 0; i < n; i++) {
    double lp = 0, m = -u1 - (1 - u1) * U(), t = 0; int k = 0;
    for (;;) {
      double x = 0;
      for (;;) {                        /* before the shock, x < 0 */
        double d = -log(U()) * g1, dx = d * (u1 + m);
        if (x + dx >= 0) { t += (-x / (u1 + m)) * (1 + u1 * m); break; }
        x += dx; t += d * (1 + u1 * m); m = 2 * U() - 1;
      }
      lp += log(G * (1 + w * m)); m = (m + w) / (1 + w * m); x = 0; int gone = 0;
      for (;;) {                        /* behind the shock, x > 0 */
        double d = -log(U()) * g2, dx = d * (u2 + m);
        if (x + dx <= 0) { t += (-x / (u2 + m)) * (1 + u2 * m); break; }
        x += dx; t += d * (1 + u2 * m); if (x > cut) { gone = 1; break; }
        m = 2 * U() - 1;
      }
      if (gone) break;
      lp += log(G * (1 - w * m)); m = (m - w) / (1 - w * m);
      while (k < 2 && lp >= level[k]) { pass[k]++; time[k] += t; k++; }
    }
    if (lp > 2) { number++; excess += lp - 2; }
  }
  double t0 = 3 / (u1 - u2) * (1 / (3 * u1) + 1 / (3 * u2));
  printf("walk %g %g %.0f %.6f s = %.4f +- %.4f ; time per unit of ln p between 2 and 4, divided by t0: %.4f\n", r, u1, number, excess,
         3 + number / excess, sqrt(number) / excess, (time[1] / pass[1] - time[0] / pass[0]) / (2 * t0));
  return 0;
}
