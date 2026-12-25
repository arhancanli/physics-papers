/* Shear modulus G_V/kT = I_V/(4V) of the frozen network in d = 2 (unit of length a = 1). Floating point, no proof step.
   Usage: shear_modulus lambda p0 L w h samples sweeps seed
     lambda density, L side of the label box, w width of the clamped layer (label units), h shape diag(e^h, e^-h) of the box.
   Method. S = d/dh log P_h(R) is the mean of the score l(X) over the hidden positions X at fixed record R. The positions from which the
   network was drawn are an exact sample X0 of this conditional law. Hence I_V = E S^2 = E[ l(X0) * m ], where m is the time average of l
   along a Monte Carlo run of the hidden junctions that starts at X0 with the network and the clamped junctions held fixed.
   Printed: G   = E[l(X0) m]/(4V), m from the second half of the run (statistical error in brackets);
            pair = E[l(X0)^2]/(4V), the upper bound with all positions known;
            psi/V = conductance energy per volume in label units; L4/V = sum over strands of (u_i-u_j)^4 per volume (label units). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#define NM 1400            /* largest number of junctions */
#define DM 400             /* largest number of strands at a junction */
static uint64_t s0, s1;
static inline uint64_t rn(void) { uint64_t a = s0, b = s1; s0 = b; a ^= a << 23; s1 = a ^ b ^ (a >> 17) ^ (b >> 26); return s1 + b; }
static inline double U(void) { return (rn() >> 11) * (1.0 / 9007199254740992.0); }
static double X[NM], Y[NM], p0;
static unsigned char A[NM][NM];
static int cl[NM], nb[NM][DM], dg[NM], N;
static int poisson(double m) { int k = 0; double t = 0; for (;;) { t -= log(1 - U()); if (t > m) return k; k++; } }

/* logarithm of the weight of junction i at (x,y): springs of joined pairs, factor 1-p for the others */
static double logweight(int i, double x, double y) {
  double q = 0;
  for (int j = 0; j < N; j++) if (j != i) {
    double dx = x - X[j], dy = y - Y[j], r = dx * dx + dy * dy;
    if (A[i][j]) q -= 0.5 * r; else if (r < 34) q += log1p(-p0 * exp(-0.5 * r));
  }
  return q;
}
/* l(X) = d/dh log of the likelihood of the graph, sum over all pairs */
static double score(void) {
  double q = 0;
  for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) {
    double dx = X[i] - X[j], dy = Y[i] - Y[j], r = dx * dx + dy * dy, g = dx * dx - dy * dy;
    if (A[i][j]) q -= g; else if (r < 34) { double p = p0 * exp(-0.5 * r); q += p / (1 - p) * g; }
  }
  return q;
}
/* conjugate gradients: minimum of sum (u_i-u_j)^2 with u = X at the clamped junctions; returns the minimum, *l4 = sum of fourth powers */
static double u[NM], r_[NM], z_[NM], p_[NM], q_[NM];
static double conductance(double *l4) {
  double rz = 0, r0;
  for (int i = 0; i < N; i++) u[i] = X[i];
  for (int i = 0; i < N; i++) {
    r_[i] = 0;
    if (!cl[i] && dg[i]) for (int k = 0; k < dg[i]; k++) r_[i] -= u[i] - u[nb[i][k]];
    z_[i] = dg[i] ? r_[i] / dg[i] : 0; p_[i] = z_[i]; rz += r_[i] * z_[i];
  }
  r0 = rz;
  for (int it = 0; it < 5000 && rz > 1e-18 * r0 && rz > 0; it++) {
    double pq = 0;
    for (int i = 0; i < N; i++) {
      q_[i] = 0;
      if (!cl[i]) for (int k = 0; k < dg[i]; k++) q_[i] += p_[i] - p_[nb[i][k]];
      pq += p_[i] * q_[i];
    }
    if (pq <= 0) break;
    double al = rz / pq, n = 0;
    for (int i = 0; i < N; i++) { u[i] += al * p_[i]; r_[i] -= al * q_[i]; z_[i] = dg[i] ? r_[i] / dg[i] : 0; n += r_[i] * z_[i]; }
    double b = n / rz; rz = n;
    for (int i = 0; i < N; i++) p_[i] = z_[i] + b * p_[i];
  }
  double e = 0; *l4 = 0;
  for (int i = 0; i < N; i++) for (int k = 0; k < dg[i]; k++) if (nb[i][k] > i) { double g = u[i] - u[nb[i][k]]; e += g * g; *l4 += g * g * g * g; }
  return e;
}
int main(int c, char **v) {
  if (c < 9) { puts("usage: shear_modulus lambda p0 L w h samples sweeps seed"); return 1; }
  double lam = atof(v[1]), L = atof(v[3]), w = atof(v[4]), h = atof(v[5]); p0 = atof(v[2]);
  int ns = atoi(v[6]), sw = atoi(v[7]);
  s0 = (uint64_t)atoi(v[8]) * 7919 + 12345; s1 = 99991; for (int i = 0; i < 50; i++) rn();
  double Lx = L * exp(h), Ly = L * exp(-h), wx = w * exp(h), wy = w * exp(-h), V = L * L;
  double st = 1.92 / sqrt(1 + lam * 5.6 * p0 / 2), S[4] = {0}, S2[4] = {0};
  for (int m = 0; m < ns; m++) {
    N = poisson(lam * V); if (N >= NM) { puts("too many junctions"); return 1; }
    for (int i = 0; i < N; i++) { X[i] = U() * Lx; Y[i] = U() * Ly; cl[i] = X[i] < wx || X[i] > Lx - wx || Y[i] < wy || Y[i] > Ly - wy; dg[i] = 0; }
    for (int i = 0; i < N; i++) {
      A[i][i] = 0;
      for (int j = i + 1; j < N; j++) {
        double dx = X[i] - X[j], dy = Y[i] - Y[j], r = dx * dx + dy * dy; int k = U() < p0 * exp(-0.5 * r);
        A[i][j] = A[j][i] = k;
        if (k) { nb[i][dg[i]++] = j; nb[j][dg[j]++] = i; if (dg[i] >= DM - 1 || dg[j] >= DM - 1) { puts("too many strands"); return 1; } }
      }
    }
    double l4, f[4]; f[2] = conductance(&l4) * exp(-2 * h); f[3] = l4 * exp(-4 * h);
    double l0 = score(), acc = 0; int cnt = 0;
    for (int t = 0; t < sw; t++) {
      for (int i = 0; i < N; i++) if (!cl[i]) {
        double x = X[i] + st * (2 * U() - 1), y = Y[i] + st * (2 * U() - 1);
        if (x < wx || x > Lx - wx || y < wy || y > Ly - wy) continue;
        double d = logweight(i, x, y) - logweight(i, X[i], Y[i]);
        if (d >= 0 || U() < exp(d)) { X[i] = x; Y[i] = y; }
      }
      if (t >= sw / 2 && t % 4 == 3) { acc += score(); cnt++; }
    }
    f[0] = cnt ? l0 * acc / cnt / 4 : 0; f[1] = l0 * l0 / 4;
    for (int k = 0; k < 4; k++) { S[k] += f[k]; S2[k] += f[k] * f[k]; }
  }
  const char *nm[4] = {"G", "pair", "psi/V", "L4/V"};
  printf("RESULT lambda=%g strands=%.1f p0=%g L=%g w=%g h=%g samples=%d sweeps=%d |", lam, lam * 6.283185 * p0, p0, L, w, h, ns, sw);
  for (int k = sw > 0 ? 0 : 1; k < 4; k++) { double a = S[k] / ns; printf(" %s=%.4f(%.4f)", nm[k], a / V, sqrt((S2[k] / ns - a * a) / ns) / V); }
  printf("\n");
  return 0;
}
