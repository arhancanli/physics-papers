/* Simulation of the lattice gas itself on a periodic box of L planes with M x M sites (an illustration, no part of a proof).
   V(r)=g^r/r^s summed over periodic images. Moves: heat bath at single sites, flip of a whole plane, exchange of two
   neighbouring planes. Start: every plane empty or full at random.
   Printed: fraction of samples whose sequence of plane majorities is balanced, and the same number for perfectly flat planes
   (exact sum over the 2^L stacks).   usage: simulate M L beta J mu g s sweeps seed */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#define MX 40
static uint64_t a0 = 88172645463325252ULL, a1 = 1234567891011ULL;
static double U(void) { uint64_t a = a0, b = a1; a0 = b; a ^= a << 23; a1 = a ^ b ^ (a >> 17) ^ (b >> 26);
  return ((a1 + b) >> 11) * (1.0 / 9007199254740992.0); }
static int n[MX][MX][MX], L, M;
static double W[MX], self, mu;               /* W[r]: energy of two particles r planes apart on the ring, all images */
static int balanced(int p) {
  for (int w = 1; w < L; w++) { int lo = 99, hi = 0;
    for (int z = 0; z < L; z++) { int q = 0; for (int r = 0; r < w; r++) q += (p >> ((z + r) % L)) & 1; if (q < lo) lo = q; if (q > hi) hi = q; }
    if (hi - lo > 1) return 0; }
  return 1; }
static double field(int z, int i, int j, int skip) {
  double h = -mu + self; for (int r = 1; r < L; r++) { int q = (z + r) % L; if (q != skip && n[q][i][j]) h += W[r]; } return h; }
int main(int c, char **v) {
  if (c < 10) { puts("usage: simulate M L beta J mu g s sweeps seed"); return 1; }
  M = atoi(v[1]); L = atoi(v[2]); double beta = atof(v[3]), J = atof(v[4]); mu = atof(v[5]); double g = atof(v[6]), s = atof(v[7]);
  long sweeps = atol(v[8]); a0 ^= (uint64_t)atoi(v[9]) * 0x9E3779B97F4A7C15ULL;
  double V[MX]; for (int r = 0; r < L; r++) { V[r] = 0; for (int k = 0; k < 200; k++) { int q = r + k * L; if (q) V[r] += pow(g, q) / pow(q, s); } }
  self = V[0]; for (int r = 1; r < L; r++) W[r] = V[r] + V[L - r];
  for (int z = 0; z < L; z++) { int a = U() < .5; for (int i = 0; i < M; i++) for (int j = 0; j < M; j++) n[z][i][j] = a; }
  for (int k = 0; k < 1000; k++) U();
  static char bal[1 << 20]; for (int p = 0; p < (1 << L); p++) bal[p] = (char)balanced(p);
  long good = 0, tot = 0; double dev = 0;
  for (long t = 0; t < sweeps; t++) {
    for (int k = 0; k < M * M * L; k++) { int z = (int)(U() * L), i = (int)(U() * M), j = (int)(U() * M);
      int nb = n[z][(i + 1) % M][j] + n[z][(i + M - 1) % M][j] + n[z][i][(j + 1) % M] + n[z][i][(j + M - 1) % M];
      n[z][i][j] = U() < 1 / (1 + exp(beta * (field(z, i, j, -1) + J * (4 - 2 * nb)))); }
    for (int k = 0; k < L; k++) { int z = (int)(U() * L), y = (z + 1) % L; double e = 0;
      if (k & 1) { for (int i = 0; i < M; i++) for (int j = 0; j < M; j++) e += (1 - 2 * n[z][i][j]) * field(z, i, j, -1);
        if (e <= 0 || U() < exp(-beta * e)) for (int i = 0; i < M; i++) for (int j = 0; j < M; j++) n[z][i][j] ^= 1; }
      else { for (int i = 0; i < M; i++) for (int j = 0; j < M; j++) if (n[z][i][j] != n[y][i][j])
          e += (n[y][i][j] - n[z][i][j]) * (field(z, i, j, y) - field(y, i, j, z));
        if (e <= 0 || U() < exp(-beta * e)) for (int i = 0; i < M; i++) for (int j = 0; j < M; j++) { int q = n[z][i][j]; n[z][i][j] = n[y][i][j]; n[y][i][j] = q; } } }
    if (t >= sweeps / 10) { int p = 0; for (int z = 0; z < L; z++) { int q = 0; for (int i = 0; i < M; i++) for (int j = 0; j < M; j++) q += n[z][i][j];
        int a = 2 * q > M * M; p |= a << z; dev += a ? M * M - q : q; }
      good += bal[p]; tot++; } }
  double *E = malloc(sizeof(double) * (1u << L)), m = 1e300, Zb = 0, Z = 0;
  for (int p = 0; p < (1 << L); p++) { double e = 0; for (int z = 0; z < L; z++) if ((p >> z) & 1) { e += self - mu; for (int r = 1; r < L; r++) if ((p >> ((z + r) % L)) & 1) e += W[r] / 2; }
    E[p] = e; if (e < m) m = e; }
  for (int p = 0; p < (1 << L); p++) { double w = exp(-beta * M * M * (E[p] - m)); Z += w; if (bal[p]) Zb += w; }
  printf("M=%2d L=%d beta=%.2f mu=%.2f samples=%ld sites off the majority %.4f  balanced: simulation %.3f  flat planes %.3f\n",
         M, L, beta, mu, tot, dev / ((double)tot * M * M * L), (double)good / tot, Zb / Z);
  return 0; }
