/* Lemma J for one ring size by complete enumeration.   usage: lemma_j N [control]
   Momenta are written as residues modulo N. Grid I: k = 2 pi j/N, -k <-> -j, four momenta sum to zero iff j1+j2+j3+j4 = 0.
   Grid H (N even): k = 2 pi (j+1/2)/N, -k <-> -1-j, condition j1+..+j4 = -2. For odd N grid H is grid I shifted by pi.
   M = one element of every pair {k,-k} together with the self-opposite momenta, stored as a 64 bit word.
   p in M is bad if p+p1+p2+p3=0 has no solution with four different elements of M.
   The lemma: no M and no nonempty set S of pairs such that all p of S are bad in M and, after k -> -k on S, again all are bad.
   control=1 uses only the relations with p1 < N/4 (far too few): the lemma must then fail. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t w;
static int N, ctl; static w full;
static inline w rot(w x, int s) { return s ? ((x << s) | (x >> (N - s))) & full : x; }
int main(int c, char **v) {
  N = atoi(v[1]); ctl = c > 2; full = (N == 64) ? ~0ULL : (1ULL << N) - 1; int failed = 0;
  for (int half = 0; half <= (N % 2 == 0); half++) {
    int a[32], b[32], n = 0; w zero = 0;
    for (int j = 0; j < N; j++) { int o = half ? (2 * N - 1 - j) % N : (N - j) % N; if (o == j) zero |= 1ULL << j; else if (j < o) { a[n] = j; b[n] = o; n++; } }
    int target = half ? N - 2 : 0; unsigned long long with = 0, fail = 0;
#define BADSET(sel, out) { w M = zero, R = 0; for (int i = 0; i < n; i++) M |= 1ULL << ((sel >> i & 1) ? b[i] : a[i]); \
      for (w t = M; t; t &= t - 1) { int j = __builtin_ctzll(t); R |= 1ULL << ((N - j) % N); } out = 0; \
      for (int i = 0; i < n; i++) { int p = (sel >> i & 1) ? b[i] : a[i], good = 0; \
        for (w t = M & ~(1ULL << p); t && !good; t &= t - 1) { int q = __builtin_ctzll(t); if (ctl && q >= N / 4) break; \
          int s = ((target - p - q) % N + 2 * N) % N; w P = M & rot(R, s) & ~(1ULL << p) & ~(1ULL << q); \
          P &= ~(1ULL << ((s - p + N) % N)) & ~(1ULL << ((s - q + N) % N)); \
          if (N % 2) P &= ~(1ULL << ((long)s * (N + 1) / 2 % N)); else if (s % 2 == 0) P &= ~(1ULL << (s / 2)) & ~(1ULL << (s / 2 + N / 2)); \
          if (P) good = 1; } \
        if (!good) out |= 1ULL << i; } }
    for (w x = 0; x < (1ULL << (n - 1)); x++) { w bad, bad2; BADSET(x, bad); if (!bad) continue; with++;
      for (w S = bad; S; S = (S - 1) & bad) { w y = x ^ S; BADSET(y, bad2); if ((bad2 & S) == S) { fail++; break; } } }
    printf("N=%d grid %s: pairs %d, sets M %llu, with a bad element %llu, failures %llu%s\n", N, half ? "H" : "I", n, 1ULL << (n - 1), with, fail, ctl ? " (control)" : "");
    failed |= fail > 0; }
  return failed; }
