/* Monte Carlo of the kinds (two colours) on ONE fixed packing of the torus of side L by chains of N sites. Floating point; an
   illustration, not part of any proof. Cluster updates (Swendsen and Wang). Output: the value of chi at which <m^2>^2/<m^4> = 0.62,
   m = mean colour of the chains, found by bisection.
   cc -O2 -o colours colours.c -lm ;  ./colours TYPE L N SWEEPS SEED ;  TYPE: cube rod stair coil plate                          */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static uint64_t z0;
static uint64_t rnd(void) { uint64_t z = (z0 += 0x9E3779B97F4A7C15ULL); z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }
static double uni(void) { return (double)(rnd() >> 11) / 9007199254740992.0; }
static int below(int n) { return (int)(uni() * n); }
static int L, V, *name, chains;
static int wrap(int a) { a %= L; return a < 0 ? a + L : a; }
static int at(int x, int y, int z) { return wrap(x) + L * (wrap(y) + L * wrap(z)); }
static void stop(const char *s) { fprintf(stderr, "%s\n", s); exit(2); }
/* staircase chains: between two layers x+y+z = k, k+1 a third of the hexagons is turned by fair coins; the paths are cut into pieces */
static void stair(int N) {
    if (L % 3 || L % N) stop("stair: L must be a multiple of 3 and of N");
    int *next = malloc(sizeof(int) * V), *off = malloc(sizeof(int) * L), *seen = calloc(V, sizeof(int)); char *coin = malloc(V);
    for (int k = 0; k < L; k++) off[k] = below(3);
    for (int i = 0; i < V; i++) coin[i] = (char)(rnd() >> 63);
    for (int i = 0; i < V; i++) {
        int c[3] = {i % L, i / L % L, i / L / L}, k = (c[0] + c[1] + c[2]) % L, d = ((c[0] - c[1] - off[k]) % 3 + 3) % 3, e = d == 1 ? 0 : d == 2 ? 1 : 2;
        int w[3] = {c[0], c[1], c[2]}; w[e]--;
        int s = coin[at(w[0], w[1], w[2])] ? (e + 1) % 3 : (e + 2) % 3; c[s]++; next[i] = at(c[0], c[1], c[2]); seen[next[i]]++;
    }
    for (int i = 0; i < V; i++) if (seen[i] != 1) stop("stair: not a bijection");
    for (int i = 0; i < V; i++) name[i] = -1;
    for (int i = 0; i < V; i++) if (name[i] < 0) {
        int x = i, len = 0; do { len++; x = next[x]; } while (x != i);
        if (len % N) stop("stair: length");
        for (int k = below(N); k > 0; k--) x = next[x];
        for (int k = 0; k < len; k++) { if (k % N == 0) chains++; name[x] = chains - 1; x = next[x]; }
    }
    free(next); free(off); free(seen); free(coin);
}
/* coils: a random path through all sites (backbite moves), cut into pieces of N sites */
static void coil(int N) {
    int *p = malloc(sizeof(int) * V), *q = malloc(sizeof(int) * V), n = 0;
    for (int z = 0; z < L; z++) for (int b = 0; b < L; b++) for (int a = 0; a < L; a++) { int y = z % 2 ? L - 1 - b : b, x = (z * L + b) % 2 ? L - 1 - a : a; q[at(x, y, z)] = n; p[n++] = at(x, y, z); }
    for (long m = 0; m < 60L * V; m++) {
        int end = (int)(rnd() >> 63), u = end ? p[V - 1] : p[0], c[3] = {u % L, u / L % L, u / L / L}; c[below(3)] += (rnd() >> 63) ? 1 : -1;
        int j = q[at(c[0], c[1], c[2])], lo = end ? j + 1 : 0, hi = end ? V - 1 : j - 1;
        for (; lo < hi; lo++, hi--) { int t = p[lo]; p[lo] = p[hi]; p[hi] = t; q[p[lo]] = lo; q[p[hi]] = hi; }
    }
    for (int i = 0; i < V; i++) name[p[i]] = i / N;
    chains = (V + N - 1) / N; free(p); free(q);
}
static void simple(char t, int N) {
    int l = t == 'c' ? (int)lround(cbrt(N)) : (int)lround(sqrt(N)), *o = malloc(sizeof(int) * L * L);
    if (t == 'r' ? L % N : (L % l || (t == 'c' ? l * l * l : l * l) != N)) stop("N does not fit L");
    for (int i = 0; i < L * L; i++) o[i] = below(N);
    for (int i = 0; i < V; i++) {
        int x = i % L, y = i / L % L, z = i / L / L, m = L / l;
        name[i] = t == 'c' ? x / l + m * (y / l + m * (z / l)) : t == 'p' ? x / l + m * (y / l + m * z) : (x + L * y) * (L / N) + wrap(z + o[x + L * y]) / N;
    }
    chains = V / N; free(o);
}
static int *up; static int root(int a) { while (up[a] != a) { up[a] = up[up[a]]; a = up[a]; } return a; }
static int cmp(const void *a, const void *b) { int64_t x = *(const int64_t *)a, y = *(const int64_t *)b; return (x > y) - (x < y); }
int main(int argc, char **argv) {
    if (argc != 6) stop("usage: colours cube|rod|stair|coil|plate L N SWEEPS SEED");
    const char *ty = argv[1]; L = atoi(argv[2]); int N = atoi(argv[3]), sweeps = atoi(argv[4]); z0 = (uint64_t)atoll(argv[5]);
    if (L < 2 || L > 64 || N < 2) stop("L from 2 to 64, N at least 2");
    V = L * L * L; name = malloc(sizeof(int) * V); chains = 0;
    if (ty[0] == 's') stair(N); else if (!strcmp(ty, "coil")) { if (L % 2) stop("coil: L even"); coil(N); } else simple(ty[0], N);
    int64_t *key = malloc(sizeof(int64_t) * 3 * V); int n = 0;
    for (int i = 0; i < V; i++) { int x = i % L, y = i / L % L, z = i / L / L, b[3] = {at(x + 1, y, z), at(x, y + 1, z), at(x, y, z + 1)};
        for (int d = 0; d < 3; d++) { int64_t p = name[i], q = name[b[d]]; if (p != q) key[n++] = p < q ? p * chains + q : q * chains + p; } }
    qsort(key, n, sizeof(int64_t), cmp);
    int *a = malloc(sizeof(int) * n), *b = malloc(sizeof(int) * n), *w = malloc(sizeof(int) * n), e = 0, wmax = 0;
    for (int i = 0; i < n; i++) { if (i && key[i] == key[i - 1]) w[e - 1]++; else { a[e] = (int)(key[i] / chains); b[e] = (int)(key[i] % chains); w[e++] = 1; } if (w[e - 1] > wmax) wmax = w[e - 1]; }
    free(key); up = malloc(sizeof(int) * chains); int *s = malloc(sizeof(int) * chains), *f = malloc(sizeof(int) * chains); double *p = malloc(sizeof(double) * (wmax + 1));
    double lo = 0.2 / N, hi = 6.0 / N * (ty[0] == 'c' && ty[1] == 'u' ? cbrt(N) : 1), chi = 0;
    for (int it = 0; it < 12; it++) {
        double m2 = 0, m4 = 0; chi = sqrt(lo * hi);
        for (int k = 0; k <= wmax; k++) p[k] = 1 - exp(-chi * k);
        for (int i = 0; i < chains; i++) s[i] = 1;
        for (int t = 0; t < sweeps; t++) {
            for (int i = 0; i < chains; i++) up[i] = i;
            for (int k = 0; k < e; k++) if (s[a[k]] == s[b[k]] && uni() < p[w[k]]) { int x = root(a[k]), y = root(b[k]); if (x != y) up[x] = y; }
            for (int i = 0; i < chains; i++) f[i] = (rnd() >> 63) ? 1 : -1;
            double m = 0; for (int i = 0; i < chains; i++) { s[i] = f[root(i)]; m += s[i]; }
            m /= chains; if (t >= sweeps / 5) { m2 += m * m; m4 += m * m * m * m; }
        }
        if (m2 * m2 / m4 / (sweeps - sweeps / 5) > 0.62) hi = chi; else lo = chi;
    }
    printf("%-5s L=%d N=%-3d chains %5d contacts per chain %7.1f | chi=%.5f chi*N=%.3f chi*(2N+1)=%.3f chi*N^(2/3)=%.3f chi*contacts/2=%.3f\n", ty, L, N, chains, 2.0 * n / chains, chi, chi * N, chi * (2 * N + 1), chi * pow(N, 2. / 3), chi * n / chains);
    return 0;
}
