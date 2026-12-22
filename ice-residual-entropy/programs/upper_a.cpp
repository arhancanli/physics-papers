// Upper bound, program A: exact 64-bit integers. usage: upper_a FILE STEPS THREADS [sector=K] [double] [start=2^s given as s]
// Basis: words of N bits with K ones (K = N/2 rounded down) in increasing order, found by binomial sums.
// x = vector of positive integers from STEPS rounded iterations; y = T^M x exactly; prints max y/x as a fraction.
// A gate replaces the entries (u,v) of a pair by (u+v,u+v): it at most doubles the largest entry, and entries never decrease.
// OVERFLOW TEST: the largest entry is compared with 2^63 before every gate, so no sum reaches 2^64.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <thread>
#include <vector>
using namespace std;
typedef unsigned long long u; typedef unsigned w; typedef unsigned __int128 U;
u C[41][41]; int N, K; vector<u> tab[5];           // tab[byte][value + 256*(ones below)]
u rankOf(u s) { u r=0; int c=0; for (int b=0; b*8<N; b++) { int v = (s>>(8*b))&255; r += tab[b][v+256*c]; c += __builtin_popcount(v); } return r; }
u unrank(u r) { u s=0; int k=K; for (int p=N-1; p>=0 && k>0; p--) if (C[p][k]<=r) { r -= C[p][k]; s |= 1ull<<p; k--; } return s; }
u next(u s) { u c = s&-s, r = s+c; return r|(((r^s)>>2)/c); }
int main(int argc, char** v) {
  FILE* f = fopen(v[1], "r"); int J = atoi(v[2]), NT = atoi(v[3]), ng; if (!f || fscanf(f, "%d %d", &N, &ng)!=2) return 1;
  K = N/2; bool twice = false; int start = 0;
  for (int i=4; i<argc; i++) { if (!strncmp(v[i], "sector=", 7)) K = atoi(v[i]+7); if (!strcmp(v[i], "double")) twice = true; if (!strncmp(v[i], "start=", 6)) start = atoi(v[i]+6); }
  vector<int> a(ng), b(ng), pm(N); for (int i=0; i<ng; i++) if (fscanf(f, "%d %d", &a[i], &b[i])!=2) return 1;
  for (auto& x : pm) if (fscanf(f, "%d", &x)!=1) return 1;
  for (int i=0; i<=40; i++) { C[i][0] = 1; for (int j=1; j<=40; j++) C[i][j] = i ? C[i-1][j-1]+C[i-1][j] : 0; }
  for (int B=0; B<5; B++) { tab[B].assign(256*33, 0); for (int o=0; o<=32; o++) for (int x=0; x<256; x++) {
    u r=0; int k=o; for (int i=0; i<8; i++) if (x>>i&1) { k++; if (8*B+i<=40 && k<=40) r += C[8*B+i][k]; } tab[B][x+256*o] = r; } }
  u D = C[N][K]; vector<w> x0(D, 1); vector<u> x(D);
  auto par = [&](auto fn) { vector<thread> t; for (int i=0; i<NT; i++) t.emplace_back([&, i] { fn(D*i/NT, D*(i+1)/NT, i); }); for (auto& q : t) q.join(); };
  auto moved = [&](u s) { u q=0; for (u m=s; m; m&=m-1) q |= 1ull<<pm[__builtin_ctzll(m)]; return q; };
  for (int j=0; ; j++) {
    vector<u> mx(NT, 0); u top = 0;
    par([&](u l, u h, int t) { for (u i=l; i<h; i++) { x[i] = (u)x0[i]<<start; mx[t] = max(mx[t], x[i]); } });
    for (int g=0; g<ng; g++) {
      top = *max_element(mx.begin(), mx.end());
      if (top >= (1ull<<63)) { printf("REFUSED overflow test: an entry reached 2^63 before gate %d of %d\n", g+1, ng); return 1; }
      u A = 1ull<<a[g], B = 1ull<<b[g];
      par([&](u l, u h, int t) { u s = unrank(l), M = mx[t]; for (u i=l; i<h; i++, s=next(s)) if ((s&A) && !(s&B)) { u r = rankOf(s^A^B), z = x[i]+x[r]; x[i] = z; x[r] = z; if (z>M) M = z; } mx[t] = M; });
    }
    top = *max_element(mx.begin(), mx.end());
    if (j<J) {                                       // next start vector: scale to 26 bits, add 1, move the bonds back to their slots
      int sh = 0; while ((top>>sh) >= (1u<<26)) sh++;
      par([&](u l, u h, int) { u s = unrank(l); for (u i=l; i<h; i++, s=next(s)) x0[i] = (w)(x[rankOf(moved(s))]>>sh)+1; }); continue;
    }
    if (twice) x[D/3] *= 2;                          // control: one entry of y doubled
    vector<u> P(NT, 0), Q(NT, 1);
    par([&](u l, u h, int t) { u s = unrank(l); for (u i=l; i<h; i++, s=next(s)) { u y = x[rankOf(moved(s))], z = (u)x0[i]<<start; if ((U)y*Q[t] > (U)P[t]*z) { P[t] = y; Q[t] = z; } } });
    u p=0, q=1; for (int t=0; t<NT; t++) if ((U)P[t]*q > (U)p*Q[t]) { p = P[t]; q = Q[t]; }
    u g=p, r=q; while (r) { u t = g%r; g = r; r = t; }
    printf("N=%d sector=%d dimension=%llu oxygens=%d ratio=%llu/%llu largest=%llu\n", N, K, D, ng, p/g, q/g, top); return 0;
  }
}
