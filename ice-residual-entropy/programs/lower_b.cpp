// Lower bound, program B: arrows counted directly, integers only, every scaling rounded in the safe direction.
// usage: lower_b FILE down|up STEPS THREADS.  FILE: n E m, then m operators (number of bits, bit positions, matrix of small integers).
// Prints p q t: for "down" T x >= (p/q) 2^t x, for "up" T x <= (p/q) 2^t x, entry by entry, for a vector x of positive integers.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <thread>
#include <vector>
using namespace std;
typedef unsigned long long u; typedef unsigned __int128 U;
struct Op { int k; int p[6]; vector<u> M; u row; };
int main(int argc, char** v) {
  FILE* f = fopen(v[1], "r"); bool up = !strcmp(v[2], "up"); int J = atoi(v[3]), NT = atoi(v[4]), n, E, m;
  if (!f || fscanf(f, "%d %d %d", &n, &E, &m)!=3) return 1;
  vector<Op> L(m);
  for (auto& o : L) {
    if (fscanf(f, "%d", &o.k)!=1) return 1;
    for (int i=0; i<o.k; i++) if (fscanf(f, "%d", &o.p[i])!=1) return 1;
    int D = 1<<o.k; o.M.resize(D*D); for (auto& x : o.M) if (fscanf(f, "%llu", &x)!=1) return 1;
    o.row = 0; for (int i=0; i<D; i++) { u s=0; for (int j=0; j<D; j++) s += o.M[i*D+j]; o.row = max(o.row, s); }
  }
  int N = n+E; u S = 1ull<<n; vector<u> x(1ull<<N, 0), old(S);
  for (u i=0; i<S; i++) x[i] = 1ull<<40;
  u mx = 1ull<<40;
  for (int it=1; it<=J; it++) {
    memcpy(&old[0], &x[0], S*8); int tot = 0;
    for (auto& o : L) {
      int sh = 0; while ((U)((mx>>sh)+1)*o.row >= ((U)1<<63)) sh++;      // no sum reaches 2^63
      tot += sh; u add = up ? (1ull<<sh)-1 : 0; int D = 1<<o.k, s[6]; memcpy(s, o.p, sizeof s); sort(s, s+o.k);
      int lb = min(s[0], 6); u len = 1ull<<lb, T = 1ull<<(N-o.k-lb);
      vector<u> of(D, 0); for (int i=0; i<D; i++) for (int j=0; j<o.k; j++) if (i>>j&1) of[i] |= 1ull<<o.p[j];
      vector<u> mm(NT, 0); vector<thread> th;
      for (int t=0; t<NT; t++) th.emplace_back([&, t] {
        u buf[64][64], res[64], M = 0;
        for (u q=T*t/NT; q<T*(t+1)/NT; q++) {
          u b = q<<lb; for (int i=0; i<o.k; i++) { u lo = b&((1ull<<s[i])-1); b = ((b>>s[i])<<(s[i]+1))|lo; }
          for (int i=0; i<D; i++) { u* y = &x[b|of[i]]; for (u l=0; l<len; l++) buf[i][l] = (y[l]+add)>>sh; }
          for (int i=0; i<D; i++) {
            memset(res, 0, sizeof res);
            for (int j=0; j<D; j++) { u w = o.M[i*D+j]; if (w) for (u l=0; l<len; l++) res[l] += w*buf[j][l]; }
            u* y = &x[b|of[i]]; for (u l=0; l<len; l++) { y[l] = res[l]; M = max(M, res[l]); }
          }
        }
        mm[t] = M; });
      for (auto& q : th) q.join();
      mx = *max_element(mm.begin(), mm.end());
    }
    if (it<J) continue;
    u p = 0, q = 0;
    for (u i=0; i<S; i++) {
      if (!old[i] || !x[i]) { puts("zero entry"); return 2; }
      bool better = !q || (up ? (U)x[i]*q > (U)p*old[i] : (U)x[i]*q < (U)p*old[i]); if (better) { p = x[i]; q = old[i]; }
    }
    printf("%llu %llu %d\n", p, q, tot);
  }
}
