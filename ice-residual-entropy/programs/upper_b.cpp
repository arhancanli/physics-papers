// Upper bound, program B: exact 64-bit integers. usage: upper_b FILE STEPS [sector K]
// The basis is split into a high and a low half word; states with the same high half are stored together.
// The largest entry is checked to be below 2^62 before every gate; a gate at most doubles it. So nothing wraps around.
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>
using namespace std;
typedef unsigned long long u; typedef unsigned w; typedef unsigned __int128 U;
int main(int argc, char** v) {
  FILE* f = fopen(v[1], "r"); int J = atoi(v[2]), NT = 2, N, ng; if (!f || fscanf(f, "%d %d", &N, &ng)!=2) return 1;
  int K = argc>3 ? atoi(v[3]) : N/2; vector<int> a(ng), b(ng), pm(N);
  for (int i=0; i<ng; i++) if (fscanf(f, "%d %d", &a[i], &b[i])!=2) return 1;
  for (auto& x : pm) if (fscanf(f, "%d", &x)!=1) return 1;
  int LB = N/2; u HS = 1ull<<(N-LB), LS = 1ull<<LB; vector<vector<w>> cls(LB+1); vector<w> rk(LS);
  for (u s=0; s<LS; s++) { auto& q = cls[__builtin_popcountll(s)]; rk[s] = q.size(); q.push_back(s); }
  vector<u> off(HS+1); u D = 0; for (u h=0; h<HS; h++) { off[h] = D; int p = K-__builtin_popcountll(h); if (p>=0 && p<=LB) D += cls[p].size(); } off[HS] = D;
  vector<u> x(D); vector<w> x0(D, 1);
  auto par = [&](auto fn) { vector<thread> t; for (int i=0; i<NT; i++) t.emplace_back([&, i] { for (u h=i; h<HS; h+=NT) { int p = K-__builtin_popcountll(h); if (p>=0 && p<=LB) fn(h, p, i); } }); for (auto& q : t) q.join(); };
  auto image = [&](u s) { u q=0; for (u m=s; m; m&=m-1) q |= 1ull<<pm[__builtin_ctzll(m)]; return x[off[q>>LB]+rk[q&(LS-1)]]; };
  for (int j=0; ; j++) {
    u mx = 0; for (u i=0; i<D; i++) { x[i] = x0[i]; if (x[i]>mx) mx = x[i]; }
    for (int g=0; g<ng; g++) {
      if (mx >= (1ull<<62)) { puts("REFUSED overflow test"); return 1; }
      vector<u> m(NT, 0); int A = max(a[g], b[g]), B = min(a[g], b[g]);
      par([&](u h, int p, int t) { u *q = &x[off[h]], z, M = m[t]; const auto& L = cls[p];
        if (B>=LB) { u ha = 1ull<<(A-LB), hb = 1ull<<(B-LB); if ((h&ha) && !(h&hb)) { u* r = &x[off[h^ha^hb]]; for (size_t i=0; i<L.size(); i++) { z = q[i]+r[i]; q[i] = r[i] = z; if (z>M) M = z; } } }
        else if (A<LB) { w la = 1u<<A, lb = 1u<<B; for (size_t i=0; i<L.size(); i++) if ((L[i]&la) && !(L[i]&lb)) { u k = rk[L[i]^la^lb]; z = q[i]+q[k]; q[i] = q[k] = z; if (z>M) M = z; } }
        else { u ha = 1ull<<(A-LB); w lb = 1u<<B; if (h&ha) { u* r = &x[off[h^ha]]; for (size_t i=0; i<L.size(); i++) if (!(L[i]&lb)) { u k = rk[L[i]|lb]; z = q[i]+r[k]; q[i] = r[k] = z; if (z>M) M = z; } } }
        m[t] = M; });
      for (u z : m) if (z>mx) mx = z;
    }
    if (j<J) {
      int sh = 0; while ((mx>>sh) >= (1ull<<27)) sh++;
      par([&](u h, int p, int) { const auto& L = cls[p]; for (size_t i=0; i<L.size(); i++) x0[off[h]+i] = (w)(image((h<<LB)|L[i])>>sh)+1; }); continue;
    }
    vector<u> P(NT, 0), Q(NT, 1);
    par([&](u h, int p, int t) { const auto& L = cls[p]; for (size_t i=0; i<L.size(); i++) { u y = image((h<<LB)|L[i]), z = x0[off[h]+i]; if ((U)y*Q[t] > (U)P[t]*z) { P[t] = y; Q[t] = z; } } });
    u p=0, q=1; for (int t=0; t<NT; t++) if ((U)P[t]*q > (U)p*Q[t]) { p = P[t]; q = Q[t]; }
    u g=p, r=q; while (r) { u t = g%r; g = r; r = t; }
    printf("N=%d sector=%d dimension=%llu oxygens=%d ratio=%llu/%llu largest=%llu\n", N, K, D, ng, p/g, q/g, mx); return 0;
  }
}
