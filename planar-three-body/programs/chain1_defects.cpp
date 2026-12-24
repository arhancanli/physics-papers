// Chain 1, first step: rigorous l1 bounds of the defects C0-C4 of the family and of the frame relations C6, C7.
// Arithmetic: 128-bit fixed point; products by number-theoretic transforms modulo NP primes below 2^62 and Chinese remainders (exact, zero-padded).
// Radii are doubles and are enlarged by 1+1e-12 after every operation; sums of at most 8e6 terms by 1+1e-9.
// Method (Lemma 5): g=x/|x|^3 is the unique branch with g^2 x x~^3 = 1 (x~ = conjugate). A polynomial W=sum W_a I^a is made, h=(W x~)^2 (x x~) - 1 is
// bounded coefficient by coefficient in I; then g=W(1+h)^(-1/2) and |g_a-W_a|_1 <= coefficient of I^a in |W|(I) ((1-|h|(I))^(-1/2)-1).
// Units: I scaled by 2^-15, Phi_a stored as Phi_a 2^(-15|a|). Input: family.bin of unpack.py.
// usage: chain1_defects family.bin n K,U,P NP ES maxGB [K,U,P of C6]     n=0..4 (n=4: also C4 and C6), NP primes, scale 2^-ES.
// Environment TRANSFORM_GB: memory for the transforms in GB. All bounds are printed as hexadecimal floating-point numbers.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <map>
#include <array>
#include <string>
#include <algorithm>
#include <complex>
#include <chrono>
#include <sys/resource.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
typedef unsigned long long u64;
typedef __int128 I;
typedef unsigned __int128 U;
using std::max;
using std::min;
using std::vector;
#define DIE(...)                                                                                                                                     \
  do {                                                                                                                                               \
    printf("ABORT " __VA_ARGS__);                                                                                                                    \
    printf("\n");                                                                                                                                    \
    exit(3);                                                                                                                                         \
  } while (0)
const double INF = 1 + 1e-12;
static int NP = 4, ES = 112;
static double MAXGB = 1.4;
static u64 PR[4];
static auto T0 = std::chrono::steady_clock::now();
double gb() {
  rusage u;
  getrusage(RUSAGE_SELF, &u);
#ifdef __APPLE__
  return u.ru_maxrss / 1e9;
#else
  return u.ru_maxrss / 1e6;
#endif
}
void tick(const char *s) {
  double g = gb();
  printf("  .. %s [%.0fs %.2fGB]\n", s, std::chrono::duration<double>(std::chrono::steady_clock::now() - T0).count(), g);
  fflush(stdout);
  if (g > MAXGB)
    DIE("memory %.2f GB", g);
}
// ---------------- modular arithmetic
static inline u64 mulm(u64 a, u64 b, u64 p) { return (U)a * b % p; }
u64 powm(u64 a, u64 e, u64 p) {
  u64 r = 1;
  for (; e; e >>= 1, a = mulm(a, a, p))
    if (e & 1)
      r = mulm(r, a, p);
  return r;
}
bool prime(u64 n) {
  for (u64 q : {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}) {
    if (n % q == 0)
      return n == q;
  }
  u64 d = n - 1;
  int s = 0;
  while (!(d & 1)) {
    d >>= 1;
    s++;
  }
  for (u64 a : {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}) {
    u64 x = powm(a, d, n);
    if (x == 1 || x == n - 1)
      continue;
    bool c = true;
    for (int i = 1; i < s && c; i++) {
      x = mulm(x, x, n);
      if (x == n - 1)
        c = false;
    }
    if (c)
      return false;
  }
  return true;
} // deterministic below 3.3e24
static inline u64 shp(u64 w, u64 p) { return (u64)(((U)w << 64) / p); }
static inline u64 mS(u64 x, u64 w, u64 ws, u64 p) {
  u64 q = ((U)ws * x) >> 64;
  u64 r = w * x - q * p;
  return r >= p ? r - p : r;
}
static inline u64 ad(u64 a, u64 b, u64 p) {
  u64 r = a + b;
  return r >= p ? r - p : r;
}
static inline u64 sb(u64 a, u64 b, u64 p) { return a >= b ? a - b : a + p - b; }
struct Mont {
  u64 p, ni, r2;
  Mont(u64 q = 3) : p(q) {
    u64 x = q;
    for (int i = 0; i < 6; i++)
      x *= 2 - q * x;
    ni = -x;
    u64 r = (U)(((U)1 << 64) % q);
    r2 = mulm(r, r, q);
  }
  inline u64 mul(u64 a, u64 b) const {
    U t = (U)a * b;
    u64 m = (u64)t * ni;
    u64 r = (t + (U)m * p) >> 64;
    return r >= p ? r - p : r;
  }
};
struct Plan {
  int n;
  u64 p;
  vector<int> f;
  struct L {
    int len, r;
    vector<u64> t1, s1, t2, s2, i1, j1, i2, j2;
  };
  vector<L> lv;
  u64 om, oms;
  Plan() {}
  Plan(int n_, u64 p_) : n(n_), p(p_) {
    int m = n;
    while (m % 3 == 0) {
      f.push_back(3);
      m /= 3;
    }
    while (m % 2 == 0) {
      f.push_back(2);
      m /= 2;
    }
    if (m != 1)
      DIE("size %d", n);
    u64 w = 0;
    for (u64 g = 2;; g++) {
      w = powm(g, (p - 1) / n, p);
      bool ok = true;
      if (n % 2 == 0 && powm(w, n / 2, p) == 1)
        ok = false;
      if (n % 3 == 0 && powm(w, n / 3, p) == 1)
        ok = false;
      if (ok)
        break;
    }
    om = n % 3 == 0 ? powm(w, n / 3, p) : 0;
    oms = shp(om, p);
    int len = n;
    u64 wl = w;
    for (int r : f) {
      L l;
      l.len = len;
      l.r = r;
      int h = len / r;
      u64 wi = powm(wl, p - 2, p), a = 1, b = 1;
      for (int j = 0; j < h; j++) {
        u64 a2 = mulm(a, a, p), b2 = mulm(b, b, p);
        l.t1.push_back(a);
        l.s1.push_back(shp(a, p));
        l.t2.push_back(a2);
        l.s2.push_back(shp(a2, p));
        l.i1.push_back(b);
        l.j1.push_back(shp(b, p));
        l.i2.push_back(b2);
        l.j2.push_back(shp(b2, p));
        a = mulm(a, wl, p);
        b = mulm(b, wi, p);
      }
      lv.push_back(l);
      len = h;
      wl = powm(wl, r, p);
    }
  }
  void fwd(u64 *a, size_t st, int cnt) const {
    const u64 p = this->p;
    for (auto &l : lv) {
      int h = l.len / l.r;
      for (int b = 0; b < n; b += l.len)
        for (int j = 0; j < h; j++) {
          u64 *x = a + (b + j) * st, *y = x + h * st, *z = y + h * st;
          u64 t = l.t1[j], s = l.s1[j], t2 = l.t2[j], s2 = l.s2[j];
          if (l.r == 2)
            for (int c = 0; c < cnt; c++) {
              u64 u = x[c], v = y[c];
              x[c] = ad(u, v, p);
              y[c] = mS(sb(u, v, p), t, s, p);
            }
          else
            for (int c = 0; c < cnt; c++) {
              u64 u = x[c], v = y[c], w = z[c], q = mS(sb(v, w, p), om, oms, p);
              x[c] = ad(ad(u, v, p), w, p);
              y[c] = mS(ad(sb(u, w, p), q, p), t, s, p);
              z[c] = mS(sb(sb(u, v, p), q, p), t2, s2, p);
            }
        }
    }
  }
  void inv(u64 *a, size_t st, int cnt) const {
    const u64 p = this->p;
    for (int k = (int)lv.size() - 1; k >= 0; k--) {
      auto &l = lv[k];
      int h = l.len / l.r;
      for (int b = 0; b < n; b += l.len)
        for (int j = 0; j < h; j++) {
          u64 *x = a + (b + j) * st, *y = x + h * st, *z = y + h * st;
          u64 t = l.i1[j], s = l.j1[j], t2 = l.i2[j], s2 = l.j2[j];
          if (l.r == 2)
            for (int c = 0; c < cnt; c++) {
              u64 u = x[c], v = mS(y[c], t, s, p);
              x[c] = ad(u, v, p);
              y[c] = sb(u, v, p);
            }
          else
            for (int c = 0; c < cnt; c++) {
              u64 u = x[c], v = mS(y[c], t, s, p), w = mS(z[c], t2, s2, p), q = mS(sb(v, w, p), om, oms, p);
              x[c] = ad(ad(u, v, p), w, p);
              y[c] = sb(sb(u, v, p), q, p);
              z[c] = ad(sb(u, w, p), q, p);
            }
        }
    }
  }
};
int good(int n) {
  for (;; n++) {
    int m = n;
    while (m % 2 == 0)
      m /= 2;
    while (m % 3 == 0)
      m /= 3;
    if (m == 1)
      return n;
  }
}
struct Box {
  int K, U, P;
  bool operator==(const Box &o) const { return K == o.K && U == o.U && P == o.P; }
  size_t n() const { return (size_t)(2 * K + 1) * (2 * U + 1) * (2 * P + 1); }
  size_t at(int k, int u, int p) const { return ((size_t)(k + K) * (2 * U + 1) + (u + U)) * (2 * P + 1) + (p + P); }
};
static inline double dab(I x) { return fabs((double)x); }
struct F {
  Box M;
  vector<I> a;
  double r = 0, l = -1;
  double l1() {
    if (l < 0) {
      double s = 0;
      for (I x : a)
        s += dab(x);
      l = ldexp(s * (1 + 1e-9), -ES);
    }
    return l;
  }
  double tot() { return (l1() + r) * INF; }
}; // value = 2^-ES sum a e_k + (l1 radius r)
F conj(const F &f) {
  F g;
  g.M = f.M;
  g.r = f.r;
  g.a.resize(f.a.size());
  size_t n = f.a.size();
  for (size_t i = 0; i < n; i++)
    g.a[i] = f.a[n - 1 - i];
  return g;
}
// ---------------- products
struct Grid {
  int N1, N2, N3;
  Box M;
  Plan p1, p2, p3;
  Mont mo;
  u64 p;
  vector<u64> tmp;
  void init(Box m, u64 q) {
    M = m;
    p = q;
    N1 = good(4 * m.K + 1);
    N2 = good(4 * m.U + 1);
    N3 = good(4 * m.P + 1);
    p1 = Plan(N1, q);
    p2 = Plan(N2, q);
    p3 = Plan(N3, q);
    mo = Mont(q);
    tmp.resize((size_t)N2 * N3);
  }
  size_t n() const { return (size_t)N1 * N2 * N3; }
  void ax3(u64 *s, bool f) {
    for (int b = 0; b < N2; b++)
      for (int c = 0; c < N3; c++)
        tmp[(size_t)c * N2 + b] = s[(size_t)b * N3 + c];
    if (f)
      p3.fwd(tmp.data(), N2, N2);
    else
      p3.inv(tmp.data(), N2, N2);
    for (int b = 0; b < N2; b++)
      for (int c = 0; c < N3; c++)
        s[(size_t)b * N3 + c] = tmp[(size_t)c * N2 + b];
  }
  void hat(const F &f, vector<u64> &h) {
    h.assign(n(), 0);
    const int c3 = 2 * M.P + 1, c2 = 2 * M.U + 1;
    size_t q = 0, S = (size_t)N2 * N3;
    for (int a = 0; a <= 2 * M.K; a++)
      for (int b = 0; b < c2; b++)
        for (int c = 0; c < c3; c++) {
          I x = f.a[q++];
          if (x) {
            I y = x % (I)p;
            if (y < 0)
              y += p;
            h[a * S + (size_t)b * N3 + c] = (u64)y;
          }
        }
    for (int b = 0; b < c2; b++)
      p1.fwd(h.data() + (size_t)b * N3, S, c3);
    for (int a = 0; a < N1; a++) {
      p2.fwd(h.data() + a * S, N3, c3);
      ax3(h.data() + a * S, true);
    }
  }
  void back(vector<u64> &h) {
    size_t S = (size_t)N2 * N3;
    const int c3 = 4 * M.P + 1, c2 = 4 * M.U + 1;
    for (int a = 0; a < N1; a++) {
      ax3(h.data() + a * S, false);
      p2.inv(h.data() + a * S, N3, c3);
    }
    for (int b = 0; b < c2; b++)
      p1.inv(h.data() + (size_t)b * N3, S, c3);
    u64 ni = powm(mulm(mulm(N1, N2, p), N3, p), p - 2, p);
    u64 R = (u64)(((U)1 << 64) % p);
    u64 w = mulm(ni, R, p), ws = shp(w, p);
    for (u64 &x : h)
      x = mS(x, w, ws, p);
  } // undoes the Montgomery factor of the pointwise product
};
struct Term {
  int c;
  F *f, *g;
};
struct Out {
  vector<Term> t;
  F *o;
};
struct Big {
  u64 w[5];
};
static double PRODP;
static u64 inv_[4][4];
static Big HALF, FULL;
static inline void bmuladd(Big &x, u64 m, u64 a) {
  U c = a;
  for (int i = 0; i < 5; i++) {
    c += (U)x.w[i] * m;
    x.w[i] = (u64)c;
    c >>= 64;
  }
}
static inline bool bgt(const Big &a, const Big &b) {
  for (int i = 4; i >= 0; i--)
    if (a.w[i] != b.w[i])
      return a.w[i] > b.w[i];
  return false;
}
void setprimes() {
  u64 q = (1ull << 12) * 729, c = (1ull << 62) / q;
  for (int i = 0; i < NP;) {
    c--;
    if (prime(c * q + 1))
      PR[i++] = c * q + 1;
  }
  for (int i = 0; i < NP; i++)
    for (int j = 0; j < i; j++)
      inv_[j][i] = powm(PR[j] % PR[i], PR[i] - 2, PR[i]);
  Big x = {{1, 0, 0, 0, 0}};
  for (int i = 0; i < NP; i++)
    bmuladd(x, PR[i], 0);
  FULL = x;
  for (int i = 0; i < 5; i++)
    HALF.w[i] = (x.w[i] >> 1) | (i < 4 ? x.w[i + 1] << 63 : 0);
  PRODP = 1;
  for (int i = 0; i < NP; i++)
    PRODP *= (double)PR[i];
}
static size_t NPROD = 0, NTRANS = 0;
void mulsum(vector<Out> &outs, Box M) { // every out = sum c f g, cut to M; f,g on the box M
  Grid G[4];
  for (int i = 0; i < NP; i++)
    G[i].init(M, PR[i]);
  size_t N = G[0].n();
  static const double TG = getenv("TRANSFORM_GB") ? atof(getenv("TRANSFORM_GB")) : MAXGB - 0.45;
  double budget = TG * 1e9 / 8 / N;
  size_t i0 = 0;
  while (i0 < outs.size()) { // batch
    size_t i1 = i0;
    std::map<F *, int> need;
    while (i1 < outs.size()) {
      auto nd = need;
      for (auto &t : outs[i1].t) {
        nd[t.f] = 1;
        nd[t.g] = 1;
      }
      if (i1 > i0 && (double)nd.size() + NP * (i1 - i0 + 1) + 1 > budget)
        break;
      need = nd;
      i1++;
    }
    bool keep = (double)need.size() + NP * (i1 - i0) + 1 <= budget; // otherwise transforms are redone term by term
    vector<vector<vector<u64>>> res(i1 - i0, vector<vector<u64>>(NP));
    for (int k = 0; k < NP; k++) {
      std::map<F *, vector<u64>> H;
      auto get = [&](F *f) -> vector<u64> & {
        auto it = H.find(f);
        if (it == H.end()) {
          it = H.emplace(f, vector<u64>()).first;
          G[k].hat(*f, it->second);
          NTRANS++;
        }
        return it->second;
      };
      for (size_t i = i0; i < i1; i++) {
        auto &acc = res[i - i0][k];
        acc.assign(N, 0);
        const u64 p = PR[k];
        const Mont mo = G[k].mo;
        for (auto &t : outs[i].t) {
          auto &a = get(t.f);
          auto &b = get(t.g);
          u64 *x = acc.data();
          const u64 *y = a.data(), *z = b.data();
          int c = abs(t.c);
          bool ng = t.c < 0;
          if (c != 1 && c != 2)
            DIE("coefficient");
          for (size_t q = 0; q < N; q++) {
            u64 v = mo.mul(y[q], z[q]);
            if (c == 2)
              v = ad(v, v, p);
            x[q] = ng ? sb(x[q], v, p) : ad(x[q], v, p);
          }
          NPROD++;
          if (!keep)
            H.clear();
        }
        G[k].back(acc);
        NTRANS++;
      }
    }
    for (size_t i = i0; i < i1; i++) {
      F &o = *outs[i].o;
      auto &R = res[i - i0];
      double r = 0, bd = 0;
      for (auto &t : outs[i].t) {
        if (!(t.f->M == M) || !(t.g->M == M))
          DIE("box");
        double a = t.f->l1(), b = t.g->l1();
        bd += abs(t.c) * a * b;
        r += abs(t.c) * (a * t.g->r + b * t.f->r + t.f->r * t.g->r);
      }
      if (!(bd * INF * ldexp(1., 2 * ES) < .49 * PRODP))
        DIE("size of the product: |f||g| %.3g", bd);
      vector<I> a(M.n());
      double tail = 0;
      const int A = 4 * M.K + 1, B = 4 * M.U + 1, C = 4 * M.P + 1;
      size_t S = (size_t)G[0].N2 * G[0].N3;
      for (int x = 0; x < A; x++)
        for (int y = 0; y < B; y++) {
          bool in2 = abs(x - 2 * M.K) <= M.K && abs(y - 2 * M.U) <= M.U;
          for (int z = 0; z < C; z++) {
            size_t q = x * S + (size_t)y * G[0].N3 + z;
            u64 v[4];
            v[0] = R[0][q];
            for (int k = 1; k < NP; k++) {
              u64 p = PR[k], w = R[k][q];
              for (int j = 0; j < k; j++)
                w = mulm(sb(w, v[j] % p, p), inv_[j][k], p);
              v[k] = w;
            }
            Big b = {{v[NP - 1], 0, 0, 0, 0}};
            for (int k = NP - 2; k >= 0; k--)
              bmuladd(b, PR[k], v[k]);
            bool neg = bgt(b, HALF);
            if (neg) {
              u64 br = 0;
              for (int i = 0; i < 5; i++) {
                U d = (U)FULL.w[i] - b.w[i] - br;
                b.w[i] = (u64)d;
                br = (d >> 64) ? 1 : 0;
              }
            }
            if (in2 && abs(z - 2 * M.P) <= M.P) {
              int s = ES / 64, t = ES % 64;
              u64 w[3];
              for (int i = 0; i < 3; i++) {
                u64 lo = s + i < 5 ? b.w[s + i] : 0, hi = s + i + 1 < 5 ? b.w[s + i + 1] : 0;
                w[i] = t ? (lo >> t) | (hi << (64 - t)) : lo;
              }
              if (w[2] || w[1] >> 62)
                DIE("overflow");
              I g = (I)(((U)w[1] << 64) | w[0]);
              a[M.at(x - 2 * M.K, y - 2 * M.U, z - 2 * M.P)] = neg ? -g : g;
            } else {
              double d = 0;
              for (int i = 4; i >= 0; i--)
                d = d * 18446744073709551616.0 + (double)b.w[i];
              tail += d;
            }
          }
        }
      o.M = M;
      o.a.swap(a);
      o.l = -1;
      o.r = (r + ldexp(tail * (1 + 1e-9), -2 * ES) + ldexp((double)M.n(), -ES)) * INF;
      for (int k = 0; k < NP; k++)
        vector<u64>().swap(R[k]);
    }
    i0 = i1;
  }
}
// ---------------- family file
struct Fam {
  const I *b;
  Box B[4];
  int nm[4];
  const I *th[4];
  const I *ar[4];
  I mu[2], m[2];
};
static Fam fa;
typedef std::array<int, 4> A4;
static vector<A4> mon[5];
static std::map<A4, int> idx[5];
void openfam(const char *fn) {
  int fd = open(fn, O_RDONLY);
  struct stat s;
  fstat(fd, &s);
  const I *b = (const I *)mmap(0, s.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
  if (b == MAP_FAILED)
    DIE("file");
  for (int d = 0; d < 4; d++) {
    fa.B[d] = {(int)b[0], (int)b[1], (int)b[2]};
    fa.nm[d] = (int)b[3];
    b += 4;
    for (int q = 0; q < fa.nm[d]; q++) {
      A4 a;
      for (int i = 0; i < 4; i++)
        a[i] = (int)*b++;
      idx[d][a] = mon[d].size();
      mon[d].push_back(a);
    }
  }
  for (int a = 0; a <= 4; a++)
    for (int c = 0; a + c <= 4; c++)
      for (int e = 0; a + c + e <= 4; e++) {
        A4 x = {a, c, e, 4 - a - c - e};
        idx[4][x] = mon[4].size();
        mon[4].push_back(x);
      }
  for (int d = 0; d < 4; d++) {
    fa.th[d] = b;
    b += 4 * fa.nm[d];
  }
  for (int j = 0; j < 2; j++)
    fa.mu[j] = *b++;
  for (int j = 0; j < 2; j++)
    fa.m[j] = *b++;
  for (int d = 0; d < 4; d++) {
    fa.ar[d] = b;
    b += fa.nm[d] * 4 * fa.B[d].n();
  }
  if ((size_t)((b - (const I *)0) - 0) == 0)
    DIE("x");
}
const I *coef(int d, int q, int c) { return fa.ar[d] + ((size_t)q * 4 + c) * fa.B[d].n(); }
static I msh(I a, I b, int s) {
  bool ng = (a < 0) != (b < 0);
  U x = a < 0 ? -(U)a : (U)a, y = b < 0 ? -(U)b : (U)b;
  u64 x0 = x, x1 = x >> 64, y0 = y, y1 = y >> 64;
  U l = (U)x0 * y0, m1 = (U)x0 * y1, m2 = (U)x1 * y0, h = (U)x1 * y1;
  U mid = (l >> 64) + (u64)m1 + (u64)m2;
  U lo = (U)(u64)l | (mid << 64);
  U hi = h + (m1 >> 64) + (m2 >> 64) + (mid >> 64);
  // (hi,lo) >> s , s<128
  if (s > 0 && (hi >> (s - 1)))
    DIE("msh overflow");
  U r = s ? (lo >> s) | (s < 128 ? hi << (128 - s) : 0) : lo;
  return ng ? -(I)r : (I)r;
} // truncation: error < 1 unit
template <class Fn> void each(Box B, Fn fn) {
  size_t q = 0;
  for (int k = -B.K; k <= B.K; k++)
    for (int u = -B.U; u <= B.U; u++)
      for (int p = -B.P; p <= B.P; p++)
        fn(q++, k, u, p);
}
inline bool in(Box M, int k, int u, int p) { return abs(k) <= M.K && abs(u) <= M.U && abs(p) <= M.P; }
F load(Box B, const I *c, Box M, I w = 0) { // family coefficients at 2^-120, times the number w 2^-120 if w!=0, cut to M, at 2^-ES
  F f;
  f.M = M;
  f.a.assign(M.n(), 0);
  double t = 0;
  size_t n = 0;
  each(B, [&](size_t q, int k, int u, int p) {
    I v = c[q];
    if (!v)
      return;
    if (w) {
      v = msh(v, w, 120);
      n++;
    }
    if (in(M, k, u, p)) {
      I s = v >> (120 - ES);
      f.a[M.at(k, u, p)] = s;
      n++;
    } else
      t += dab(v);
  });
  f.r = (ldexp(t * (1 + 1e-9), -120) + ldexp((double)n, -ES)) * INF;
  return f;
}
F combo(const F &a, const F &b, int s) {
  F o = a;
  o.l = -1;
  for (size_t i = 0; i < o.a.size(); i++)
    o.a[i] += s * b.a[i];
  o.r = (a.r + b.r) * INF;
  return o;
}
struct Acc {
  Box M;
  vector<I> a;
  double r = 0;
  Acc(Box m) : M(m), a(m.n(), 0) {}
  void theta(const I *th, Box B, const I *c, int sg) {
    double t = 0;
    size_t n = 0;
    each(B, [&](size_t q, int k, int u, int p) {
      I v = c[q];
      if (!v)
        return;
      I w = th[0] * k + th[1] * u + th[2] * p + th[3];
      I y = msh(w, v, 112);
      n++;
      if (in(M, k, u, p))
        a[M.at(k, u, p)] += sg * y;
      else
        t += dab(y);
    });
    r += ldexp(t * (1 + 1e-9) + n, -120) * INF;
  }
  void addc(Box B, const I *c, I w) {
    double t = 0;
    size_t n = 0;
    each(B, [&](size_t q, int k, int u, int p) {
      I v = c[q];
      if (!v)
        return;
      if (w) {
        v = msh(v, w, 120);
        n++;
      }
      if (in(M, k, u, p))
        a[M.at(k, u, p)] += v;
      else
        t += dab(v);
    });
    r += ldexp(t * (1 + 1e-9) + n, -120) * INF;
  }
  void addF(const F &f, I w, int sg) {
    for (size_t i = 0; i < a.size(); i++) {
      I v = f.a[i];
      if (!v)
        continue;
      if (dab(v) * ldexp(1., 120 - ES) > 1e37)
        DIE("addF");
      v <<= (120 - ES);
      if (w)
        v = msh(v, w, 120);
      a[i] += sg * v;
    }
    r += (f.r * (w ? ldexp(dab(w), -120) : 1) + ldexp((double)a.size(), -120)) * INF;
  }
  double tot() {
    double s = 0;
    for (I x : a) {
      double d = dab(x);
      if (d > 1e38)
        DIE("acc");
      s += d;
    }
    return (ldexp(s * (1 + 1e-9), -120) + r) * INF;
  }
  F toF() {
    F f;
    f.M = M;
    f.a.resize(a.size());
    for (size_t i = 0; i < a.size(); i++)
      f.a[i] = a[i] >> (120 - ES);
    f.r = (r + ldexp((double)a.size(), -ES)) * INF;
    return f;
  }
};
// ---------------- floating-point start for x/|x|^3
typedef std::complex<double> cd;
F start(F &x, Box M) {
  int G[3] = {good(2 * M.K + 24), good(2 * M.U + 16), good(2 * M.P + 12)}, m[3] = {M.K, M.U, M.P};
  vector<vector<cd>> E(3);
  for (int d = 0; d < 3; d++) {
    E[d].resize(G[d]);
    for (int j = 0; j < G[d]; j++)
      E[d][j] = std::polar(1., 2 * M_PI * j / G[d]);
  }
  int a = 2 * m[0] + 1, b = 2 * m[1] + 1, c = 2 * m[2] + 1;
  auto e = [&](int d, long j, long k, int s) {
    long q = (s * j * k) % G[d];
    if (q < 0)
      q += G[d];
    return E[d][q];
  };
  vector<double> X(x.a.size());
  for (size_t i = 0; i < X.size(); i++)
    X[i] = ldexp((double)x.a[i], -ES);
  vector<cd> O((size_t)a * b * c);
  vector<cd> s1((size_t)b * c), s2((size_t)G[1] * c), s3((size_t)G[1] * G[2]);
  vector<cd> acc((size_t)a * b * c);
  for (int g = 0; g < G[0]; g++) {
    std::fill(s1.begin(), s1.end(), 0);
    for (int k = 0; k < a; k++) {
      cd w = e(0, g, k - m[0], 1);
      double wr = w.real(), wi = w.imag();
      const double *p = &X[(size_t)k * b * c];
      double *q = (double *)s1.data();
      for (int i = 0; i < b * c; i++) {
        q[2 * i] += wr * p[i];
        q[2 * i + 1] += wi * p[i];
      }
    }
    for (int h = 0; h < G[1]; h++)
      for (int r = 0; r < c; r++) {
        cd t = 0;
        for (int u = 0; u < b; u++)
          t += s1[(size_t)u * c + r] * e(1, h, u - m[1], 1);
        s2[(size_t)h * c + r] = t;
      }
    for (int h = 0; h < G[1]; h++)
      for (int l = 0; l < G[2]; l++) {
        cd t = 0;
        for (int r = 0; r < c; r++)
          t += s2[(size_t)h * c + r] * e(2, l, r - m[2], 1);
        double q = std::abs(t);
        s3[(size_t)h * G[2] + l] = t / (q * q * q);
      }
    for (int h = 0; h < G[1]; h++)
      for (int r = 0; r < c; r++) {
        cd t = 0;
        for (int l = 0; l < G[2]; l++)
          t += s3[(size_t)h * G[2] + l] * e(2, l, r - m[2], -1);
        s2[(size_t)h * c + r] = t;
      }
    for (int u = 0; u < b; u++)
      for (int r = 0; r < c; r++) {
        cd t = 0;
        for (int h = 0; h < G[1]; h++)
          t += s2[(size_t)h * c + r] * e(1, h, u - m[1], -1);
        s1[(size_t)u * c + r] = t;
      }
    for (int k = 0; k < a; k++) {
      cd w = e(0, g, k - m[0], -1);
      cd *q = &acc[(size_t)k * b * c];
      for (int i = 0; i < b * c; i++)
        q[i] += s1[i] * w;
    }
  }
  double nn = (double)G[0] * G[1] * G[2];
  F f;
  f.M = M;
  f.a.resize(X.size());
  for (size_t i = 0; i < X.size(); i++) {
    double z = acc[i].real() / nn;
    f.a[i] = fabs(z) < 3e-17 ? (I)0 : (I)ldexp(z, ES);
  }
  each(M, [&](size_t q, int k, int u, int p) {
    if (abs(k) > M.K - M.K / 8 || abs(u) > M.U - M.U / 8 || abs(p) > M.P - M.P / 8)
      f.a[q] = 0;
  });
  return f;
} // noise is dropped: a wrong coefficient at the edge of the box could not be corrected by the Newton steps
// small polynomials in I with nonnegative coefficients: map monomial -> double, degree <= n
typedef std::map<A4, double> Pol;
int deg(const A4 &a) { return a[0] + a[1] + a[2] + a[3]; }
Pol pmul(const Pol &a, const Pol &b, int n) {
  Pol c;
  for (auto &x : a)
    for (auto &y : b) {
      A4 e;
      for (int i = 0; i < 4; i++)
        e[i] = x.first[i] + y.first[i];
      if (deg(e) <= n) {
        double &z = c[e];
        z = (z + x.second * y.second * INF) * INF;
      }
    }
  return c;
}
void force(int n, Box M, vector<vector<F>> &X, vector<vector<F>> &W, vector<vector<double>> &err, double &rinv, double &eta) {
  int nx = min(n, 3);
  vector<vector<F>> Xc(nx + 1), s(n + 1), v(n + 1), q(n + 1), h(n + 1);
  W.assign(n + 1, {});
  for (int d = 0; d <= nx; d++)
    for (auto &f : X[d])
      Xc[d].push_back(conj(f));
  for (int d = 0; d <= n; d++) {
    size_t c = mon[d].size();
    s[d].resize(c);
    v[d].resize(c);
    q[d].resize(c);
    h[d].resize(c);
    W[d].resize(c);
  }
  auto run = [&](vector<vector<F>> &o, int d, vector<vector<F>> &a, vector<vector<F>> &b, bool sym, int amax) {
    vector<Out> L;
    for (size_t i = 0; i < mon[d].size(); i++) {
      Out u;
      u.o = &o[d][i];
      for (int e = 0; e <= min(d, amax); e++) {
        if (d - e >= (int)b.size())
          continue;
        for (size_t j = 0; j < mon[e].size(); j++) {
          A4 r;
          bool ok = true;
          for (int l = 0; l < 4; l++) {
            r[l] = mon[d][i][l] - mon[e][j][l];
            if (r[l] < 0)
              ok = false;
          }
          if (!ok)
            continue;
          int k = idx[d - e][r];
          if (a[e][j].a.empty() || b[d - e][k].a.empty())
            continue;
          if (sym) {
            if (std::make_pair(e, (int)j) > std::make_pair(d - e, k))
              continue;
            u.t.push_back({e == d - e && (int)j == k ? 1 : 2, &a[e][j], &b[d - e][k]});
          } else
            u.t.push_back({1, &a[e][j], &b[d - e][k]});
        }
      }
      L.push_back(u);
    }
    mulsum(L, M);
  };
  auto chain = [&](int d) {
    run(v, d, W, Xc, false, d);
    run(q, d, v, v, true, d);
    run(h, d, q, s, false, d);
    if (d == 0) {
      h[0][0].a[M.at(0, 0, 0)] -= (I)1 << ES;
      h[0][0].l = -1;
    }
  };
  for (int d = 0; d <= n; d++)
    run(s, d, X, Xc, false, nx);
  auto corr = [&](int d) {
    vector<Out> L;
    vector<F> t(mon[d].size());
    for (size_t i = 0; i < t.size(); i++)
      L.push_back({{{1, &W[0][0], &h[d][i]}}, &t[i]});
    mulsum(L, M);
    for (size_t i = 0; i < t.size(); i++) {
      F &w = W[d][i];
      if (w.a.empty()) {
        w.M = M;
        w.a.assign(M.n(), 0);
      }
      for (size_t j = 0; j < w.a.size(); j++)
        w.a[j] -= t[i].a[j] / 2;
      w.r = 0;
      w.l = -1;
    }
  };
  W[0][0] = start(X[0][0], M);
  chain(0);
  double e0 = h[0][0].tot();
  corr(0);
  chain(0);
  double e1 = h[0][0].tot();
  printf("  start |h_0| %.2e, after one Newton step %.2e\n", e0, e1);
  if (NP == 4) {
    corr(0);
    chain(0);
    printf("  after two %.2e\n", h[0][0].tot());
  }
  for (int d = 1; d <= n; d++) {
    chain(d);
    corr(d);
    chain(d);
    double m = 0;
    for (auto &f : h[d])
      m = max(m, f.tot());
    printf("  degree %d |h| <= %.2e\n", d, m);
    tick("force");
  }
  I sx = 0, sw = 0;
  for (I y : X[0][0].a)
    sx += y;
  for (I y : W[0][0].a)
    sw += y;
  if (!((sx > 0 && sw > 0) || (sx < 0 && sw < 0)))
    DIE("wrong branch");
  if (!(fabs((double)sx) > ldexp(X[0][0].r + 1e-30, ES)))
    DIE("sign of x(0)");
  double h0 = h[0][0].tot();
  if (!(h0 < .4))
    DIE("|h_0| = %.3g", h0);
  eta = h0;
  Pol H, Wm;
  for (int d = 0; d <= n; d++)
    for (size_t i = 0; i < mon[d].size(); i++) {
      if (d)
        H[mon[d][i]] = h[d][i].tot() / (1 - h0) * INF;
      Wm[mon[d][i]] = W[d][i].tot();
    }
  // (1-h0-H')^(-1/2)-1 = (1-h0)^(-1/2)(1-y)^(-1/2)-1 , y=H'/(1-h0); (1-x)^(-1/2)-1<=x/2+x^2 for 0<=x<=.5
  double c0 = (h0 / 2 + h0 * h0) * INF;
  Pol S, y = H;
  double co[5] = {1, .5, .375, .3125, .2734375};
  S[{0, 0, 0, 0}] = c0;
  for (int k = 1; k <= n; k++) {
    for (auto &z : y) {
      double &g = S[z.first];
      g = (g + co[k] * (1 + c0) * z.second * INF) * INF;
    }
    y = pmul(y, H, n);
  }
  Pol G = pmul(Wm, S, n);
  err.assign(n + 1, {});
  for (int d = 0; d <= n; d++)
    for (auto &a : mon[d])
      err[d].push_back(G[a] * INF);
  rinv = v[0][0].tot() * (1 + c0) * INF;
} // 1/|x| = |g x~| = |v|(1+h)^(-1/2)
double symn(F &P, int sg) {
  double s = 0;
  size_t n = P.a.size();
  for (size_t i = 0; i < n; i++)
    s += dab(P.a[i] + sg * P.a[n - 1 - i]);
  return (ldexp(s * (1 + 1e-9), -ES) / 2 + P.r) * INF;
}
int main(int c, char **v) {
  int n = atoi(v[2]);
  Box M;
  sscanf(v[3], "%d,%d,%d", &M.K, &M.U, &M.P);
  NP = atoi(v[4]);
  ES = atoi(v[5]);
  MAXGB = atof(v[6]);
  openfam(v[1]);
  setprimes();
  printf("START degree %d box %d,%d,%d primes %d scale 2^-%d\n", n, M.K, M.U, M.P, NP, ES);
  int nx = min(n, 3);
  vector<vector<F>> X1(nx + 1), X2(nx + 1), X3(nx + 1);
  for (int d = 0; d <= nx; d++)
    for (int i = 0; i < fa.nm[d]; i++) {
      X1[d].push_back(load(fa.B[d], coef(d, i, 0), M));
      X2[d].push_back(load(fa.B[d], coef(d, i, 1), M));
    }
  vector<vector<F>> G[3];
  double ge[3][40], ri[3], et[3];
  vector<vector<double>> er;
  size_t nn = mon[n].size();
  for (int w = 0; w < 3; w++) {
    if (w == 2) {
      for (int d = 0; d <= nx; d++)
        for (int i = 0; i < fa.nm[d]; i++)
          X3[d].push_back(combo(X1[d][i], X2[d][i], -1));
      vector<vector<F>>().swap(X1);
      vector<vector<F>>().swap(X2);
    }
    auto &X = w == 0 ? X1 : w == 1 ? X2 : X3;
    vector<vector<F>> W;
    force(n, M, X, W, er, ri[w], et[w]);
    for (size_t i = 0; i < nn; i++)
      ge[w][i] = er[n][i];
    G[w].push_back(W[n]);
    printf("force %d: eta %.3e, error of degree %d at most %.3e, 1/|x| <= %.6f\n", w, et[w], n, *std::max_element(ge[w], ge[w] + nn), ri[w]);
    tick("body done");
  }
  vector<vector<F>>().swap(X3);
  if (n == 0)
    printf("RINV %a %a %a\n", ri[0], ri[1], ri[2]);
  vector<F> E[4];
  double top[4] = {0, 0, 0, 0};
  for (size_t i = 0; i < nn; i++) {
    double e[4];
    for (int q = 0; q < 4; q++) {
      Acc A(M);
      int j = q % 2;
      if (q < 2) {
        if (n < 4) {
          A.addc(fa.B[n], coef(n, i, 2 + j), 0);
          A.addc(fa.B[n], coef(n, i, 2), fa.mu[0]);
          A.addc(fa.B[n], coef(n, i, 3), fa.mu[1]);
        }
      } else {
        F &a = G[j][0][i];
        a.r = (a.r + ge[j][i]) * INF;
        A.addF(a, 0, -1);
        if (j == 1)
          a.r = 0;
        F &b = G[2][0][i];
        double r0 = b.r;
        b.r = (b.r + ge[2][i]) * INF;
        A.addF(b, fa.mu[1 - j], j == 0 ? -1 : 1);
        b.r = r0;
      }
      for (int d = 0; d <= min(n, 3); d++) {
        if (n - d > 3)
          continue;
        for (int t = 0; t < fa.nm[d]; t++) {
          A4 r;
          bool ok = true;
          for (int l = 0; l < 4; l++) {
            r[l] = mon[n][i][l] - mon[d][t][l];
            if (r[l] < 0)
              ok = false;
          }
          if (!ok)
            continue;
          int b = idx[n - d][r];
          A.theta(fa.th[d] + 4 * t, fa.B[n - d], coef(n - d, b, q), q < 2 ? -1 : 1);
        }
      }
      e[q] = A.tot();
      top[q] = max(top[q], e[q]);
      if (n == 4)
        E[q].push_back(A.toF());
    }
    printf("E %d %d %d %d %d %a %a %a %a\n", n, mon[n][i][0], mon[n][i][1], mon[n][i][2], mon[n][i][3], e[0], e[1], e[2], e[3]);
  }
  double un = ldexp(1., 15 * n);
  printf("DEFECT degree %d, unscaled, components x1 x2 u1 u2: %.4e %.4e %.4e %.4e | products %zu transforms %zu\n", n, top[0] * un, top[1] * un,
         top[2] * un, top[3] * un, NPROD, NTRANS);
  tick("defect");
  if (n < 4) {
    printf("RESULT degree %d done\n", n);
    return 0;
  }
  // C4 and C6. L_l: x part k_l x_j (l=4: x_j), u part k_l U_j, multiplied by m_j; ~ = coefficients reversed
  auto Lf = [&](int l, int comp, Box Q, bool mass) {
    Box B = fa.B[0];
    vector<I> t(B.n());
    const I *p = coef(0, 0, comp);
    each(B, [&](size_t q, int k, int u, int r) {
      int f = l == 0 ? k : l == 1 ? u : l == 2 ? r : 1;
      t[q] = p[q] * f;
    });
    return load(B, t.data(), Q, mass ? fa.m[comp % 2] : 0);
  };
  {
    vector<F> P(4 * nn), S(16);
    for (int l = 0; l < 4; l++)
      for (int q = 0; q < 4; q++)
        S[4 * l + q] = conj(Lf(l, q, M, true));
    for (auto &f : E[2])
      if (f.M.K != M.K)
        DIE("box");
    vector<Out> L;
    for (int l = 0; l < 4; l++)
      for (size_t i = 0; i < nn; i++)
        L.push_back(
            {{{-1, &S[4 * l], &E[2][i]}, {-1, &S[4 * l + 1], &E[3][i]}, {1, &S[4 * l + 2], &E[0][i]}, {1, &S[4 * l + 3], &E[1][i]}}, &P[l * nn + i]});
    mulsum(L, M);
    double u4 = ldexp(1., 60);
    printf("C4 rows (largest monomial, unscaled):");
    for (int l = 0; l < 4; l++) {
      double m = 0;
      for (size_t i = 0; i < nn; i++)
        m = max(m, symn(P[l * nn + i], -1));
      printf(" %.4e", m * u4);
    }
    printf("\n");
    for (int l = 0; l < 4; l++)
      for (size_t i = 0; i < nn; i++)
        printf("C4 %d %d %d %d %d %a\n", l, mon[4][i][0], mon[4][i][1], mon[4][i][2], mon[4][i][3], symn(P[l * nn + i], -1));
    tick("C4");
  }
  Box Q;
  sscanf(v[7], "%d,%d,%d", &Q.K, &Q.U, &Q.P);
  vector<F> Lm(16), Lp(16), Np(16), Nm(16), F2(40);
  for (int l = 0; l < 4; l++)
    for (int q = 0; q < 4; q++) {
      Lm[4 * l + q] = conj(Lf(l, q, Q, true));
      Lp[4 * l + q] = Lf(l, q, Q, false);
      A4 a = {0, 0, 0, 0};
      a[l] = 1;
      const I *p = coef(1, idx[1][a], q);
      Np[4 * l + q] = load(fa.B[1], p, Q);
      Nm[4 * l + q] = conj(load(fa.B[1], p, Q, fa.m[q % 2]));
    }
  for (int i = 0; i < 10; i++)
    for (int q = 0; q < 4; q++)
      F2[4 * i + q] = load(fa.B[2], coef(2, i, q), Q);
  vector<F> R(16 * 3 + 40);
  vector<Out> L;
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 4; j++) {
      auto f = [&](vector<F> &a, vector<F> &b, F *o) {
        L.push_back(
            {{{1, &a[4 * i], &b[4 * j + 2]}, {1, &a[4 * i + 1], &b[4 * j + 3]}, {1, &a[4 * i + 2], &b[4 * j]}, {1, &a[4 * i + 3], &b[4 * j + 1]}},
             o});
      };
      f(Lm, Np, &R[4 * i + j]);
      f(Lm, Lp, &R[16 + 4 * i + j]);
      f(Nm, Np, &R[32 + 4 * i + j]);
    }
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 10; j++)
      L.push_back({{{1, &Lm[4 * i], &F2[4 * j + 2]},
                    {1, &Lm[4 * i + 1], &F2[4 * j + 3]},
                    {1, &Lm[4 * i + 2], &F2[4 * j]},
                    {1, &Lm[4 * i + 3], &F2[4 * j + 1]}},
                   &R[48 + 10 * i + j]});
  mulsum(L, Q);
  double t[4] = {0, 0, 0, 0};
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 4; j++) {
      F &a = R[4 * i + j];
      if (i == j) {
        a.a[Q.at(0, 0, 0)] -= (I)1 << (ES - 15);
        a.l = -1;
      }
      double x = symn(a, 1), y = i == j ? 0 : symn(R[16 + 4 * i + j], -1), z = i == j ? 0 : symn(R[32 + 4 * i + j], -1);
      t[0] = max(t[0], x);
      t[1] = max(t[1], y);
      t[2] = max(t[2], z);
      printf("LN %d %d %a\nLL %d %d %a\nNN %d %d %a\n", i, j, x, i, j, y, i, j, z);
    }
  for (int i = 0; i < 4; i++)
    for (int j = 0; j < 10; j++) {
      double x = symn(R[48 + 10 * i + j], 1);
      t[3] = max(t[3], x);
      printf("C2 %d %d %d %d %d %a\n", i, mon[2][j][0], mon[2][j][1], mon[2][j][2], mon[2][j][3], x);
    }
  printf("C6 unscaled: |L^T J N1-1| %.3e |L^T J L| %.3e |N1^T J N1| %.3e |L^T J Phi_2| %.3e\n", t[0] * 32768, t[1], t[2] * ldexp(1., 30),
         t[3] * ldexp(1., 30));
  tick("C6");
  // norms of the family itself, exact coefficients
  for (int d = 0; d < 4; d++)
    for (int i = 0; i < fa.nm[d]; i++) {
      A4 a = mon[d][i];
      for (int l = -1; l < 4; l++) {
        double s[5] = {0, 0, 0, 0, 0};
        Box B = fa.B[d];
        const I *p[4];
        for (int q = 0; q < 4; q++)
          p[q] = coef(d, i, q);
        each(B, [&](size_t q, int k, int u, int r) {
          double f = l == 0 ? abs(k) : l == 1 ? abs(u) : l == 2 ? abs(r) : 1;
          if (f == 0)
            return;
          for (int e = 0; e < 4; e++)
            s[e] += f * dab(p[e][q]);
          s[4] += f * dab(p[0][q] - p[1][q]);
        });
        printf("%s %d %d %d %d %d %d", l < 0 ? "PHI" : "DPHI", d, l, a[0], a[1], a[2], a[3]);
        for (int e = 0; e < 5; e++)
          printf(" %a", ldexp(s[e] * (1 + 1e-9), -120));
        printf("\n");
      }
    }
  printf("RESULT degree 4 done\n");
}
