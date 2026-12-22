// Verifier B (independent of verify_a.py): C++17, no libraries.  usage: verify_b cert.json [threads]
// lattice sum: brute force on a 16x16 torus; kernel: exact int64 on 2^n; positivity: total-spin blocks (path
// basis of the two-row representations of S_n, swaps from adjacent 2x2 rules), own Cholesky with the standard
// backward-error bound.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <map>
#include <set>
#include <string>
#include <fstream>
#include <sstream>
#include <algorithm>
#include <thread>
#include <cstdint>
using namespace std;
typedef long long ll;
typedef __int128 LL;
typedef vector<double> VD;
struct Term {
  vector<pair<int, int>> e;
  ll c;
};
vector<pair<int, int>> P;
vector<Term> T;
ll den, idc, rn, rd;
static void die(const char *s) {
  printf("VERIFY_B FAIL %s\n", s);
  exit(1);
}
static ll strnum(const string &s, const string &k) {
  size_t p = s.find("\"" + k + "\"");
  if (p == string::npos)
    die("key");
  p = s.find(':', p);
  p = s.find_first_of("-0123456789", p);
  return atoll(s.c_str() + p);
}
static void parse(const char *f) {
  ifstream in(f);
  stringstream ss;
  ss << in.rdbuf();
  string s = ss.str();
  den = strnum(s, "den");
  idc = strnum(s, "identity");
  size_t p = s.find("\"ratio\"");
  p = s.find(':', p);
  p = s.find('"', p) + 1;
  rn = atoll(s.c_str() + p);
  size_t q = s.find_first_of("/\"", p);
  rd = s[q] == '/' ? atoll(s.c_str() + q + 1) : 1;
  p = s.find("\"patch\"");
  p = s.find('[', p);
  size_t e = s.find("]]", p);
  {
    string t = s.substr(p, e - p);
    for (char &c : t)
      if (!isdigit(c) && c != '-')
        c = ' ';
    stringstream a(t);
    int x, y;
    while (a >> x >> y)
      P.push_back({x, y});
  }
  map<pair<int, int>, int> ix;
  for (int i = 0; i < (int)P.size(); i++)
    ix[P[i]] = i;
  p = s.find("\"terms\"");
  p = s.find('[', p) + 1;
  while (true) {
    p = s.find_first_of("[]", p);
    if (p == string::npos || s[p] == ']')
      break; // one term: [[[a,b,c,d],..],"k"]
    size_t a = s.find('"', p), b = s.find('"', a + 1);
    string t = s.substr(p, a - p);
    for (char &c : t)
      if (!isdigit(c) && c != '-')
        c = ' ';
    stringstream z(t);
    int x1, y1, x2, y2;
    Term m;
    set<int> us;
    while (z >> x1 >> y1 >> x2 >> y2) {
      if (!ix.count({x1, y1}) || !ix.count({x2, y2}))
        die("site");
      int i = ix[{x1, y1}], j = ix[{x2, y2}];
      if (i == j || us.count(i) || us.count(j))
        die("matching");
      us.insert(i);
      us.insert(j);
      m.e.push_back({min(i, j), max(i, j)});
    }
    m.c = atoll(s.c_str() + a + 1);
    T.push_back(m);
    p = s.find(']', b) + 1;
  }
  if ((int)ix.size() != (int)P.size())
    die("patch");
}
static pair<int, int> mate(int x, int y) {
  int a = ((x % 2) + 2) % 2, b = ((y % 2) + 2) % 2;
  if (a == b)
    return a ? make_pair(x - 1, y - 1) : make_pair(x + 1, y + 1);
  return a ? make_pair(x + 1, y - 1) : make_pair(x - 1, y + 1);
}
const int B = 16;
static int md(int a) { return ((a % B) + B) % B; }
static void lattice() { // all isometries of the torus that map dimers to dimers
  int R[8][4] = {{1, 0, 0, 1},  {0, -1, 1, 0}, {-1, 0, 0, -1}, {0, 1, -1, 0},
                 {1, 0, 0, -1}, {-1, 0, 0, 1}, {0, 1, 1, 0},   {0, -1, -1, 0}};
  ll ng = 0;
  map<vector<int>, LL> S;
  LL ids = 0;
  for (auto &r : R)
    for (int tx = 0; tx < B; tx++)
      for (int ty = 0; ty < B; ty++) {
        auto g = [&](int x, int y) {
          return make_pair(md(r[0] * x + r[1] * y + tx), md(r[2] * x + r[3] * y + ty));
        };
        bool ok = true;
        for (int x = 0; x < B && ok; x++)
          for (int y = 0; y < B; y++) {
            auto a = mate(x, y), b = g(x, y), c = g(a.first, a.second), d = mate(b.first, b.second);
            if (c != make_pair(md(d.first), md(d.second))) {
              ok = false;
              break;
            }
          }
        if (!ok)
          continue;
        ng++;
        ids += idc;
        for (auto &t : T) {
          vector<pair<int, int>> v;
          for (auto &e : t.e) {
            auto a = g(P[e.first].first, P[e.first].second), b = g(P[e.second].first, P[e.second].second);
            int i = a.first * B + a.second, j = b.first * B + b.second;
            v.push_back({min(i, j), max(i, j)});
          }
          sort(v.begin(), v.end());
          vector<int> k;
          for (auto &e : v) {
            k.push_back(e.first);
            k.push_back(e.second);
          }
          S[k] += t.c;
        }
      }
  if (ng != 8 * (B / 2) * (B / 2))
    die("group order");
  // subtract 4*den*rd*sum_p h_p : dimer 1/2 P + 1/2 ; four edges r(P/2-1/4)
  map<vector<int>, LL> W;
  for (int x = 0; x < B; x++)
    for (int y = 0; y < B; y++) {
      auto a = mate(x, y);
      int i = x * B + y, j = md(a.first) * B + md(a.second);
      W[{min(i, j), max(i, j)}] = (LL)2 * den * rd;
      int k = md(x + 1) * B + y, l = x * B + md(y + 1);
      W[{min(i, k), max(i, k)}] = (LL)2 * den * rn;
      W[{min(i, l), max(i, l)}] = (LL)2 * den * rn;
    }
  for (auto &k : S)
    if (!W.count(k.first) && k.second != 0)
      die("lattice sum: extra term");
  for (auto &k : W)
    if (S[k.first] * rd != k.second)
      die("lattice sum: Hamiltonian term");
  if (ids * rd != (LL)(B * B / 2) * den * (2 * rd - 4 * rn))
    die("identity");
  printf("lattice sum exact on %dx%d torus, group %lld, classes ok\n", B, B, ng);
}
vector<pair<int, int>> inner;
vector<int> order_;
static void kernel(int n) {
  map<pair<int, int>, int> ix;
  for (int i = 0; i < n; i++)
    ix[P[i]] = i;
  vector<char> us(n, 0);
  for (int i = 0; i < n; i++) {
    auto m = mate(P[i].first, P[i].second);
    if (ix.count(m) && ix[m] > i) {
      inner.push_back({i, ix[m]});
      us[i] = us[ix[m]] = 1;
    }
  }
  vector<int> out;
  for (int i = 0; i < n; i++)
    if (!us[i])
      out.push_back(i);
  int d = inner.size();
  vector<ll> v(1u << n, 0);
  vector<uint32_t> tc;
  for (uint32_t o = 0; o < (1u << out.size()); o++) {
    uint32_t b = 0;
    for (size_t i = 0; i < out.size(); i++)
      if (o >> i & 1)
        b |= 1u << out[i];
    tc.clear();
    for (uint32_t c = 0; c < (1u << d); c++) {
      uint32_t s = b;
      int sg = 1;
      for (int k = 0; k < d; k++) {
        if (c >> k & 1) {
          s |= 1u << inner[k].second;
          sg = -sg;
        } else
          s |= 1u << inner[k].first;
      }
      v[s] += sg * idc;
      tc.push_back(s);
      for (auto &t : T) {
        uint32_t q = s;
        for (auto &e : t.e) {
          uint32_t x = ((q >> e.first) ^ (q >> e.second)) & 1;
          q ^= (x << e.first) | (x << e.second);
        }
        v[q] += sg * t.c;
        tc.push_back(q);
      }
    }
    for (uint32_t s : tc)
      if (v[s])
        die("kernel");
  }
  for (auto &e : inner) {
    order_.push_back(e.first);
    order_.push_back(e.second);
  }
  for (int i : out)
    order_.push_back(i);
  printf("X annihilates singlets on %d inner dimers x anything on %zu outer spins: exact\n", d, out.size());
}
int NT = 4;
struct Rep {
  int n, f;
  vector<vector<int>> path;
  vector<vector<int>> to;
  vector<VD> dg, of; // s_k = diag dg + offdiag of to partner
  Rep(int n_, int ts) : n(n_) {
    vector<int> cur(1, 0);
    rec(cur, ts);
    f = path.size();
    map<vector<int>, int> id;
    for (int i = 0; i < f; i++)
      id[path[i]] = i;
    to.assign(n - 1, vector<int>(f));
    dg.assign(n - 1, VD(f));
    of = dg;
    for (int k = 0; k + 1 < n; k++)
      for (int i = 0; i < f; i++) {
        int l = path[i][k], m = path[i][k + 1], h = path[i][k + 2];
        to[k][i] = i;
        if (h != l) {
          dg[k][i] = 1;
          of[k][i] = 0;
          continue;
        }
        double a = 1.0 / (l + 1);
        dg[k][i] = m > l ? -a : a;
        of[k][i] = 0;
        if (l > 0) {
          auto q = path[i];
          q[k + 1] = m > l ? l - 1 : l + 1;
          to[k][i] = id.at(q);
          of[k][i] = sqrt((double)l * (l + 2)) / (l + 1);
        }
      }
  }
  void rec(vector<int> &c, int ts) {
    int k = c.size() - 1;
    if (k == n) {
      if (c.back() == ts)
        path.push_back(c);
      return;
    }
    if (abs(c.back() - ts) > n - k)
      return;
    for (int s = -1; s <= 1; s += 2)
      if (c.back() + s >= 0) {
        c.push_back(c.back() + s);
        rec(c, ts);
        c.pop_back();
      }
  }
  void apply(int k, VD &Y, size_t w) const { // Y <- s_k Y, Y f x w row major
    vector<thread> th;
    auto job = [&](int t) {
      for (int i = 0; i < f; i++) {
        int j = to[k][i];
        if ((min(i, j) / 64) % NT != t)
          continue;
        double *a = &Y[i * w];
        if (j == i) {
          double d = dg[k][i];
          if (d != 1)
            for (size_t x = 0; x < w; x++)
              a[x] *= d;
        } else if (j > i) {
          double *b = &Y[j * w];
          double d = dg[k][i], e = dg[k][j], o = of[k][i];
          for (size_t x = 0; x < w; x++) {
            double p = a[x], q = b[x];
            a[x] = d * p + o * q;
            b[x] = o * p + e * q;
          }
        }
      }
    };
    for (int t = 0; t < NT; t++)
      th.emplace_back(job, t);
    for (auto &t : th)
      t.join();
  }
  void swap(int i, int j, VD &Y, size_t w) const {
    for (int k = i; k < j; k++)
      apply(k, Y, w);
    for (int k = j - 2; k >= i; k--)
      apply(k, Y, w);
  }
};
typedef vector<vector<pair<int, double>>> SM;
static SM sps(const Rep &R, int i, int j) {
  SM M(R.f);
  for (int a = 0; a < R.f; a++)
    M[a] = {{a, 1.0}};
  auto ap = [&](int k) {
    SM N(R.f);
    for (int a = 0; a < R.f; a++) {
      int b = R.to[k][a];
      map<int, double> r;
      if (R.dg[k][a] != 0)
        for (auto &z : M[a])
          r[z.first] += R.dg[k][a] * z.second;
      if (b != a)
        for (auto &z : M[b])
          r[z.first] += R.of[k][a] * z.second;
      for (auto &z : r)
        if (z.second != 0)
          N[a].push_back(z);
    }
    M.swap(N);
  };
  for (int k = i; k < j; k++)
    ap(k);
  for (int k = j - 2; k >= i; k--)
    ap(k);
  return M;
}
static bool chol(VD &A, int f) {
  const int nb = 96; // lower, right looking, plain sums
  for (int k = 0; k < f; k += nb) {
    int e = min(f, k + nb);
    for (int j = k; j < e; j++) {
      double *rj = &A[(size_t)j * f];
      double d = rj[j];
      for (int x = k; x < j; x++)
        d -= rj[x] * rj[x];
      if (!(d > 0))
        return false;
      d = sqrt(d);
      rj[j] = d;
      for (int i = j + 1; i < e; i++) {
        double *ri = &A[(size_t)i * f];
        double s = ri[j];
        for (int x = k; x < j; x++)
          s -= ri[x] * rj[x];
        ri[j] = s / d;
      }
    }
    vector<thread> th;
    for (int t = 0; t < NT; t++)
      th.emplace_back([&, t] {
        for (int i = e; i < f; i++) {
          if ((i / 16) % NT != t)
            continue;
          double *ri = &A[(size_t)i * f];
          for (int j = k; j < e; j++) {
            double *rj = &A[(size_t)j * f];
            double s = ri[j];
            for (int x = k; x < j; x++)
              s -= ri[x] * rj[x];
            ri[j] = s / rj[j];
          }
        }
      });
    for (auto &t : th)
      t.join();
    th.clear();
    int m = e - k;
    VD G((size_t)(f - e) * m);
    for (int i = e; i < f; i++)
      for (int x = 0; x < m; x++)
        G[(size_t)(i - e) * m + x] = A[(size_t)i * f + k + x];
    int w = f - e;
    VD C((size_t)w * m);
    for (int i = 0; i < w; i++)
      for (int x = 0; x < m; x++)
        C[(size_t)x * w + i] = G[(size_t)i * m + x];
    for (int t = 0; t < NT; t++)
      th.emplace_back([&, t] {
        for (int i = 0; i < w; i++) {
          if ((i / 16) % NT != t)
            continue;
          double *ri = &A[(size_t)(i + e) * f + e];
          for (int x = 0; x < m; x += 4) {
            double g0 = G[(size_t)i * m + x], g1 = G[(size_t)i * m + x + 1], g2 = G[(size_t)i * m + x + 2],
                   g3 = G[(size_t)i * m + x + 3];
            const double *c0 = &C[(size_t)x * w], *c1 = c0 + w, *c2 = c1 + w, *c3 = c2 + w;
            for (int j = 0; j <= i; j++)
              ri[j] -= g0 * c0[j] + g1 * c1[j] + g2 * c2[j] + g3 * c3[j];
          }
        }
      });
    for (auto &t : th)
      t.join();
  }
  return true;
}
int main(int ac, char **av) {
  setvbuf(stdout, 0, _IOLBF, 0);
  parse(av[1]);
  if (ac > 2)
    NT = atoi(av[2]);
  int n = P.size();
  printf("patch %d spins, ratio %lld/%lld, %zu terms\n", n, rn, rd, T.size());
  lattice();
  kernel(n);
  vector<int> where(n);
  for (int i = 0; i < n; i++)
    where[order_[i]] = i;
  double low = 1e9;
  map<pair<int, int>, vector<pair<vector<pair<int, int>>, double>>> by;
  double sum = fabs((double)idc / den);
  for (auto &t : T) {
    vector<pair<int, int>> e;
    for (auto &x : t.e) {
      int a = where[x.first], b = where[x.second];
      e.push_back({min(a, b), max(a, b)});
    }
    sort(e.begin(), e.end(), [](auto a, auto b) { return a.second - a.first > b.second - b.first; });
    auto h = e[0];
    e.erase(e.begin());
    by[h].push_back({e, (double)t.c / den});
    sum += fabs((double)t.c / den);
  }
  for (int ts = n % 2; ts <= n; ts += 2) {
    Rep R(n, ts);
    int f = R.f;
    size_t F = f;
    VD X(F * F, 0.0), Y;
    map<pair<int, int>, SM> sp;
    for (int i = 0; i < f; i++)
      X[i * F + i] = (double)idc / den;
    for (auto &g : by) {
      Y.assign(F * F, 0.0);
      for (auto &t : g.second) {
        if (t.first.empty()) {
          for (int i = 0; i < f; i++)
            Y[i * F + i] += t.second;
          continue;
        }
        if (t.first.size() > 1) { // three or more swaps: dense
          VD Z(F * F, 0.0);
          for (int i = 0; i < f; i++)
            Z[i * F + i] = t.second;
          for (auto &e : t.first)
            R.swap(e.first, e.second, Z, F);
          for (size_t q = 0; q < F * F; q++)
            Y[q] += Z[q];
          continue;
        }
        auto e = t.first[0];
        if (!sp.count(e))
          sp[e] = sps(R, e.first, e.second);
        auto &M = sp[e];
        for (int i = 0; i < f; i++)
          for (auto &z : M[i])
            Y[i * F + z.first] += t.second * z.second;
      }
      R.swap(g.first.first, g.first.second, Y, F);
      for (size_t q = 0; q < F * F; q++)
        X[q] += Y[q];
    }
    Y.assign(F * F, 0.0);
    for (int i = 0; i < f; i++)
      Y[i * F + i] = 1;
    for (size_t k = 0; k < inner.size(); k++) {
      for (int i = 0; i < f; i++) {
        int j = R.to[2 * k][i];
        if (j < i)
          continue;
        double *a = &Y[i * F], *b = &Y[j * F];
        double d = (1 - R.dg[2 * k][i]) / 2, e = (1 - R.dg[2 * k][j]) / 2, o = -R.of[2 * k][i] / 2;
        if (j == i)
          for (size_t x = 0; x < F; x++)
            a[x] *= d;
        else
          for (size_t x = 0; x < F; x++) {
            double p = a[x], q = b[x];
            a[x] = d * p + o * q;
            b[x] = o * p + e * q;
          }
      }
    }
    double asym = 0;
    for (size_t q = 0; q < F * F; q++)
      X[q] += Y[q];
    for (int i = 0; i < f; i++)
      for (int j = 0; j < i; j++) {
        asym = max(asym, fabs(X[i * F + j] - X[j * F + i]));
      }
    double tr = 0;
    for (int i = 0; i < f; i++)
      tr += X[i * F + i];
    double u = 1.2e-16, easm = 40 * u * (6 * n) * (sum + 1) * sqrt((double)f), got = -1;
    if (asym > easm + 1e-10)
      die("assembly asymmetry");
    VD().swap(Y);
    double tries[] = {1e-3, 3e-4, 1e-4, 3e-5, 1e-5, 3e-6, 1e-6, 3e-7};
    for (double s : tries) {
      VD A = X;
      for (int i = 0; i < f; i++)
        A[i * F + i] -= s;
      if (chol(A, f)) {
        double e = 1.1 * (f + 3) * u * (tr + f * s) * 1.01 + easm;
        if (s > e) {
          got = s - e;
          break;
        }
      }
    }
    printf("total spin %g: dim %d, asym %.1e, X+Pi >= %.3e\n", ts / 2.0, f, asym, got);
    if (got <= 0)
      die("positivity");
    low = min(low, got);
  }
  printf("VERIFY_B OK ratio %lld/%lld = %.6f, patch %d spins, X >= %.2e (1-Pi)\n", rn, rd, (double)rn / rd, n,
         low);
}
