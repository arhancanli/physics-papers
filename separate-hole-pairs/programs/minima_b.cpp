// Program B, written separately from program A. For each hop the two configurations are put on a grid, their energies are
// counted from scratch and the kind of the hop is read off from the state of higher energy, so that weight(c,c')weight(c',c)=1
// holds by construction (and is tested). usage: minima_b n target [part parts] < points
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <map>
#include <set>
#include <string>
#include <vector>
struct S { int x, y; bool operator<(const S& o) const { return x != o.x ? x < o.x : y < o.y; } bool operator==(const S& o) const { return x == o.x && y == o.y; } };
static const S E4[4] = {{0, 1}, {1, 0}, {0, -1}, {-1, 0}};
static S add(S a, S b) { return {a.x + b.x, a.y + b.y}; }
static int l1(S a, S b) { return std::abs(a.x - b.x) + std::abs(a.y - b.y); }
static int r2(S a, S b) { return (a.x - b.x) * (a.x - b.x) + (a.y - b.y) * (a.y - b.y); }
const int W = 48; static signed char G[W][W];   // -1 hole, 0/1 spin label
static signed char& at(S s) { return G[s.x + W / 2][s.y + W / 2]; }
static double M1 = 1.03, MC = 2.5;
static double shortrange(int q) { return q == 1 ? 1 - 1 / std::sqrt(5.) : q == 2 ? 1 / std::sqrt(2.) - 1 / std::sqrt(5.) : q == 4 ? 0.5 - 1 / std::sqrt(5.) : 0; }
static int holesAt(S s) { int m = 0; for (S e : E4) m += at(add(s, e)) == -1; return m; }
// electron y in the present state: number of occupied neighbours with the other label
static int broken(S y) { int m = 0; for (S e : E4) { int v = at(add(y, e)); m += v >= 0 && v != at(y); } return m; }
// a hole next to y has a further occupied neighbour with the label of y
static bool contested(S y) { for (S e : E4) { S h = add(y, e); if (at(h) != -1) continue; for (S f : E4) { S z = add(h, f); if (!(z == y) && at(z) == at(y)) return true; } } return false; }
// middle of a star in the present state: 0 no, 1 straight, 2 turn
static int middle(S y) {
  std::vector<S> h; for (S e : E4) if (at(add(y, e)) == -1) h.push_back(add(y, e));
  if (h.size() != 2 || broken(y) != 2 || contested(y) || holesAt(h[0]) || holesAt(h[1])) return 0;
  if (r2(h[0], h[1]) == 4) return 1;
  S w = {h[0].x + h[1].x - y.x, h[0].y + h[1].y - y.y}; return at(w) == -1 ? 0 : 2;
}
struct Kind { int star; int q; int dv; double M; };        // energy change J/2 q + V dvals[dv]
static std::vector<double> dvals; static std::map<long, int> dvid;
// hop of the electron at y into the hole x; holes X
static Kind hop(S y, S x, const std::vector<S>& X) {
  auto local = [&](S p, S q) { int b = 0, a = 0; std::set<std::pair<S, S>> seen; for (S c : {p, q}) for (S e : E4) { S z = add(c, e); auto k = std::minmax(c, z); if (!seen.insert({k.first, k.second}).second) continue; int u = at(c), v = at(z); if (u == -1 && v == -1) a++; else if (u >= 0 && v >= 0 && u != v) b++; } return b - a; };
  int lab = at(y); int e0 = local(x, y); int up0 = middle(y); int m0 = holesAt(y), br0 = broken(y); bool c0 = contested(y);
  at(x) = 1 - lab; at(y) = -1;
  int e1 = local(x, y); int up1 = middle(x); int m1 = holesAt(x), br1 = broken(x); bool c1 = contested(x);
  at(x) = -1; at(y) = lab;
  Kind k; k.star = up0 ? up0 : (up1 ? -up1 : 0); k.q = e1 - e0; int cnt[5] = {0, 0, 0, 0, 0}; double d = 0;
  for (S h : X) if (!(h == x)) { int p = r2(h, y), q = r2(h, x); d += shortrange(p) - shortrange(q); if (p <= 4) cnt[p]++; if (q <= 4) cnt[q]--; }
  long key = (cnt[1] + 8) * 10000 + (cnt[2] + 8) * 100 + cnt[4] + 8; auto it = dvid.find(key); if (it == dvid.end()) { it = dvid.emplace(key, dvals.size()).first; dvals.push_back(d); } k.dv = it->second;
  int s = k.q ? (k.q > 0 ? 1 : -1) : (d > 1e-12 ? 1 : d < -1e-12 ? -1 : 0);
  int m = s < 0 ? m0 : m1, br = s < 0 ? br0 : br1; bool c = s < 0 ? c0 : c1; k.M = s == 0 ? 1 : (m == 1 ? M1 : (m == 2 && br == 2 && c) ? MC : m); return k;
}
struct Pt { double J, V, lam, us, ut; bool slope; };
int main(int ac, char** av) {
  int n = std::atoi(av[1]); double target = std::atof(av[2]); int part = ac > 3 ? std::atoi(av[3]) : 0, parts = ac > 4 ? std::atoi(av[4]) : 1;
  std::vector<Pt> pt; { Pt p; while (std::scanf("%lf %lf %lf %lf %lf", &p.J, &p.V, &p.lam, &p.us, &p.ut) == 5) { p.slope = p.J < 0; if (p.slope) p.J = 1; pt.push_back(p); } } int np = pt.size();
  // all n-sets containing the origin as smallest site, connected at l1 distance <= 3, one per symmetry class
  std::vector<std::vector<S>> shapes; { std::set<std::vector<S>> all; std::vector<std::vector<S>> cur = {{{0, 0}}}; for (int k = 1; k < n; k++) { std::set<std::vector<S>> nx; for (auto& h : cur) for (S p : h) for (int a = -3; a <= 3; a++) for (int b = -3 + std::abs(a); b <= 3 - std::abs(a); b++) { S q = {p.x + a, p.y + b}; if (std::count(h.begin(), h.end(), q)) continue; auto t = h; t.push_back(q); std::sort(t.begin(), t.end()); S o = t[0]; for (S& s : t) s = {s.x - o.x, s.y - o.y}; nx.insert(t); } cur.assign(nx.begin(), nx.end()); }
    for (auto& h : cur) { bool least = true; for (int g = 1; g < 8 && least; g++) { auto t = h; for (S& s : t) { if (g & 1) s.x = -s.x; if (g & 2) s.y = -s.y; if (g & 4) std::swap(s.x, s.y); } std::sort(t.begin(), t.end()); S o = t[0]; for (S& s : t) s = {s.x - o.x, s.y - o.y}; if (t < h) least = false; } if (least) shapes.push_back(h); }
    std::printf("n=%d placed sets=%zu classes=%zu\n", n, cur.size(), shapes.size()); }
  std::vector<double> low(np, 1e9), lowtight(np, 1e9); std::map<std::array<int, 4>, std::vector<double>> memo; long leaves = 0, ypat = 0, opened = 0, bad = 0, sym = 0;
  auto weight = [&](const Kind& k, bool first) -> const std::vector<double>& { std::array<int, 4> key = {k.star, k.q, k.dv, (int)std::lround(100 * k.M)}; auto it = memo.find(key); if (it != memo.end()) return it->second; std::vector<double> w(np); for (int i = 0; i < np; i++) { if (k.star > 0) w[i] = (k.star == 1 ? pt[i].us : pt[i].ut) / 2; else if (k.star < 0) w[i] = 0; else { double s = (pt[i].J / 2 * k.q + pt[i].V * dvals[k.dv]) / (2 * k.M); w[i] = pt[i].slope ? std::max(0., -2 * s) : std::exp(-std::asinh(s)); } } return memo.emplace(key, w).first->second; };
  for (size_t sh = 0; sh < shapes.size(); sh++) { if ((int)(sh % parts) != part) continue; auto& X = shapes[sh];
    std::vector<S> Y, Z; auto isX = [&](S s) { return std::count(X.begin(), X.end(), s) > 0; };
    for (S h : X) for (S e : E4) { S y = add(h, e); if (!isX(y) && !std::count(Y.begin(), Y.end(), y)) Y.push_back(y); }
    for (S y : Y) for (S e : E4) { S z = add(y, e); if (!isX(z) && !std::count(Y.begin(), Y.end(), z) && !std::count(Z.begin(), Z.end(), z)) Z.push_back(z); }
    int ny = Y.size(), nz = Z.size(); std::map<S, int> iy, iz; for (int i = 0; i < ny; i++) iy[Y[i]] = i; for (int i = 0; i < nz; i++) iz[Z[i]] = i;
    std::vector<std::array<int, 2>> yy, zz; std::vector<std::vector<int>> yz(ny), zy(nz);
    for (int i = 0; i < ny; i++) for (S e : E4) { S z = add(Y[i], e); if (iy.count(z)) { if (iy[z] > i) yy.push_back({i, iy[z]}); } else if (iz.count(z)) { yz[i].push_back(iz[z]); zy[iz[z]].push_back(i); } }
    // plaquettes with one side y-y and the opposite side z-z
    { std::set<std::array<int, 2>> t; for (auto q : yy) { S d = {Y[q[1]].x - Y[q[0]].x, Y[q[1]].y - Y[q[0]].y}; for (int s : {-1, 1}) { S o = {-d.y * s, d.x * s}; S a = add(Y[q[0]], o), b = add(Y[q[1]], o); if (iz.count(a) && iz.count(b)) t.insert({std::min(iz[a], iz[b]), std::max(iz[a], iz[b])}); } } zz.assign(t.begin(), t.end()); }
    for (auto& r : G) for (auto& v : r) v = 0; for (S h : X) at(h) = -1;
    int a = 0; double co = 0; for (size_t i = 0; i < X.size(); i++) for (size_t j = 0; j < i; j++) { a += l1(X[i], X[j]) == 1; co += 1 / std::sqrt((double)r2(X[i], X[j])); }
    std::vector<double> base(np); for (int i = 0; i < np; i++) base[i] = pt[i].J / 2 * (4 * n - a) + pt[i].V * co - n * (1.75 * pt[i].J + 0.5 * pt[i].V - pt[i].lam);
    std::vector<int> dz(nz), left(ny), br(ny);
    for (long d = 0; d < (1L << (ny - 1)); d++) { ypat++; for (int i = 0; i < ny; i++) at(Y[i]) = d >> i & 1;
      int byy = 0; for (auto& q : yy) byy += at(Y[q[0]]) != at(Y[q[1]]);
      // pay[i][t]: payments of electron i when t of its outer bonds are broken; slow[i][t]: star vertices it uses as the lower state
      std::vector<std::vector<std::vector<double>>> pay(ny); std::vector<std::vector<int>> slow(ny);
      for (int i = 0; i < ny; i++) { int l = at(Y[i]), k = yz[i].size(); pay[i].assign(k + 1, std::vector<double>(np, 0.)); slow[i].assign(k + 1, 0);
        for (int t = 0; t <= k; t++) { for (int j = 0; j < k; j++) at(Z[yz[i][j]]) = j < t ? 1 - l : l;
          for (S e : E4) { S x = add(Y[i], e); if (at(x) != -1) continue; Kind h = hop(Y[i], x, X); const auto& w = weight(h, true); for (int p = 0; p < np; p++) pay[i][t][p] += w[p]; if (h.star < 0) slow[i][t] |= 1 << (std::find(X.begin(), X.end(), x) - X.begin());
            if (((d * 31 + i * 7 + t) & 1023) == 0) { sym++; std::vector<S> X2 = X; *std::find(X2.begin(), X2.end(), x) = Y[i]; int lab = at(Y[i]); at(x) = 1 - lab; at(Y[i]) = -1; Kind g = hop(x, Y[i], X2); at(x) = -1; at(Y[i]) = lab; if (g.star != -h.star || g.q != -h.q || std::fabs(dvals[g.dv] + dvals[h.dv]) > 1e-12 || std::fabs(g.M - h.M) > 1e-12) bad++; } } } }
      // cost of electron i for t broken outer bonds, best over t' >= t
      auto bound = [&](const std::vector<int>& t0, const std::vector<int>& rem, int bz, double hz, int p) { double v = base[p] + pt[p].J / 2 * (byy + bz + 0.5 * hz); int st = 0; for (int i = 0; i < ny; i++) { double m = 1e18; for (int t = t0[i]; t <= t0[i] + rem[i]; t++) m = std::min(m, pt[p].J / 2 * (t - t0[i]) - pay[i][t][p]); v += m; if (t0[i] == 0) st |= slow[i][0]; } return v - pt[p].lam * __builtin_popcount(st); };
      std::vector<int> t0(ny, 0), rem(ny); for (int i = 0; i < ny; i++) rem[i] = yz[i].size();
      auto note = [&](const std::vector<int>& t, const std::vector<int>& r, int bz, double hz, bool leaf) { bool ok = true; double v[64]; for (int p = 0; p < np; p++) { v[p] = bound(t, r, bz, hz, p); if (v[p] < target * pt[p].J) ok = false; } if (ok || leaf) for (int p = 0; p < np; p++) { if (v[p] < low[p]) low[p] = v[p]; if (std::fabs(v[p]) > 1e-4) lowtight[p] = std::min(lowtight[p], v[p]); } return ok; };
      // the bond counted from the outer site: every broken y-z bond once
      if (note(t0, rem, 0, 0, false)) continue; opened++;
      struct Rec { static void go(int j, int nz, std::vector<int>& dz, std::vector<int>& t, std::vector<int>& r, int bz, double hz, const std::vector<std::vector<int>>& zy, const std::vector<std::array<int, 2>>& zz, const std::vector<S>& Y, long& leaves, const std::function<bool(const std::vector<int>&, const std::vector<int>&, int, double, bool)>& note) {
          if (j == nz) { leaves++; note(t, r, bz, hz, true); return; }
          for (int v = 0; v < 2; v++) { dz[j] = v; int nb = 0; for (int i : zy[j]) { r[i]--; if (at(Y[i]) != v) { t[i]++; nb++; } } double h = 0; for (auto& q : zz) if (q[1] == j) h += dz[q[0]] != v;
            if (j + 1 == nz || !note(t, r, bz + nb, hz + h, false)) go(j + 1, nz, dz, t, r, bz + nb, hz + h, zy, zz, Y, leaves, note);
            for (int i : zy[j]) { r[i]++; if (at(Y[i]) != v) t[i]--; } } } };
      Rec::go(0, nz, dz, t0, rem, 0, 0, zy, zz, Y, leaves, note);
    } }
  std::printf("spin patterns next to holes=%ld opened=%ld leaves=%ld  reversal tests=%ld failed=%ld\n", ypat, opened, leaves, sym, bad);
  for (int p = 0; p < np; p++) std::printf("  J=%.4f V=%.4f %s lower bound for B: %.6f   without the exact zeros: %.6f\n", pt[p].J, pt[p].V, pt[p].slope ? "SLOPE" : "", low[p], lowtight[p]);
}
