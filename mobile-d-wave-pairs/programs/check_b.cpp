// Program B, written separately from check_a.cpp: the same certificate (ph2, ph34, par) is checked with the T-tables of labels_b.cpp.
// Different enumeration (all subsets grown by breadth first search on a site grid, one representative = largest of the 8 images), different look-up (every image of every table entry
// is stored), clusters by union-find, the star condition written from the four states of a star.     usage: check_b DIR R corner...    (files corner_TB1..4)
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
#include <algorithm>
typedef std::array<signed char, 8> Key;            // up to 4 sites, sorted, first at the origin, padded with 99
struct H { size_t operator()(const Key& k) const { size_t h = 1469598103934665603ULL; for (signed char c : k) h = (h ^ (unsigned char)c) * 1099511628211ULL; return h; } };
typedef std::vector<std::pair<int, int>> Set;
static Key norm(Set s) { std::sort(s.begin(), s.end()); Key k; k.fill(99); for (size_t i = 0; i < s.size(); i++) { k[2 * i] = s[i].first - s[0].first; k[2 * i + 1] = s[i].second - s[0].second; } return k; }
static Set turn(const Set& s, int g) { Set o; for (auto p : s) { int x = p.first, y = p.second; for (int i = 0; i < g % 4; i++) { int z = x; x = -y; y = z; } if (g >= 4) x = -x; o.push_back({x, y}); } return o; }
static int dist1(std::pair<int, int> a, std::pair<int, int> b) { return std::abs(a.first - b.first) + std::abs(a.second - b.second); }
struct Corner { double J, V, t, tp, ut, us, e; std::map<std::pair<int, int>, double> f; std::unordered_map<Key, double, H> phi, T; };
static int R; static std::vector<Corner> cs; static double tm2 = 0;
static std::vector<Set> split(const Set& s, int r) { int n = s.size(); std::vector<int> id(n); for (int i = 0; i < n; i++) id[i] = i; for (int rep = 0; rep < n; rep++) for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (dist1(s[i], s[j]) <= r) id[i] = id[j] = std::min(id[i], id[j]); std::vector<Set> o; for (int c = 0; c < n; c++) { Set q; for (int i = 0; i < n; i++) if (id[i] == c) q.push_back(s[i]); if (!q.empty()) o.push_back(q); } return o; }
static double Phi(const Corner& c, const Set& s) { double v = 1; for (auto& q : split(s, R + 2)) { if (q.size() == 2) { int a = std::abs(q[0].first - q[1].first), b = std::abs(q[0].second - q[1].second); auto it = c.f.find({std::max(a, b), std::min(a, b)}); if (it != c.f.end()) v *= it->second; } else if (q.size() > 2) v *= c.phi.at(norm(q)); } return v; }
int main(int ac, char** av) {
  std::string D = av[1]; R = std::atoi(av[2]);
  for (int a = 3; a < ac; a++) { Corner c; std::string b = D + "/" + av[a]; std::ifstream p(b + ".par"); if (!(p >> c.J >> c.V >> c.t >> c.tp >> c.ut >> c.us >> c.e)) { std::printf("no data %s\n", b.c_str()); return 1; }
    std::ifstream q(b + ".ph2"); int x, y; double v; while (q >> x >> y >> v) c.f[{x, y}] = v;
    std::ifstream r(b + ".ph34"); int n; unsigned long long k; while (r >> n >> k >> v) { Set s; for (int i = 0; i < n - 1; i++) { s.push_back({(int)(k >> 7 & 127), (int)(k & 127) - 64}); k >>= 14; } s.push_back({0, 0}); if (!(v > 0)) { std::printf("Phi not positive\n"); return 1; } for (int g = 0; g < 8; g++) c.phi[norm(turn(s, g))] = v; }
    for (int m = 1; m <= 4; m++) { std::ifstream w(b + "_TB" + std::to_string(m)); std::string l; while (std::getline(w, l)) { if (l[0] == '#') continue; std::istringstream i(l); Set s; for (int j = 0; j < m; j++) { i >> x >> y; s.push_back({x, y}); } if (!(i >> v)) return 1; for (int g = 0; g < 8; g++) c.T[norm(turn(s, g))] = v; } }
    tm2 = std::max(tm2, c.t * c.t / c.tp / c.tp); cs.push_back(c); }
  for (auto& c : cs) if (c.us / c.tp < tm2) { std::printf("B: STAR CONDITION FAILS\n"); return 1; }
  std::vector<Set> cur = {{{0, 0}}};
  for (int n = 1; n <= 4; n++) {
    if (n > 1) { std::set<Key> seen; std::vector<Set> nx; for (auto& s : cur) for (auto p : s) for (int a = -(R + 4); a <= R + 4; a++) for (int b = -(R + 4); b <= R + 4; b++) { if (std::abs(a) + std::abs(b) > R + 4) continue; std::pair<int, int> q(p.first + a, p.second + b); if (std::count(s.begin(), s.end(), q)) continue; Set u = s; u.push_back(q); Key k = norm(u); for (int g = 1; g < 8; g++) k = std::max(k, norm(turn(u, g))); if (seen.insert(k).second) { Set z; for (int i = 0; i < n; i++) z.push_back({k[2 * i], k[2 * i + 1]}); nx.push_back(z); } } cur = nx; }
    std::vector<double> mn(cs.size(), 1e9); long alt = 0;
    for (auto& s : cur) { size_t m = cs.size(); std::vector<double> b(m), p0(m); double co = 0; for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) co += 1 / std::sqrt(std::pow(s[i].first - s[j].first, 2) + std::pow(s[i].second - s[j].second, 2));
      auto cl = split(s, 3); std::vector<Key> ck; for (auto& q : cl) ck.push_back(norm(q));
      for (size_t c = 0; c < m; c++) { b[c] = cs[c].V * co - n * cs[c].e / 2; for (auto& k : ck) b[c] += cs[c].T.at(k); p0[c] = Phi(cs[c], s); }
      auto occ = [&](std::pair<int, int> q) { return std::count(s.begin(), s.end(), q) > 0; };
      for (int i = 0; i < n; i++) for (int k = 0; k < 4; k++) { Set u = s; u[i].first += k & 1 ? 1 : -1; u[i].second += k & 2 ? 1 : -1; if (occ(u[i])) continue; for (size_t c = 0; c < m; c++) b[c] -= cs[c].tp * Phi(cs[c], u) / p0[c]; }
      // straight stars: centre s[i] whose only hole neighbour is s[j], the opposite end point o empty, no further hole next to s[j] or o; free of charge if the rest is farther than R+3 from the centre
      for (int i = 0; i < n; i++) { int cnt = 0, j = 0; for (int k = 0; k < n; k++) if (k != i && dist1(s[i], s[k]) == 1) { cnt++; j = k; } if (cnt != 1) continue; std::pair<int, int> o(2 * s[i].first - s[j].first, 2 * s[i].second - s[j].second); bool possible = true, far = true; for (int k = 0; k < n; k++) if (k != i && k != j) { if (dist1(s[k], o) <= 1 || dist1(s[k], s[j]) <= 1) possible = false; if (dist1(s[k], s[i]) < R + 4) far = false; }
        if (possible && !far) { alt++; for (size_t c = 0; c < m; c++) b[c] -= 2 * cs[c].t * cs[c].t / cs[c].us; } }
      for (size_t c = 0; c < m; c++) mn[c] = std::min(mn[c], b[c]); }
    std::printf("B: n=%d shapes %zu (stars without the slack rule: %ld)  min B (units J/9):", n, cur.size(), alt); double all = 1e9; for (size_t c = 0; c < cs.size(); c++) { double x = mn[c] * 9 / cs[c].J; all = std::min(all, x); std::printf(" %.4f", x); } std::printf("  smallest %.5f\n", all); std::fflush(stdout); }
}
