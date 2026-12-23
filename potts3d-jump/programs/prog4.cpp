// Program 4 (C++17): checks the certificate for six colours, inequality (A.2) in Appendix A of the paper. Own interval arithmetic with outward rounding;
// the interval functions and the function green() are those of program 2. No common code with program 3. Compile with -ffp-contract=off.
// All colourings are enumerated without patterns: q^8 cubes, q^7 stars; averages over the symmetries are averages over orbits found by union-find.
// The past region is counted by colourings (128-bit integers), not by edge sets.   usage: prog4 file ...   exit 0 verified, 1 refused, 2 wrong input
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
[[noreturn]] void die(const char*s) { printf("wrong input: %s\n", s); exit(2); }
struct I { double l, h; I(double a = 0) : l(a), h(a) {} I(double a, double b) : l(a), h(b) {} };
inline double dn(double x) { return nextafter(x, -INFINITY); } inline double up(double x) { return nextafter(x, INFINITY); }
inline I operator+(I a, I b) { return I(dn(a.l+b.l), up(a.h+b.h)); } inline I operator-(I a, I b) { return I(dn(a.l-b.h), up(a.h-b.l)); }
inline I operator*(I a, I b) { double p = a.l*b.l, q = a.l*b.h, r = a.h*b.l, s = a.h*b.h; return I(dn(min(min(p, q), min(r, s))), up(max(max(p, q), max(r, s)))); }
inline I operator/(I a, I b) { if (b.l <= 0 && b.h >= 0) die("division by an interval with 0"); double p = a.l/b.l, q = a.l/b.h, r = a.h/b.l, s = a.h/b.h; return I(dn(min(min(p, q), min(r, s))), up(max(max(p, q), max(r, s)))); }
inline I& operator+=(I&a, I b) { return a = a+b; }
I sqrti(I a) { if (a.l < 0) die("root of a negative number"); return I(max(0., dn(sqrt(a.l))), up(sqrt(a.h))); }
const I LN2(0x1.62e42fefa39efp-1, 0x1.62e42fefa39f0p-1), PI(0x1.921fb54442d18p+1, 0x1.921fb54442d19p+1);
I exp1(double x) {                                    // one point; x = k log 2 + r, |r| <= 0.36, remainder after degree 18 below 1e-25
  if (x < -700) return I(0, 1e-300); if (x > 700) die("exp too large");
  double k = nearbyint(x/0.6931471805599453); I r = I(x)-I(k)*LN2; if (r.l < -0.36 || r.h > 0.36) die("exp reduction");
  I s(1); for (int i = 18; i >= 1; i--) s = I(1)+r/I(i)*s; s += I(-1e-25, 1e-25); return I(ldexp(s.l, (int)k), ldexp(s.h, (int)k)); }
I expi(I a) { return I(exp1(a.l).l, exp1(a.h).h); }
double logbound(double x, int side) { double g = log(x), e = 1e-15*max(1., fabs(g)); for (int n = 0; n < 60; n++, e *= 2) { double v = g+side*e; if (side < 0 ? exp1(v).h <= x : exp1(v).l >= x) return v; } die("log"); }
I logi(I a) { if (a.l <= 0) die("log of a number <= 0"); return I(logbound(a.l, -1), logbound(a.h, 1)); }
I powi(I a, int n) { I s(1); while (n--) s = s*a; return s; }
// ---- J(x) for x = 000, 100, 110, 111: trapezoidal rule in u = log t with step 1/8, p_n(t) = (1/2 pi) int e^{-2t(1-cos z)} cos(nz) dz by 8192 points
I Jv[4];
void green() {
  const int N = 8192, H = N/2, j0 = -240, j1 = 88; vector<I> s2(H+1);            // s2[m] = sin^2(pi m/N)
  for (int m = 0; m <= H; m++) { int k = 4*m <= N ? m : H-m; I x = PI*I(k)/I(N), y = x*x, s(1); for (int i = 11; i >= 1; i--) s = I(1)-y/I(2*i*(2*i+1))*s; s = s*x+I(-1e-25, 1e-25); s = s*s; s2[m] = 4*m <= N ? s : I(1)-s; }
  I S[4]; const I h(0.125);
  for (int j = j0; j <= j1; j++) { I t = expi(I(j)*h), p0(0), p1(0);
    for (int m = 0; m <= H; m++) { I e = expi(I(-4)*t*s2[m]), c = I(1)-I(2)*s2[m]; if (m && m < H) e = I(2)*e; p0 += e; p1 += e*c; }
    I al(-1e-80, 1e-80); p0 = p0/I(N)+al; p1 = p1/I(N)+al; I q[4] = {p0*p0*p0, p0*p0*p1, p0*p1*p1, p1*p1*p1}; for (int k = 0; k < 4; k++) S[k] += h*t*q[k]; }
  I u1 = I(j1)*h, eps = expi(I(0)-u1), f = powi(I(1)+I(-eps.h, eps.h), 3), g = expi(I(0)-h/I(2)), c = I(1)/(I(4)*PI*sqrti(I(4)*PI));
  I tail = h*c*expi(I(0)-u1/I(2))*g/(I(1)-g)*f, left = I(0, expi(I(j0)*h).h), disc = I(-1e-20, 1e-20);
  for (int k = 0; k < 4; k++) Jv[k] = S[k]+tail+left+disc;
  I a = Jv[1], b = Jv[0]-I(1)/I(6); if (max(a.l, b.l) > min(a.h, b.h)) die("J(0) - J(100) is not 1/6"); Jv[1] = I(max(a.l, b.l), min(a.h, b.h)); }
// ---- decimal numbers with at most 7 decimals are read as integers over 10^7
long dec(const string&s) { bool neg = s[0] == '-'; size_t i = neg; long v = 0; int d = -1; for (; i < s.size(); i++) { if (s[i] == '.') { d = 0; continue; } if (s[i] < '0' || s[i] > '9') die("number"); v = 10*v+s[i]-'0'; if (d >= 0) d++; } if (d < 0) d = 0; if (d > 7) die("too many decimals"); while (d++ < 7) v *= 10; return neg ? -v : v; }
I num(long v) { return I((double)v)/I(1e7); }
#include <map>
#include <unordered_map>
typedef unsigned __int128 U; typedef long long ll;
I big(U x) { double h = (double)(uint64_t)(x>>64), l = (double)(uint64_t)x; return I(h)*I(0x1p64)*I(dn(1), up(1))+I(l)*I(dn(1), up(1)); }   // conversion of 64 bits rounds once
int q; ll pw[10];
struct UF { vector<int> p; UF(int n) : p(n) { for (int i = 0; i < n; i++) p[i] = i; } int f(int x) { while (p[x] != x) x = p[x] = p[p[x]]; return x; } void u(int a, int b) { a = f(a); b = f(b); if (a != b) p[max(a, b)] = min(a, b); } };
// ---- orbits of colourings of n sites under site permutations gen and all permutations of the colours 1..q-1
vector<int> orbits(int n, const vector<vector<int>>&gen) { UF F(pw[n]); vector<int> c(n); for (int s = 0; s < pw[n]; s++) { int r = s; for (int i = 0; i < n; i++, r /= q) c[i] = r%q;
    for (auto&g : gen) { ll t = 0; for (int i = 0; i < n; i++) t += c[g[i]]*pw[i]; F.u(s, t); } for (int a = 1; a+1 < q; a++) { ll t = 0; for (int i = 0; i < n; i++) t += (c[i] == a ? a+1 : c[i] == a+1 ? a : c[i])*pw[i]; F.u(s, t); } }
  vector<int> o(pw[n]); for (int s = 0; s < pw[n]; s++) o[s] = F.f(s); return o; }
string name(const vector<int>&c) { map<int, char> m; m[0] = '0'; string r; for (int x : c) { if (!m.count(x)) { char k = '0'+m.size(); m[x] = k; } r += m[x]; } return r; }
// ---- Z(R) and Z(R+0) as polynomials in e^beta: numbers of colourings with e equal bonds
vector<U> cnt7, cnt8;
void past(int r2) { vector<array<int, 3>> S; for (int x = -3; x <= 3; x++) for (int y = -3; y <= 3; y++) for (int z = -3; z <= 3; z++) if (x*x+y*y+z*z <= r2 && (x < 0 || (x == 0 && (y < 0 || (y == 0 && z < 0))))) S.push_back({x, y, z});
  int n = S.size(); auto nb = [&](int i, int j) { return abs(S[i][0]-S[j][0])+abs(S[i][1]-S[j][1])+abs(S[i][2]-S[j][2]) == 1; }; auto near0 = [&](int i) { return abs(S[i][0])+abs(S[i][1])+abs(S[i][2]) == 1; };
  int ne = 0; for (int i = 0; i < n; i++) for (int j = 0; j < i; j++) ne += nb(i, j); const int D = ne+4; typedef map<vector<int8_t>, vector<U>> M; M A; A[{}] = vector<U>(D, 0); A[{}][0] = 1; vector<int> act; vector<char> in(n, 0), out(n, 0); size_t pk = 0;
  auto add = [&](const vector<int>&nbpos) { M B; for (auto&k : A) { int m = 0; for (int8_t c : k.first) m = max(m, (int)c); for (int c = 0; c <= m && c < q; c++) { int e = 0; for (int p : nbpos) e += k.first[p] == c+1; vector<int8_t> t = k.first; t.push_back(c+1); if (c == m) { if (m >= q) continue; } auto&v = B[t]; if (v.empty()) v.assign(D, 0); U mu = c < m ? 1 : q-m; for (int i = 0; i+e < D; i++) v[i+e] += mu*k.second[i]; } } A.swap(B); pk = max(pk, A.size()); };
  auto put = [&](int i) { if (in[i]) return; vector<int> p; for (size_t a = 0; a < act.size(); a++) if (nb(i, act[a])) p.push_back(a); add(p); act.push_back(i); in[i] = 1; };
  vector<int> ord; int bestm = 99;     // elimination order: greedy, with 125 tie-breaking rules tried without states; the order cannot change the result
  for (int t = 0; t < 125; t++) { vector<char> i2(n, 0), o2(n, 0); vector<int> od; int ac = 0, mxa = 0; double wt[3] = {(t%5-2)*.011, (t/5%5-2)*.013, (t/25-2)*.017};
    while (true) { int b = -1; double bc = 1e9; for (int i = 0; i < n; i++) if (!o2[i] && !near0(i)) { int c = ac+!i2[i]; for (int j = 0; j < n; j++) c += nb(i, j) && !i2[j]; double sc = c+S[i][0]*wt[0]+S[i][1]*wt[1]+S[i][2]*wt[2]; if (sc < bc) { bc = sc; b = i; } } if (b < 0) break;
      if (!i2[b]) { i2[b] = 1; ac++; } for (int j = 0; j < n; j++) if (nb(b, j) && !i2[j]) { i2[j] = 1; ac++; } mxa = max(mxa, ac); ac--; o2[b] = 1; od.push_back(b); }
    if (mxa < bestm) { bestm = mxa; ord = od; } } if (bestm > 10) die("frontier too large");
  for (int b : ord) {
    put(b); for (int j = 0; j < n; j++) if (nb(b, j)) put(j); int p = find(act.begin(), act.end(), b)-act.begin(); act.erase(act.begin()+p); out[b] = 1;
    M B; for (auto&k : A) { vector<int8_t> t = k.first, r; t.erase(t.begin()+p); map<int, int> m; for (int8_t c : t) { if (!m.count(c)) { int z = m.size()+1; m[c] = z; } r.push_back(m[c]); } auto&v = B[r]; if (v.empty()) v.assign(D, 0); for (int i = 0; i < D; i++) v[i] += k.second[i]; } A.swap(B); }
  if (act.size() != 3) die("past region"); cnt7.assign(D, 0); cnt8.assign(D, 0); for (auto&k : A) for (int i = 0; i < D; i++) cnt7[i] += k.second[i]; add({0, 1, 2}); for (auto&k : A) for (int i = 0; i < D; i++) cnt8[i] += k.second[i];
  U t7 = 0, t8 = 0, e7 = 1; for (int i = 0; i < D; i++) { t7 += cnt7[i]; t8 += cnt8[i]; } for (int i = 0; i < n; i++) e7 *= q; if (t7 != e7 || t8 != e7*q || cnt7[ne] != (U)q || cnt8[ne+3] != (U)q || n*log2(q)+3 > 127) die("count of the past region"); printf("  past region: %d sites, %d bonds, %zu states\n", n, ne, pk); fflush(stdout); }
vector<string> split(const string&s) { stringstream z(s); vector<string> r; string t; while (z >> t) r.push_back(t); return r; }
bool certificate(const char*fn) { ifstream in(fn); string l; getline(in, l); auto h = split(l); if (h.size() < 4 || h[0] != "q") die("header"); q = atoi(h[1].c_str()); set<string> why; if (h[3] != "1/2") why.insert("level is not 1/2"); if (q < 3 || q > 7) die("q"); pw[0] = 1; for (int i = 1; i < 10; i++) pw[i] = pw[i-1]*q;
  getline(in, l); auto fnm = split(l); int nF = fnm.size()-1; vector<array<ll, 5>> F(nF); for (int i = 0; i < nF; i++) { string k = fnm[i+1].substr(0, fnm[i+1].find(':')), a = fnm[i+1].substr(k.size()+1); ll A = dec(a)/100000; if (A*100000 != dec(a)) die("F"); const ll u = 20000;      // units 1/20000
    if (k == "ray") { int s[3]; for (int j = 0; j < 3; j++) s[j] = j < 3-atoi(a.c_str()) ? 1 : -1; F[i] = {u, u*(s[0]+s[1]+s[2]), u*(s[0]*s[1]+s[0]*s[2]+s[1]*s[2]), u*s[0]*s[1]*s[2], 0}; }
    else if (k == "sq") F[i] = {u+3*A*A, 1200*A, 12*A*A, 0, 3*A*A}; else if (k == "diff") F[i] = {u, 0, -2*u, 0, u}; else if (k == "sin") F[i] = {u, 0, 0, 0, -u}; else if (k == "cc") F[i] = {u, 0, 0, 0, u}; else die("F name"); }
  // cube: site i = 4x+2y+z; star: position 0 centre, 1..6 = +x,-x,+y,-y,+z,-z
  vector<vector<int>> g8, g7; { vector<int> a(8), b(8), c(8); for (int i = 0; i < 8; i++) { int x = i>>2, y = i>>1&1, z = i&1; a[i] = 4*(1-x)+2*y+z; b[i] = 4*y+2*x+z; c[i] = 4*y+2*z+x; } g8 = {a, b, c}; g7 = {{0, 2, 1, 3, 4, 5, 6}, {0, 3, 4, 1, 2, 5, 6}, {0, 3, 4, 5, 6, 1, 2}}; }
  vector<int> o8 = orbits(8, g8), o7 = orbits(7, g7); int n8 = pw[8], n7 = pw[7], n6 = pw[6]; vector<int> cn8(n8, 0), cn7(n7, 0); for (int x : o8) cn8[x]++; for (int x : o7) cn7[x]++;
  vector<int> c6(n6); unordered_map<string, int> id6; for (int s = 0; s < n6; s++) { vector<int> c; for (int i = 0, r = s; i < 6; i++, r /= q) c.push_back(r%q); string nm = name(c); auto it = id6.emplace(nm, (int)id6.size()).first; c6[s] = it->second; } int k6 = id6.size();
  auto code6 = [&](const vector<int>&c, initializer_list<int> p) { ll t = 0; int i = 0; for (int x : p) t += c[x]*pw[i++]; return c6[t]; };
  vector<int> L8(n8), R8(n8), L7(n7), R7(n7); auto digs = [&](int s, int n) { vector<int> c(n); for (int i = 0; i < n; i++, s /= q) c[i] = s%q; return c; };
  for (int s = 0; s < n8; s++) { auto c = digs(s, 8); L8[s] = code6(c, {0, 1, 6, 7, 4, 5}); R8[s] = code6(c, {0, 1, 6, 7, 2, 3}); } for (int s = 0; s < n7; s++) { auto c = digs(s, 7); L7[s] = code6(c, {0, 3, 4, 5, 6, 1}); R7[s] = code6(c, {0, 3, 4, 5, 6, 2}); }
  getline(in, l); auto rp = split(l); int no = rp.size()-1; vector<int> oi(n8, -1), rep(no); for (int k = 0; k < no; k++) { ll t = 0; for (int i = 0; i < 8; i++) { int d = rp[k+1][i]-'0'; if (d < 0 || d >= q) die("colour"); t += d*pw[i]; } rep[k] = t; if (oi[o8[t]] >= 0) die("orbit twice"); oi[o8[t]] = k; } vector<int> O(n8); for (int s = 0; s < n8; s++) { O[s] = oi[o8[s]]; if (O[s] < 0) die("orbit missing"); }
  auto cls = [&](int a, int x, int y, int z) { vector<int> p = {x, y, z}; sort(p.begin(), p.end()); string b = "9"; do b = min(b, name({a, p[0], p[1], p[2]})); while (next_permutation(p.begin(), p.end())); return b; };
  vector<array<int, 8>> ft(no); vector<map<string, int>> co(no); for (int k = 0; k < no; k++) { auto c = digs(rep[k], 8); array<int, 8> f{}; for (int s = 0; s < 8; s++) { f[1] += c[s] == 0; for (int u = 0; u < s; u++) { int d = __builtin_popcount(s^u); if (c[s] == 0 && c[u] == 0) f[1+d]++; if (d == 1) { f[0] += c[s] == c[u]; f[5] += (c[s] == 0) != (c[u] == 0); f[6] += c[s] && c[s] == c[u]; f[7] += c[s] && c[u] && c[s] != c[u]; } } co[k][cls(c[s], c[s^1], c[s^2], c[s^4])]++; } ft[k] = f; }
  past(6); const int P3[4] = {8, 12, 12, 4}; I w0 = sqrti(I(q)*I(q)/I(4)+I(6)*Jv[0]*I(q-1))-I(q)/I(2); I J5[5] = {Jv[0], Jv[1], Jv[2], Jv[3], I(6)*Jv[1]-Jv[0]-I(4)*Jv[2]}; ll end = 0; double worst = 1e9; int n = 0; vector<ll> T8(n8), T7(n7); vector<string> cl7(n7*0);
  vector<array<int, 8>> clid; vector<string> cnames; { map<string, int> m; clid.resize(n7); for (int s = 0; s < n7; s++) { auto c = digs(s, 7); int j = 0; for (int x = 1; x < 3; x++) for (int y = 3; y < 5; y++) for (int z = 5; z < 7; z++) { static unordered_map<int, int> memo; if (s == 0 && j == 0) memo.clear(); int key = c[0]+q*(c[x]+q*(c[y]+q*c[z])); auto it = memo.find(key); if (it == memo.end()) { string nm = cls(c[0], c[x], c[y], c[z]); int id = m.emplace(nm, (int)m.size()).first->second; if (id == (int)cnames.size()) cnames.push_back(nm); it = memo.emplace(key, id).first; } clid[s][j++] = it->second; } } }
  auto table = [&](int m) { vector<vector<ll>> t(m, vector<ll>(k6, 0)); for (auto&r : t) { getline(in, l); for (auto&z : split(l)) { size_t p = z.find(':'); auto it = id6.find(z.substr(0, p)); if (it == id6.end()) die("6-pattern"); ll v = dec(z.substr(p+1)); if (v%100 || labs(v) > 1000000000L || r[it->second]) die("function value"); r[it->second] = v/100; } } return t; };
  auto fill = [&](const vector<vector<ll>>&t, const vector<int>&L, const vector<int>&R, vector<ll>&T, const vector<int>&o, const vector<int>&cn) { int m = t.size(), N = L.size(); vector<ll> f((size_t)m*k6); double g = 0; for (int k = 0; k < k6; k++) { double s = 0; for (int i = 0; i < m; i++) { f[(size_t)k*m+i] = t[i][k]; s += (double)t[i][k]*t[i][k]; } g = max(g, s); } if (g*6000 > 4e18) die("overflow"); vector<ll> sum(N, 0); for (int s = 0; s < N; s++) { const ll*a = &f[(size_t)L[s]*m], *b = &f[(size_t)R[s]*m]; ll v = 0; for (int i = 0; i < m; i++) v += a[i]*b[i]; sum[o[s]] += v; } for (int c : cn) if (c > 6000) die("overflow"); T.swap(sum); };
  while (getline(in, l) && !l.empty()) { auto a = split(l); if (a.size() != 4 || a[0] != "I") die("interval line"); ll w1 = dec(a[1]), w2 = dec(a[2]), z = dec(a[3]); getline(in, l); auto xs = split(l); if ((int)xs.size() != nF+1) die("X"); getline(in, l); auto ks = split(l); map<string, ll> g; for (size_t i = 1; i < ks.size(); i++) { size_t p = ks[i].find(':'); if (!g.emplace(ks[i].substr(0, p), dec(ks[i].substr(p+1))).second) die("K twice"); } if (g.size() != cnames.size()) die("K");
    getline(in, l); a = split(l); if (a[0] != "D") die("D"); auto DT = table(atoi(a[1].c_str())); getline(in, l); a = split(l); if (a[0] != "S") die("S"); auto ST = table(atoi(a[1].c_str())); getline(in, l); auto ys = split(l); if ((int)ys.size() != no+1 || ys[0] != "Y") die("Y");
    if (w1 != end || w2 <= w1) why.insert("gap between intervals"); end = w2; n++; __int128 xf[5] = {0, 0, 0, 0, 0}; I xJ; for (int i = 0; i < nF; i++) { ll x = dec(xs[i+1]); if (x < 0) why.insert("negative multiplier"); if (x && !w1) why.insert("multiplier at w = 0"); if (!x) continue; for (int j = 0; j < 5; j++) { xf[j] += (__int128)x*F[i][j]; xJ += num(x)*I((double)F[i][j])/I(20000)*J5[j]; } }
    I X[5]; for (int j = 0; j < 5; j++) { if (labs((ll)xf[j]) > (1LL<<53)) die("size"); X[j] = I((double)(ll)xf[j])/I(2e11); }
    I w = num(w1), W = I(1)+w, Wb = I(1)+num(w2), lb = logi(Wb), c, ka; if (w1) { c = I(q-1)/(w*(w+I(q))); ka = (I(1)+c)/W; } fill(DT, L8, R8, T8, o8, cn8); fill(ST, L7, R7, T7, o7, cn7);
    vector<I> ey(no), B(no), av(no); for (int k = 0; k < no; k++) ey[k] = expi(num(dec(ys[k+1]))); int H = n8/q; vector<I> N(H), LN(H); vector<ll> cnt(no, 0);
    for (int s = 0; s < H; s++) { for (int e = 0; e < q; e++) N[s] += ey[O[s+(ll)e*H]]; } { unordered_map<double, I> memo; for (int s = 0; s < H; s++) LN[s] = logi(N[s]); } for (int s = 0; s < n8; s++) { av[O[s]] += LN[s%H]; cnt[O[s]]++; }
    for (int k = 0; k < no; k++) { auto&f = ft[k]; I G[4]; for (int j = 0; j < 4; j++) G[j] = I(f[1+j])/I(P3[j]); I u = I(3)*lb*I(f[0])/I(12)+num(z)*(G[0]-I(.5)); for (auto&e : co[k]) { if (!g.count(e.first)) die("corner class"); u = u-num(g[e.first])*I(e.second)/I(8); }
      for (int j = 0; j < 4; j++) u = u-X[j]*G[j]; for (int j = 0; j < 5; j++) u += X[j]/I(4); int r = o8[rep[k]]; u += big((U)(T8[r] < 0 ? -T8[r] : T8[r]))*I(T8[r] < 0 ? -1 : 1)/(I(cn8[r])*I(1e10)); if (w1) u += xJ*(c*I(f[2])+(I(1)+c)*I(f[5])+ka/W*I(f[6])+ka*I(f[7]))/I(12);
      B[k] = expi(u+av[k]/I((double)cnt[k])); }
    double mx = 0; for (int s = 0; s < H; s++) { I m; for (int e = 0; e < q; e++) m += B[O[s+(ll)e*H]]; mx = max(mx, (m/N[s]).h); }
    // star
    vector<ll> gc(cnames.size()); bool any = !ST.empty() || xf[4]; for (size_t i = 0; i < cnames.size(); i++) { if (!g.count(cnames[i])) die("corner class"); gc[i] = g[cnames[i]]; any |= gc[i] != 0; } double sm = 0; if (any) { sm = -1e9; I WR(W.l, Wb.h), pwr[13]; for (int d = 0; d < 7; d++) { I p1 = powi(I(WR.l), d), p2 = powi(I(WR.h), d); pwr[6+d] = I(p1.l, p2.h); pwr[6-d] = I(1)/pwr[6+d]; }
      vector<char> seen(n7, 0); for (int s = 0; s < n6; s++) { int r0 = o7[(ll)s*q]; if (seen[r0]) continue; seen[r0] = 1; int na[8]; auto c6_ = digs(s, 6); I ph[8]; for (int e = 0; e < q; e++) { na[e] = count(c6_.begin(), c6_.end(), e); int t = s*q+e; ll k = 0; for (int j = 0; j < 8; j++) k += gc[clid[t][j]]; int r = o7[t]; ph[e] = I((double)k)/I(8e7)+big((U)(T7[r] < 0 ? -T7[r] : T7[r]))*I(T7[r] < 0 ? -1 : 1)/(I(cn7[r])*I(1e10)); }
        int p2 = 0; for (int i = 0; i < 3; i++) p2 += c6_[2*i] == 0 && c6_[2*i+1] == 0; I v = ph[0]-X[4]*I(p2)/I(3); for (int e = 1; e < q; e++) { I Zs; for (int b = 0; b < q; b++) Zs += pwr[6+na[b]-na[e]]; v += (ph[e]-ph[0])/Zs; } sm = max(sm, v.h); } }
    I Z7, Z8; for (int e = (int)cnt8.size()-1; e >= 0; e--) { Z7 = Z7*W+big(cnt7[e]); Z8 = Z8*W+big(cnt8[e]); } double sl = (logi(Z8/Z7)-logi(I(mx))-I(sm)).l; worst = min(worst, sl); if (!(sl > 0)) why.insert("inequality fails"); if (n%10 == 0) { printf("  %d intervals, w to %.6f, smallest slack %.6f\n", n, w2/1e7, worst); fflush(stdout); } }
  if (!(num(end).l > w0.h)) why.insert("does not reach w0"); string s; for (auto&x : why) s += (s.empty() ? "" : ", ")+x; printf("RESULT program 4  q = %d  %d intervals  0 <= w <= %.7f  w0 = %.8f  smallest slack %.7f : %s\n", q, n, end/1e7, w0.h, worst, why.empty() ? "VERIFIED" : ("REFUSED ("+s+")").c_str()); fflush(stdout); return why.empty(); }
int main(int c, char**v) { green(); bool good = true; for (int i = 1; i < c; i++) good &= certificate(v[i]); return good ? 0 : 1; }
