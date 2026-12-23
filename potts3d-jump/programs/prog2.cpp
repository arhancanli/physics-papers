// Program 2 (C++17, own interval arithmetic in double precision, no library beyond the standard one).
// usage: prog2 [J] [formula] [formula:q:w] [certificate files ...]     exit code 0: all verified, 1: something refused, 2: wrong input
// Every number is an interval [l,h]; each operation is rounded to nearest and the ends are then moved outwards by one unit (nextafter).
// Needs IEEE double arithmetic without excess precision and without contraction (-ffp-contract=off, no -ffast-math).
// exp: own Taylor series with remainder; log: a guess that is proved with exp; J: Lemma 7.1 of the paper; Z: by counting colourings.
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
// ---- closed formula: 1/2 < T < 1 and K < T(1-T) means T < 1/2 + sqrt(1/4-K)
bool formula(int q, const string&ws, bool larger, const string&least = "0") { I w = num(dec(ws)), K = I(1.5)*Jv[0]/w; if (!larger) K = K*I(q-1)/(I(q)+w); I T = I(q)*I(q)*powi((I(1)+w)/(I(q)+w), 3), d = T*(I(1)-T)-K;
  double jump = K.h < .25 ? (I(2)*sqrti(I(.25)-K)).l : 0;                                                               // jump >= 2 sqrt(1/4-K)
  bool ok = T.l > .5 && T.h < 1 && d.l > 0 && jump >= num(dec(least)).h; printf("formula q %s %d  w = %s  K = %.6f  T = %.6f  T(1-T)-K = %.6f  jump of theta >= %.4f : %s\n", larger ? ">=" : "=", q, ws.c_str(), K.h, T.h, d.l, floor(jump*1e4)/1e4, ok ? "VERIFIED" : "REFUSED (inequality fails)"); return ok; }
// ---- colour patterns of the cube: digit i is the colour of corner i = (bits 2,1,0); 0 = colour 1, the others in order of appearance
typedef array<int8_t, 8> Pat; vector<Pat> pats; vector<int64_t> codes; vector<array<int, 48>> img; vector<int> pre, premax; vector<array<int, 8>> feat; int S[48][8];
int64_t code(const Pat&p, int n = 8) { int64_t c = 0; for (int i = 0; i < n; i++) c = 9*c+p[i]; return c; }
Pat canon(const Pat&p) { int8_t m[9]; fill(m, m+9, (int8_t)-1); m[0] = 0; int8_t k = 0; Pat r; for (int i = 0; i < 8; i++) { if (m[p[i]] < 0) m[p[i]] = ++k; r[i] = m[p[i]]; } return r; }
int find(const Pat&p) { int64_t c = code(p); auto it = lower_bound(codes.begin(), codes.end(), c); if (it == codes.end() || *it != c) die("pattern"); return it-codes.begin(); }
void rec(Pat&p, int i, int m) { if (i == 8) { pats.push_back(p); return; } for (int k = 0; k <= m+1; k++) { p[i] = k; rec(p, i+1, max(m, k)); } }
void cube() { Pat p; rec(p, 0, 0); for (auto&x : pats) codes.push_back(code(x)); int ns = 0, a[3] = {0, 1, 2};       // rec lists the patterns in increasing order
  do for (int f = 0; f < 8; f++, ns++) for (int s = 0; s < 8; s++) { int r = 0; for (int k = 0; k < 3; k++) r |= ((s>>a[k]&1)^(f>>k&1))<<k; S[ns][s] = r; } while (next_permutation(a, a+3));
  int64_t last = -1; for (auto&x : pats) { array<int, 48> g; for (int k = 0; k < 48; k++) { Pat y; for (int s = 0; s < 8; s++) y[S[k][s]] = x[s]; g[k] = find(canon(y)); } img.push_back(g);
    int64_t c = code(x, 7); if (c != last) { last = c; premax.push_back(*max_element(x.begin(), x.begin()+7)); } pre.push_back(premax.size()-1);
    array<int, 8> f{}; for (int s = 0; s < 8; s++) { f[1] += x[s] == 0; for (int u = 0; u < s; u++) { int d = __builtin_popcount(s^u); bool A = x[s] == 0, B = x[u] == 0; if (A && B) f[1+d]++; if (d == 1) { f[0] += x[s] == x[u]; f[5] += A != B; f[6] += !A && x[s] == x[u]; f[7] += !A && !B && x[s] != x[u]; } } } feat.push_back(f); } }
bool certificate(const char*fn) { ifstream in(fn); if (!in) die("file"); string z; int q, R, no; string ts; in >> z >> q >> z >> ts >> z >> R >> z >> no; if (!in || q < 2 || q > 64 || no < 1 || no > 9999) die("header"); long tl = dec(ts); I t = num(tl); int n = pats.size(), n7 = premax.size(); set<string> why;
  vector<int> orb(n, -1), rep(no); for (int k = 0; k < no; k++) { in >> z; if (z.size() != 8) die("pattern"); Pat p; for (int i = 0; i < 8; i++) p[i] = z[i]-'0'; rep[k] = find(p); for (int j : img[rep[k]]) { if (orb[j] >= 0 && orb[j] != k) die("orbit listed twice"); orb[j] = k; } } for (int o : orb) if (o < 0) die("orbit missing");
  vector<double> mult(n, 0), all(n, 0); double cnt8[13] = {0}, cnt7[10] = {0};                                          // exact integers below 2^53
  for (int i = 0; i < n; i++) { int m = premax[pre[i]], l = pats[i][7]; double r = 1; for (int k = 1; k <= m; k++) r *= max(q-k, 0); mult[i] = l <= m ? 1 : max(q-1-m, 0); all[i] = r*mult[i]; cnt8[feat[i][0]] += all[i];
    if (i == 0 || pre[i] != pre[i-1]) { int e = 0; for (int s = 0; s < 7; s++) for (int u = 0; u < s; u++) e += __builtin_popcount(s^u) == 1 && pats[i][s] == pats[i][u]; cnt7[e] += r; } }
  static const int RW[4][4] = {{1, 3, 3, 1}, {1, 1, -1, -1}, {1, -1, -1, 1}, {1, -3, 3, -1}}; I w0 = sqrti(I(q)*I(q)/I(4)+I(6)*Jv[0]*I(q-1))-I(q)/I(2); long end = 0; double worst = 1e9;
  for (int r = 0; r < R; r++) { string s; long a, b, x[5]; in >> s; if (!in) { why.insert("format"); break; } a = dec(s); in >> s; b = dec(s); for (long&v : x) { in >> s; v = dec(s); } vector<I> y(no); for (I&v : y) { in >> s; if (!in) { why.insert("format"); break; } v = num(dec(s)); } if (!in) { why.insert("format"); break; }
    if (a != end || b <= a) why.insert("gap between intervals"); end = b; for (int m = 1; m < 5; m++) { if (x[m] < 0) why.insert("negative multiplier"); if (a == 0 && x[m]) why.insert("multiplier at w = 0"); }
    I w = num(a), W = I(1)+w, lb = logi(I(1)+num(b)), k1 = a > 0 ? (w+I(q-1))/(w*(w+I(q))) : I(0); vector<I> S7(n7), L7(n7), B(no), M(n7), ey(no);
    for (int k = 0; k < no; k++) ey[k] = expi(y[k]); for (int i = 0; i < n; i++) if (all[i] > 0) S7[pre[i]] += I(mult[i])*ey[orb[i]]; for (int i = 0; i < n7; i++) if (premax[i] < q) L7[i] = logi(S7[i]);
    for (int k = 0; k < no; k++) { int i = rep[k]; if (all[i] <= 0) continue; auto&f = feat[i]; I th = I(f[1])/I(8), G[4] = {th, I(f[2])/I(12), I(f[3])/I(12), I(f[4])/I(4)}, u = I(3)*lb*I(f[0])/I(12)+num(x[0])*(th-t);
      if (a > 0) { I C = (I(f[2])*(k1*W-I(1))+I(f[5])*k1*W+I(f[6])*k1/W+I(f[7])*k1)/I(12); for (int m = 0; m < 4; m++) if (x[1+m]) { I jr, gr; int f0 = 0; for (int d = 0; d < 4; d++) { jr += I(RW[m][d])*Jv[d]; gr += I(RW[m][d])*G[d]; f0 += RW[m][d]; } u += num(x[1+m])*(jr*C-gr+I(f0)*t*t); } }
      I av; for (int j : img[i]) av += L7[pre[j]]; B[k] = expi(u+av/I(48)); }
    for (int i = 0; i < n; i++) if (all[i] > 0) M[pre[i]] += I(mult[i])*B[orb[i]]; double mx = 0; for (int i = 0; i < n7; i++) if (premax[i] < q) mx = max(mx, (M[i]/S7[i]).h);
    I Z8, Z7; for (int e = 0; e < 13; e++) Z8 += I(cnt8[e])*powi(W, e); for (int e = 0; e < 10; e++) Z7 += I(cnt7[e])*powi(W, e); double low = (Z8/Z7).l; worst = min(worst, (logi(I(low))-logi(I(mx))).l); if (!(mx < low)) why.insert("inequality fails"); }
  if (!(num(end).l > w0.h)) why.insert("does not reach w0"); string s; for (auto&x : why) s += (s.empty() ? "" : ", ")+x;
  printf("RESULT program 2  q = %d  level %s  %d intervals  0 <= w <= %.7f  w0 = %.7f  smallest slack %.7f : %s\n", q, ts.c_str(), R, end/1e7, w0.h, worst, why.empty() ? "VERIFIED" : ("REFUSED ("+s+")").c_str()); fflush(stdout); return why.empty(); }
int main(int c, char**v) { green(); cube(); bool good = true; static const char*T[7] = {"1.4222", "1.4344", "1.4458", "1.4566", "1.4669", "1.4768", "1.4862"};
  if (pats.size() != 21147 || premax.size() != 4140) die("enumeration");                                                // Bell numbers B(9), B(8)
  for (int i = 1; i < c; i++) { string s = v[i]; if (s == "J") printf("J(0) in [%.10f, %.10f]  J(110) in [%.10f, %.10f]  J(111) in [%.10f, %.10f]\n", Jv[0].l-1e-10, Jv[0].h+1e-10, Jv[2].l-1e-10, Jv[2].h+1e-10, Jv[3].l-1e-10, Jv[3].h+1e-10);
    else if (s == "formula") { for (int q = 18; q < 25; q++) good &= formula(q, T[q-18], false, "0.258"); good &= formula(25, "1.63", true, "0.258"); }
    else if (s.rfind("formula:", 0) == 0) { size_t k = s.find(':', 8); if (k == string::npos) die("formula:q:w"); good &= formula(atoi(s.c_str()+8), s.substr(k+1), false); }
    else good &= certificate(v[i]); }
  printf("PROGRAM 2: %s\n", good ? "ALL VERIFIED" : "REFUSED"); return good ? 0 : 1; }
