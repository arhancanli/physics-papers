// Program 2: verifies a claims file with integers only (no floating point in any step of the proof).   usage: prog2 claims.txt [n]
// Numbers are intervals [lo,hi] of 128-bit integers in units of 2^-60; every operation rounds outwards and stops on overflow.
// (1) growth constant of 4x4 layers: colourings as arrays, 64-bit integers; (2) J(c): three-dimensional corner sums (Section 5);
// (3) the final inequality.  Floating point only proposes the test vector in (1) and prints numbers.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <string>
#include <vector>
#include <fstream>
#include <sstream>
#include <algorithm>
typedef __int128 Z; typedef long long L;
static const int S = 60; static const Z ONE = (Z)1 << S;
[[noreturn]] static void refuse(const std::string& w) { printf("RESULT program 2: REFUSED, %s\n", w.c_str()); exit(1); }
static void need(bool ok, const std::string& w) { if (!ok) refuse(w); }
static Z mulz(Z a, Z b) { Z r; if (__builtin_mul_overflow(a, b, &r)) refuse("overflow"); return r; }
static Z addz(Z a, Z b) { Z r; if (__builtin_add_overflow(a, b, &r)) refuse("overflow"); return r; }
static Z fdiv(Z a, Z b) { Z q = a / b, r = a % b; return (r != 0 && ((r < 0) != (b < 0))) ? q - 1 : q; }   // floor
static Z cdiv(Z a, Z b) { return -fdiv(-a, b); }                                                          // ceiling
struct I { Z lo, hi; };
static I rat(L p, L q) { Z a = mulz(p, ONE); return { fdiv(a, q), cdiv(a, q) }; }
static I operator+(I a, I b) { return { addz(a.lo, b.lo), addz(a.hi, b.hi) }; }
static I operator-(I a) { return { -a.hi, -a.lo }; }
static I operator-(I a, I b) { return a + (-b); }
static I operator*(I a, I b) {
  Z c[4] = { mulz(a.lo, b.lo), mulz(a.lo, b.hi), mulz(a.hi, b.lo), mulz(a.hi, b.hi) };
  return { fdiv(*std::min_element(c, c + 4), ONE), cdiv(*std::max_element(c, c + 4), ONE) };
}
static I inv(I b) { need(b.lo > 0, "division by an interval that is not positive"); Z t = (Z)1 << (2 * S); return { fdiv(t, b.hi), cdiv(t, b.lo) }; }
static I operator/(I a, I b) { return a * inv(b); }
static I n(L k) { return rat(k, 1); }
static double d(Z x) { return (double)x / std::pow(2.0, S); }
// atanh(z) = z + z^3/3 + ... for 0 <= z <= 1/2; after the term z^(2k+1)/(2k+1) the rest is at most z^(2k+3)/(1-z^2) <= (4/3) z^(2k+3)
static I atanhs(I z) {
  need(z.lo >= 0 && z.hi <= ONE / 2, "atanh argument"); I s = n(0), p = z, z2 = z * z;
  for (int k = 0; k < 40; k++) { s = s + p * rat(1, 2 * k + 1); p = p * z2; }
  s.hi = addz(s.hi, 2 * p.hi); return s;
}
static I ln(I x) {                                   // x >= 1: x = 2^m y with 1 <= y < 2, ln y = 2 atanh((y-1)/(y+1))
  need(x.lo >= ONE, "logarithm argument"); int m = 0; while ((x.lo >> m) >= 2 * ONE) m++;
  I y = { x.lo >> m, ((x.hi - 1) >> m) + 1 }; if (y.lo < ONE) y.lo = ONE;
  return n(2) * atanhs((y - n(1)) / (y + n(1))) + n(2 * m) * atanhs(rat(1, 3));
}
static I expo(I x) {                                 // 0 <= x <= 4, halved 4 times, Taylor, rest <= 2 * next term
  need(x.lo >= 0 && x.hi <= 4 * ONE, "exponential argument"); I y = x * rat(1, 16), s = n(1), t = n(1);
  for (int k = 1; k <= 24; k++) { t = t * y * rat(1, k); s = s + t; }
  s.hi = addz(s.hi, 2 * t.hi); for (int k = 0; k < 4; k++) s = s * s; return s;
}
static I pi_() {                                     // Machin: pi = 16 arctan(1/5) - 4 arctan(1/239), alternating series
  auto at = [](L q) { I s = n(0), p = rat(1, q); for (int k = 0; k < 40; k++) { I t = p * rat(1, 2 * k + 1); s = (k & 1) ? s - t : s + t; p = p * rat(1, q * q); } s.lo -= p.hi; s.hi += p.hi; return s; };
  return n(16) * at(5) - n(4) * at(239);
}
static I sine(I x) {                                 // 0 <= x <= 2, alternating series with falling terms after the second
  I s = n(0), t = x, x2 = x * x; for (int k = 0; k < 16; k++) { s = (k & 1) ? s - t : s + t; t = t * x2 * rat(1, (2 * k + 2) * (2 * k + 3)); }
  s.lo -= t.hi; s.hi += t.hi; return s;
}
struct R { L p, q; };
static R parse(const std::string& w) {               // "p/q" or a decimal, at most 12 digits
  need(!w.empty() && w.size() <= 14, "unreadable number " + w); size_t sl = w.find('/'), dot = w.find('.'); std::string a = w, b = "1";
  if (sl != std::string::npos) { a = w.substr(0, sl); b = w.substr(sl + 1); }
  else if (dot != std::string::npos) { a = w.substr(0, dot) + w.substr(dot + 1); b = "1" + std::string(w.size() - dot - 1, '0'); }
  for (auto* s : { &a, &b }) { need(!s->empty(), "unreadable number " + w); for (char ch : *s) need(ch >= '0' && ch <= '9', "unreadable or negative number " + w); }
  R r = { atoll(a.c_str()), atoll(b.c_str()) }; need(r.q > 0, "zero denominator"); return r;
}
struct Row { bool gauss; R K, a; std::string name; };
static void layers(R lam) {
  std::vector<std::vector<int>> st; std::vector<int> t(16);
  for (L code = 0; code < 43046721; code++) {        // all 3^16 words, tested one by one with early exit
    static int first = 1; if (first) { std::fill(t.begin(), t.end(), 0); first = 0; } else { int i = 0; while (t[i] == 2) t[i++] = 0; t[i]++; }
    bool ok = true; for (int r = 0; ok && r < 4; r++) for (int s = 0; ok && s < 4; s++) ok = t[4 * r + s] != t[4 * r + (s + 1) % 4] && t[4 * r + s] != t[4 * ((r + 1) % 4) + s];
    if (ok) st.push_back(t);
  }
  size_t N = st.size(); std::vector<std::vector<int>> nb(N);
  for (size_t a = 0; a < N; a++) for (size_t b = 0; b < N; b++) { bool ok = true; for (int i = 0; ok && i < 16; i++) ok = st[a][i] != st[b][i]; if (ok) nb[a].push_back((int)b); }
  std::vector<double> x(N, 1.0), y(N);
  for (int it = 0; it < 80; it++) { double m = 0; for (size_t a = 0; a < N; a++) { double s = 0; for (int b : nb[a]) s += x[b]; y[a] = s; m = std::max(m, s); } for (size_t a = 0; a < N; a++) x[a] = y[a] / m; }
  std::vector<L> v(N); for (size_t a = 0; a < N; a++) v[a] = std::max((L)1, (L)std::ldexp(x[a], 36));
  double big = 0; bool ok = true;                    // proof: (A v)_a <= lambda v_a for all a, in integers
  for (size_t a = 0; a < N; a++) { Z s = 0; for (int b : nb[a]) s += v[b]; ok = ok && mulz(s, lam.q) <= mulz(lam.p, v[a]); big = std::max(big, (double)s / (double)v[a]); }
  printf("layers: %zu colourings, largest quotient %.9f\n", N, big); need(ok, "growth constant not below the claim");
}
static void integral(R c, R claim, int m) {
  std::vector<Z> tl(m + 1), th(m + 1); I pi = pi_();
  for (int i = 0; i <= m; i++) {                     // tau_i = 1 - cos q_i = 2 sin^2(q_i/2), q_i = pi (i/m)^2
    I h = pi * rat((L)i * i, 2LL * m * m); if (h.lo < 0) h.lo = 0; I s = sine(h); if (s.lo < 0) s.lo = 0; I t = n(2) * s * s;
    tl[i] = std::max((Z)0, t.lo); th[i] = std::min(2 * ONE, t.hi); if (i == 0) tl[0] = th[0] = 0;
  }
  I cc = rat(c.p, c.q); const Z TWO = 2 * ONE; Z up = 0, lo = 0; L cells = 0;
  // (6 - sum tau)/(12 D) - c with D = tau1(2-tau2) + tau2(2-tau3) + tau3(2-tau1); all products are exact, D is cut to units of 2^-62
  auto value = [&](int i, int j, int k, bool upper) -> Z {
    const std::vector<Z>&a = upper ? tl : th, &b = upper ? th : tl;
    Z num = 6 * ONE - a[i] - a[j] - a[k], D = a[i] * (TWO - b[j]) + a[j] * (TWO - b[k]) + a[k] * (TWO - b[i]);    // below 2^124
    if (num <= 0) return 0;
    if (upper) { D >>= 58; need(D > 0, "grid too fine"); Z q = cdiv(num << 62, 12 * D) - cc.lo; return q > 0 ? q : 0; }
    D = (D >> 58) + 1; Z q = fdiv(num << 62, 12 * D) - cc.hi; return q > 0 ? q : 0;
  };
  for (int i = 0; i < m; i++) for (int j = 0; j <= i; j++) for (int k = 0; k <= j; k++) {   // F falls in every variable: stop at the first zero
    Z w = (Z)((i == j && j == k) ? 1 : (i == j || j == k) ? 3 : 6) * (2 * i + 1) * (2 * j + 1) * (2 * k + 1);
    lo = addz(lo, mulz(w, value(i + 1, j + 1, k + 1, false))); if (i == 0) continue;
    Z u = value(i, j, k, true); cells++; if (u == 0) break; up = addz(up, mulz(w, u));
  }
  Z m6 = 1; for (int k = 0; k < 6; k++) m6 *= m;
  I J = { fdiv(lo, m6), cdiv(up, m6) }; I dd = pi * rat(1, (L)m * m); J.hi = addz(J.hi, (dd / (n(9) * (n(1) - n(2) * dd))).hi);   // Lemma 5.1 (2); 1 - cos d <= d <= 2d
  printf("integral: n = %d, %lld cells, J in [%.9f, %.9f]\n", m, cells, d(J.lo), d(J.hi)); need(J.hi <= rat(claim.p, claim.q).lo, "J not below the claim");
}
static void final_(const Row& r, R c, R lam, R J) {
  I K = rat(r.K.p, r.K.q), P = ln(rat(lam.p, lam.q)) * rat(1, 16), half = K * rat(1, 2), ex = expo(half), ch = (ex + inv(ex)) * rat(1, 2); if (ch.lo < ONE) ch.lo = ONE;
  I e = (ln(n(2)) * rat(1, 2) + n(9) * half + n(3) * ln(ch) - P) / (n(6) * K); need(e.lo > ONE / 3, "entropy bound useless");
  I v = ex * ex - n(1), u = n(1) - e, w = inv(n(1) + v);
  I D = r.gauss ? n(3) / (n(2) * K) : rat(3, 2) * u + n(3) / (n(2) * v) * (u + e * w) + n(3) / (n(3) + v) * (e * w * rat(1, 2) - u * rat(1, 4));
  I a = (rat(3, 2) - n(18) * rat(c.p, c.q) * u) * rat(1, 2) - D * rat(J.p, J.q);
  printf("%s K = %s: eta >= %.7f, D <= %.7f, a >= %.6f\n", r.gauss ? "gauss" : "sharp", r.name.c_str(), d(e.lo), d(D.hi), d(a.lo));
  need(a.lo >= rat(r.a.p, r.a.q).hi, "atom not above the claim for K = " + r.name);
}
int main(int argc, char** argv) {
  need(argc >= 2, "no file"); std::ifstream f(argv[1]); need((bool)f, "file not found"); std::string line; R one[3]; bool have[3] = { false, false, false }; std::vector<Row> rows;
  const char* nm[3] = { "c", "lambda", "J" };
  while (std::getline(f, line)) {
    std::stringstream ss(line.substr(0, line.find('#'))); std::vector<std::string> w; std::string z; while (ss >> z) w.push_back(z); if (w.empty()) continue;
    bool hit = false; for (int i = 0; i < 3; i++) if (w[0] == nm[i]) { need(w.size() == 2 && !have[i], "bad or repeated line: " + line); one[i] = parse(w[1]); have[i] = hit = true; }
    if (!hit) { need((w[0] == "sharp" || w[0] == "gauss") && w.size() == 3, "bad line: " + line); rows.push_back({ w[0] == "gauss", parse(w[1]), parse(w[2]), w[1] }); }
  }
  need(have[0] && have[1] && have[2] && !rows.empty(), "incomplete file"); need(one[0].p > 0 && one[0].p < one[0].q && one[1].p >= one[1].q, "value outside the allowed range");
  for (auto& r : rows) { need(r.K.p > 0 && r.K.p <= 4 * r.K.q && r.a.p > 0, "value outside the allowed range"); final_(r, one[0], one[1], one[2]); }
  int m = argc > 2 ? atoi(argv[2]) : 1000; need(m >= 10 && m <= 2000, "grid size"); layers(one[1]); integral(one[0], one[2], m);
  printf("RESULT program 2: ALL CLAIMS VERIFIED\n"); return 0;
}
