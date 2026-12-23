// Program 1. Computer-assisted proof of the self-similar core collapse of a conducting gas (star clusters: n=0; dark
// matter: n=4).
//
// Unknowns: alpha, c and the values (m,R,u,l) at the nodes x_0<...<x_K.  R density, u velocity dispersion, m mass, l
// luminosity.
//     m' = x^2 R,   u' = -D,  D = l/(x^2 R u^n),   R'/R = -m/(x^2 u^2) + 2D/u,
//     l' = c [ (6-alpha)/2 x^2 R u^2 - (3-alpha)(m^2/x^2 - 5 m u D) ].
// Method: power series with remainder at the centre, validated Taylor steps between the nodes, an isolating block
// around the fixed point at infinity, and Krawczyk's test for the whole system.  Double precision, outward rounding
// by nextafter. Compile with -ffp-contract=off (no fused operations).  The function pow is used only to choose step
// sizes.
//
// The final comparisons in (I), (II), (III) are made in ordinary double arithmetic; the margins are larger than their
// rounding errors by many orders of magnitude.
//
// usage: collapse_krawczyk n start.txt proof|wide [file for the box [file for the block [file for the solution]]]
// box: the box of the pass UNIQ.  block: alpha-hat, mu_+, mu_-, the polynomials Y, F and the size of the end block of the
// first pass (LOC for "proof", UNIQ for "wide").  solution: enclosure of all node values found in that pass.
// Lines LOC: small end block (existence, narrow enclosures).  Lines UNIQ: large end block (uniqueness).
// The line RESULT ... ok=1 is printed only if every test has passed.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <map>
#include <array>
#include <algorithm>
#include <string>
using namespace std;
#ifndef CONTROL
#define CONTROL 0
#endif
// CONTROL 0: the model. 1: entropy coefficient 5 replaced by 4. 2: gravity 1 percent too strong in the integrator
// only. 3: fixed point at infinity 2 percent wrong. The versions 1, 2, 3 must be refused.
const double ENTROPY = CONTROL == 1 ? 4.0 : 5.0, HALF_FP = CONTROL == 3 ? 0.51 : 0.5;

// ===== 1. interval arithmetic in double precision, every operation rounded outwards by one unit =====
static inline double dn(double x) { return nextafter(x, -INFINITY); }
static inline double upd(double x) { return nextafter(x, INFINITY); }
struct I {
  double a, b;
  I(double x = 0) : a(x), b(x) {}
  I(double p, double q) : a(p), b(q) {}
};
static inline I operator+(I x, I y) { return I(dn(x.a + y.a), upd(x.b + y.b)); }
static inline I operator-(I x) { return I(-x.b, -x.a); }
static inline I operator-(I x, I y) { return I(dn(x.a - y.b), upd(x.b - y.a)); }
static inline I operator*(I x, I y) {
  if ((x.a == 0 && x.b == 0) || (y.a == 0 && y.b == 0)) return I(0.0);
  double p = x.a * y.a, q = x.a * y.b, r = x.b * y.a, s = x.b * y.b;
  return I(dn(min(min(p, q), min(r, s))), upd(max(max(p, q), max(r, s))));
}
static I inv(I x) {
  if (x.a <= 0 && x.b >= 0) { throw 1; }
  return I(dn(1 / x.b), upd(1 / x.a));
}
static inline I operator/(I x, I y) { return x * inv(y); }
static double mag(I x) { return max(fabs(x.a), fabs(x.b)); }
static double mid(I x) { return 0.5 * (x.a + x.b); }
static bool in(I x, I y) { return y.a <= x.a && x.b <= y.b; }
static I pm(double r) { return I(-r, r); }

// ===== 2. automatic differentiation: value and six partial derivatives, all intervals =====
const int ND = 6; // partials: m R u l alpha c
struct Du {
  I v;
  I d[ND];
  Du() {}
  Du(double x) : v(x) {}
  Du(I x) : v(x) {}
};
static Du operator+(const Du &x, const Du &y) {
  Du r;
  r.v = x.v + y.v;
  for (int i = 0; i < ND; i++) r.d[i] = x.d[i] + y.d[i];
  return r;
}
static Du operator-(const Du &x) {
  Du r;
  r.v = -x.v;
  for (int i = 0; i < ND; i++) r.d[i] = -x.d[i];
  return r;
}
static Du operator-(const Du &x, const Du &y) {
  Du r;
  r.v = x.v - y.v;
  for (int i = 0; i < ND; i++) r.d[i] = x.d[i] - y.d[i];
  return r;
}
static Du operator*(const Du &x, const Du &y) {
  Du r;
  r.v = x.v * y.v;
  for (int i = 0; i < ND; i++) r.d[i] = x.d[i] * y.v + x.v * y.d[i];
  return r;
}
static Du inv(const Du &x) {
  Du r;
  r.v = inv(x.v);
  I m = -(r.v * r.v);
  for (int i = 0; i < ND; i++) r.d[i] = x.d[i] * m;
  return r;
}
static Du mk(I v, int i) {
  Du r(v);
  if (i >= 0) r.d[i] = I(1.0);
  return r;
}
typedef vector<Du> Ser;
static Du cv(const Ser &a, const Ser &b, int k) {
  Du t = a[0] * b[k];
  for (int i = 1; i <= k; i++) t = t + a[i] * b[k - i];
  return t;
}
static Du grav(const Du &x) { return CONTROL == 2 ? Du(1.01) * x : x; }

// ===== 3. the differential equations and their Taylor coefficients =====
static int nn; // conductivity exponent n
struct St {
  Du m, R, u, l;
};
static Du half(0.5);
static St rhs(I x, const St &s, const Du &al, const Du &c) {
  I x2 = x * x, ix2 = inv(x2);
  Du iu = inv(s.u), un(1.0);
  if (nn == 4) {
    Du t = iu * iu;
    un = t * t;
  }
  Du D = s.l * Du(ix2) * inv(s.R) * un;
  St r;
  r.m = Du(x2) * s.R;
  r.u = -D;
  Du mi = s.m * Du(ix2);
  r.R = s.R * (Du(2.0) * D * iu - grav(mi * iu * iu));
  r.l = c * ((Du(6.0) - al) * half * (Du(x2) * (s.R * (s.u * s.u))) -
             (Du(3.0) - al) * (s.m * mi - Du(ENTROPY) * (s.m * s.u) * D));
  return r;
}
static void tay(I x, const St &s, const Du &al, const Du &c, int N, Ser &m, Ser &R, Ser &u, Ser &l) {
  m.assign(1, s.m);
  R.assign(1, s.R);
  u.assign(1, s.u);
  l.assign(1, s.l);
  Ser x2(N + 1), ix(N + 1), ix2(N + 1);
  x2[0] = Du(x * x);
  if (N >= 1) x2[1] = Du(I(2.0) * x);
  if (N >= 2) x2[2] = Du(1.0);
  I xi = inv(x), p = xi;
  for (int k = 0; k <= N; k++) {
    ix[k] = Du(k % 2 ? -p : p);
    p = p * xi;
  }
  for (int k = 0; k <= N; k++) ix2[k] = cv(ix, ix, k);
  Ser iR, iu, iu2, un, ru, li, D, Di, mi, Vx, E, u2, Ru2, mu, G;
  Du iR0 = inv(s.R), iu0 = inv(s.u);
  Du c1 = (Du(6.0) - al) * half, c2 = Du(3.0) - al;
  for (int k = 0; k < N; k++) {
    if (k == 0) {
      iR.push_back(iR0);
      iu.push_back(iu0);
    } else {
      Du t = R[1] * iR[k - 1], q = u[1] * iu[k - 1];
      for (int j = 2; j <= k; j++) {
        t = t + R[j] * iR[k - j];
        q = q + u[j] * iu[k - j];
      }
      iR.push_back(-(iR0 * t));
      iu.push_back(-(iu0 * q));
    }
    iu2.push_back(cv(iu, iu, k));
    if (nn == 4) un.push_back(cv(iu2, iu2, k));
    else un.push_back(Du(k == 0 ? 1.0 : 0.0));
    ru.push_back(nn == 4 ? cv(iR, un, k) : iR[k]);
    li.push_back(cv(l, ix2, k));
    D.push_back(cv(li, ru, k));
    Di.push_back(cv(D, iu, k));
    mi.push_back(cv(m, ix2, k));
    Vx.push_back(cv(mi, iu2, k));
    E.push_back(Du(2.0) * Di[k] - grav(Vx[k]));
    u2.push_back(cv(u, u, k));
    Ru2.push_back(cv(R, u2, k));
    mu.push_back(cv(m, u, k));
    Du a = x2[0] * R[k], b = x2[0] * Ru2[k];
    for (int j = 1; j <= min(k, 2); j++) {
      a = a + x2[j] * R[k - j];
      b = b + x2[j] * Ru2[k - j];
    }
    Du g = c1 * b - c2 * (cv(m, mi, k) - Du(ENTROPY) * cv(mu, D, k));
    Du q(inv(I(k + 1.0)));
    m.push_back(q * a);
    u.push_back(-(q * D[k]));
    R.push_back(q * cv(R, E, k));
    l.push_back(q * (c * g));
  }
}

// ===== 4. one validated step: enclosure over the step, Taylor polynomial of order 20, Lagrange remainder =====
// smallest l/(largest l) and largest d ln(rho)/d ln x over all steps; margin of the monotonicity test on the first
// piece
static double gz = 1e9, gdens = -1e9, gcen = 1e9;
static long steps = 0;
static I hullz(I x, double h) { return I(dn(min(0.0, h * x.a)), upd(max(0.0, h * x.b))); }
static bool one(I x, const St &s, const Du &al, const Du &c, double h, int N, St &out) {
  I X(x.a, upd(x.b + h));
  const Du *S[4] = {&s.m, &s.R, &s.u, &s.l};
  St W;
  Du *Wp[4] = {&W.m, &W.R, &W.u, &W.l};
  auto grow = [&](const St &F, double f) {
    const Du *Fp[4] = {&F.m, &F.R, &F.u, &F.l};
    for (int i = 0; i < 4; i++) {
      auto g = [&](I y, I q) {
        I t = y + hullz(q, h * f);
        double e = 0.05 * (t.b - t.a) + 1e-15 * mag(t) + 1e-300;
        return I(t.a - e, t.b + e);
      };
      Wp[i]->v = g(S[i]->v, Fp[i]->v);
      for (int j = 0; j < ND; j++) Wp[i]->d[j] = g(S[i]->d[j], Fp[i]->d[j]);
    }
  };
  try {
    grow(rhs(X, s, al, c), 1.2);
    bool ok = false;
    for (int it = 0; it < 8 && !ok; it++) {
      St F = rhs(X, W, al, c);
      const Du *Fp[4] = {&F.m, &F.R, &F.u, &F.l};
      ok = true;
      for (int i = 0; i < 4 && ok; i++) {
        if (!in(S[i]->v + hullz(Fp[i]->v, h), Wp[i]->v)) ok = false;
        for (int j = 0; j < ND; j++)
          if (!in(S[i]->d[j] + hullz(Fp[i]->d[j], h), Wp[i]->d[j])) ok = false;
      }
      if (!ok) grow(F, 1.1);
    }
    if (!ok) return false;
    Ser a[4], b[4];
    tay(x, s, al, c, N - 1, a[0], a[1], a[2], a[3]);
    tay(X, W, al, c, N, b[0], b[1], b[2], b[3]);
    Du *O[4] = {&out.m, &out.R, &out.u, &out.l};
    Du H(h);
    for (int i = 0; i < 4; i++) {
      Du t = b[i][N];
      for (int k = N - 1; k >= 0; k--) t = t * H + a[i][k];
      *O[i] = t;
    }
    I Hh(0.0, h);
    auto tight = [&](int i) {
      I t = b[i][N].v;
      for (int k = N - 1; k >= 0; k--) t = t * Hh + a[i][k].v;
      return t;
    };
    W.m.v = tight(0);
    W.R.v = tight(1);
    W.u.v = tight(2);
    W.l.v = tight(3);
    I z = W.l.v;
    gz = min(gz, z.a > 0 ? z.a / z.b : -1.0);
    I D = W.l.v / (X * X * W.R.v) * (nn == 4 ? inv(W.u.v * W.u.v * W.u.v * W.u.v) : I(1.0));
    I de = I(2.0) * D / W.u.v - W.m.v / (X * X * W.u.v * W.u.v);
    gdens = max(gdens, (X * de).b);
    steps++;
    return true;
  } catch (int) { return false; }
}
static bool flow(double x0, double x1, St s, const Du &al, const Du &c, St &out) {
  double x = x0;
  while (x < x1) {
    double Q = mid(c.v) * x * x * (nn == 4 ? pow(mid(s.u.v), -3) : mid(s.u.v));
    double h = x * min(0.025, 0.07 / Q);
    if (x + h > x1 || x1 - x < 1.3 * h) h = x1 - x;
    while (true) {
      double xn = x + h;
      if (xn > x1) xn = x1;
      double hh = xn - x; /* exact by Sterbenz when xn<=2x */
      St o;
      if (one(I(x), s, al, c, hh, 20, o)) {
        s = o;
        x = xn;
        break;
      }
      h /= 2;
      if (h < 1e-7 * x) return false;
    }
  }
  out = s;
  return true;
}

// ===== 5. the centre: polynomials in t=x^2 on [0,T0] plus t^(NC+1)*[remainder], mapped into themselves by the integral equations =====
const int NC = 14;
static double T0;
struct TM {
  Du p[NC + 1];
  Du r;
};
static I T01() { return I(0.0, T0); }
static Du tp(int k) {
  I t(1.0);
  for (int i = 0; i < k; i++) t = t * T01();
  return Du(t);
}
static TM add(const TM &a, const TM &b, double s = 1) {
  TM r;
  for (int i = 0; i <= NC; i++) r.p[i] = a.p[i] + Du(s) * b.p[i];
  r.r = a.r + Du(s) * b.r;
  return r;
}
static TM mulT(const TM &a, const TM &b) {
  TM r;
  for (int i = 0; i <= NC; i++) {
    r.p[i] = a.p[0] * b.p[i];
    for (int j = 1; j <= i; j++) r.p[i] = r.p[i] + a.p[j] * b.p[i - j];
  }
  Du rem = a.r * b.r * tp(NC + 1);
  for (int i = 0; i <= NC; i++) rem = rem + (a.r * b.p[i] + b.r * a.p[i]) * tp(i);
  for (int k = NC + 1; k <= 2 * NC; k++) {
    Du t(0.0);
    for (int j = k - NC; j <= NC; j++) t = t + a.p[j] * b.p[k - j];
    rem = rem + t * tp(k - NC - 1);
  }
  r.r = rem;
  return r;
}
static TM scal(const TM &a, const Du &s) {
  TM r;
  for (int i = 0; i <= NC; i++) r.p[i] = a.p[i] * s;
  r.r = a.r * s;
  return r;
}
static TM invT(const TM &a) { // q=1/a: polynomial part q, then 1/a=q+(1-a q)/a
  TM q;
  Du i0 = inv(a.p[0]);
  q.p[0] = i0;
  for (int k = 1; k <= NC; k++) {
    Du t = a.p[1] * q.p[k - 1];
    for (int j = 2; j <= k; j++) t = t + a.p[j] * q.p[k - j];
    q.p[k] = -(i0 * t);
  }
  q.r = Du(0.0);
  TM e = mulT(a, q);
  Du A = a.r * tp(NC + 1);
  for (int k = 0; k <= NC; k++) A = A + a.p[k] * tp(k);
  q.r = -(e.r) * inv(A);
  return q;
} // coefficients 1..NC of a q vanish identically, coefficient 0 is 1
static TM ints(const TM &a) {
  TM r;
  r.p[0] = Du(0.0);
  for (int k = 0; k < NC; k++) r.p[k + 1] = a.p[k] * Du(inv(I(k + 1.0)));
  r.r = (a.p[NC]) * Du(inv(I(NC + 1.0))) + a.r * Du(inv(I(NC + 2.0))) * Du(T01());
  return r;
}
static TM w3(const TM &a) {
  TM r;
  for (int k = 0; k <= NC; k++) r.p[k] = a.p[k] * Du(inv(I(2.0 * k + 3)));
  r.r = a.r * Du(inv(I(2.0 * NC + 5)));
  return r;
} // x^-3 int_0^x y^2 a(y^2) dy
static TM tmul(const TM &a) {
  TM r;
  r.p[0] = Du(0.0);
  for (int k = 0; k < NC; k++) r.p[k + 1] = a.p[k];
  r.r = a.p[NC] + a.r * Du(T01());
  return r;
}
static TM cst(double x) {
  TM r;
  for (int i = 0; i <= NC; i++) r.p[i] = Du(0.0);
  r.p[0] = Du(x);
  r.r = Du(0.0);
  return r;
}
struct C4 {
  TM R, u, L;
};
static C4 pic(const C4 &y, const Du &al, const Du &c, TM &M) {
  TM iR = invT(y.R), iu = invT(y.u), iu2 = mulT(iu, iu), un = nn == 4 ? mulT(iu2, iu2) : cst(1.0);
  M = w3(y.R);
  TM K = mulT(mulT(y.L, iR), un);
  C4 o;
  o.u = add(cst(1.0), scal(ints(K), Du(-0.5)));
  TM Pp = add(cst(1.0), scal(ints(mulT(M, y.R)), Du(-0.5)));
  o.R = mulT(Pp, iu2);
  TM u2 = mulT(y.u, y.u);
  TM g = add(scal(mulT(y.R, u2), (Du(6.0) - al) * half),
             scal(tmul(add(mulT(M, M), scal(mulT(mulT(M, K), y.u), Du(5.0)), -1)), Du(3.0) - al), -1);
  o.L = scal(w3(g), c);
  return o;
}
static bool centre(const Du &al, const Du &c, double x0, St &s) {
  T0 = upd(x0 * x0);
  C4 y;
  y.R = cst(1.0);
  y.u = cst(1.0);
  y.L = scal(cst(1.0), c);
  TM M;
  for (int it = 0; it < 2 * NC + 8; it++) {
    y = pic(y, al, c, M);
    if (it < 2 * NC + 4) {
      y.R.r = Du(0.0);
      y.u.r = Du(0.0);
      y.L.r = Du(0.0);
    }
  }
  for (int it = 0; it < 25; it++) {
    C4 z = y;
    TM *q[3] = {&z.R, &z.u, &z.L};
    for (auto t : q) {
      auto e = [](I v) {
        double w = 0.2 * mag(v) + 1e-18;
        return I(v.a - w, v.b + w);
      };
      auto e2 = [](I v) {
        double w = 1e-15 * mag(v) + 1e-22;
        return I(v.a - w, v.b + w);
      };
      t->r.v = e(t->r.v);
      for (int j = 0; j < ND; j++) t->r.d[j] = e(t->r.d[j]);
      for (int k = 0; k <= NC; k++) {
        t->p[k].v = e2(t->p[k].v);
        for (int j = 0; j < ND; j++) t->p[k].d[j] = e2(t->p[k].d[j]);
      }
    }
    C4 o = pic(z, al, c, M);
    TM *a[3] = {&o.R, &o.u, &o.L};
    bool ok = true;
    for (int i = 0; i < 3; i++) {
      auto chk = [&](const Du &p, const Du &w) {
        if (!in(p.v, w.v)) ok = false;
        for (int j = 0; j < ND; j++)
          if (!in(p.d[j], w.d[j])) ok = false;
      };
      chk(a[i]->r, q[i]->r);
      for (int k = 0; k <= NC; k++) chk(a[i]->p[k], q[i]->p[k]);
    }
    if (ok) {
      C4 f = o;
      TM MM = w3(f.R);
      I t = I(x0) * I(x0);
      auto ev = [&](const TM &a) {
        Du T(t);
        Du pw(1.0), sum(0.0);
        for (int k = 0; k <= NC; k++) {
          sum = sum + a.p[k] * pw;
          pw = pw * T;
        }
        return sum + a.r * pw;
      };
      I x3 = I(x0) * t;
      s.R = ev(f.R);
      s.u = ev(f.u);
      s.m = ev(MM) * Du(x3);
      s.l = ev(f.L) * Du(x3);
      Du lm = f.L.p[0];
      for (int k = 1; k <= NC; k++) lm = lm + f.L.p[k] * tp(k);
      lm = lm + f.L.r * tp(NC + 1);
      if (!(lm.v.a > 0)) return false;
      // density decreases on (0,x0]: R >= q=R(x0)u(x0)^2 there, so m/x^3 >= q/3, and this must exceed 2 (l/x^3)
      // u^(1-n)/R
      I q = s.R.v * s.u.v * s.u.v, ql(q.a), un1 = nn == 4 ? inv(s.u.v * s.u.v * s.u.v) : I(1.0);
      I ratio = ql * ql * inv(I(6.0) * I(lm.v.b) * un1);
      gcen = min(gcen, ratio.a);
      return true;
    }
    y = o;
  }
  return false;
}

// ===== 6. the end block: polynomials in (eps, sigma, eta, psi); d[4] of a coefficient is its derivative in alpha =====
typedef array<int, 4> Mo;
template <class T> struct Po {
  map<Mo, T> c;
};
static int TRU = -1;
template <class T> Po<T> operator+(const Po<T> &a, const Po<T> &b) {
  Po<T> r = a;
  for (auto &k : b.c) {
    auto it = r.c.find(k.first);
    if (it == r.c.end()) r.c[k.first] = k.second;
    else it->second = it->second + k.second;
  }
  return r;
}
template <class T> Po<T> sc(const Po<T> &a, const T &s) {
  Po<T> r;
  for (auto &k : a.c) r.c[k.first] = k.second * s;
  return r;
}
template <class T> Po<T> operator-(const Po<T> &a, const Po<T> &b) { return a + sc(b, T(-1.0)); }
template <class T> Po<T> operator*(const Po<T> &a, const Po<T> &b) {
  Po<T> r;
  for (auto &k : a.c)
    for (auto &l : b.c) {
      Mo m;
      for (int i = 0; i < 4; i++) m[i] = k.first[i] + l.first[i];
      if (TRU >= 0 && m[0] + m[1] > TRU) continue;
      T v = k.second * l.second;
      auto it = r.c.find(m);
      if (it == r.c.end()) r.c[m] = v;
      else it->second = it->second + v;
    }
  return r;
}
template <class T> Po<T> df(const Po<T> &a, int i) {
  Po<T> r;
  for (auto &k : a.c)
    if (k.first[i]) {
      Mo m = k.first;
      m[i]--;
      r.c[m] = k.second * T((double)k.first[i]);
    }
  return r;
}
template <class T> Po<T> Vr(int i) {
  Po<T> r;
  Mo m{0, 0, 0, 0};
  m[i] = 1;
  r.c[m] = T(1.0);
  return r;
}
template <class T> Po<T> Cs(const T &x) {
  Po<T> r;
  r.c[Mo{0, 0, 0, 0}] = x;
  return r;
}
static double recip(double x) { return 1 / x; }
static Du recip(const Du &x) { return inv(x); }
struct Eg {
  double lp, lm, mp, mm;
}; // left eigenvectors (1,mp),(1,mm)
static Eg eig(double a) {
  double w0 = 3 - a, V0 = 2 * a - 2, k = (6 - a) / (10 * w0);
  double A = -w0 * (1 + 2 * k), B = -.6 * w0, C = V0 * (1 - 2 * k), D = .4 * V0;
  double t = A + D, de = A * D - B * C, q = sqrt(t * t - 4 * de);
  Eg e;
  e.lp = (t + q) / 2;
  e.lm = (t - q) / 2;
  e.mp = (e.lp - A) / C;
  e.mm = (e.lm - A) / C;
  return e;
}
template <class T> struct Sy {
  Po<T> P, S, sd, mu, w, z, q;
};
template <class T> Sy<T> sys(const T &al, const Eg &e, const Po<T> &Y, const Po<T> &F, bool full) {
  double be = 1 - nn;
  T w0 = T(3.0) - al, V0 = T(2.0) * al - T(2.0), z0 = (al - T(2.0)) * T(HALF_FP), s6 = (T(6.0) - al) * T(0.5),
    psi0 = w0 * z0 * (T(1.0) - V0 + T(be) * z0);
  Po<T> ep = Vr<T>(0), sg = Vr<T>(1);
  Po<T> eta = Y, psi = Cs(psi0) + F;
  if (full) {
    eta = eta + Vr<T>(2);
    psi = psi + Vr<T>(3);
  }
  T dm = recip(T(e.mp) - T(e.mm));
  Po<T> B = sc(eta - sg, dm), A = eta - sc(B, T(e.mp));
  Po<T> w = Cs(w0) + A, V = Cs(V0) + B;
  T i5 = recip(T(5.0) * w0);
  Po<T> ze = sc(sc(B, w0) - sc(A, s6) + ep * psi, i5);
  Po<T> z = Cs(z0) + ze, one = Cs(T(1.0)); // (3-a)V0-(6-a)(3-a)/2=5(3-a)z0
  Po<T> wd = w * (sc(ze, T(2.0)) - B - A), Vd = V * (A + sc(ze, T(2.0))), mu = Cs(T(2.0)) - sc(z, T(be));
  Po<T> ed = wd + sc(Vd, T(e.mp)), sd = wd + sc(Vd, T(e.mm));
  Po<T> epd = sc(ep * mu, T(-1.0));
  Sy<T> r;
  r.P = ed - df(Y, 0) * epd - df(Y, 1) * sd;
  Po<T> g = z * (one - V + sc(z, T(be)));
  r.S = sc(psi, T(5.0) * w0) +
        w * (ep * mu * psi + sc(wd, s6) - sc(Vd, w0) - sc(g, T(5.0) * w0) - ep * (df(F, 0) * epd + df(F, 1) * sd));
  r.sd = sd;
  r.mu = mu;
  r.w = w;
  r.z = z;
  r.q = sc(z, T(2.0)) - V;
  return r;
}
static void manif(double al, const Eg &e, int d, Po<double> &Y, Po<double> &F) {
  TRU = d;
  double mu0 = 2 - (1 - nn) * (al - 2) / 2;
  for (int it = 0; it < 2 * d + 4; it++) {
    Sy<double> s = sys<double>(al, e, Y, F, false);
    for (auto &k : s.P.c) {
      int i = k.first[0], j = k.first[1];
      if (i + j > 0) {
        Po<double> t;
        t.c[k.first] = -k.second / (e.lp + i * mu0 - j * e.lm);
        Y = Y + t;
      }
    }
    for (auto &k : s.S.c) {
      int i = k.first[0], j = k.first[1];
      if (i + j > 0) {
        Po<double> t;
        t.c[k.first] = -k.second / (5 * (3 - al));
        F = F + t;
      }
    }
  }
  TRU = -1;
}
static double up_(double x) { return upd(x); }
static double supP(const Po<Du> &p, const double *B, int which, const Mo *sk = 0) {
  double t = 0;
  for (auto &k : p.c) {
    if (sk && k.first == *sk) continue;
    double u = which < 0 ? mag(k.second.v) : mag(k.second.d[which]);
    for (int i = 0; i < 4; i++)
      for (int j = 0; j < k.first[i]; j++) u = up_(u * B[i]);
    t = up_(t + u);
  }
  return t;
}

// ===== 7. main: Newton, Krawczyk test on all nodes, isolation, convergence, uniqueness =====
int main(int argc, char **argv) {
  if (argc < 4) {
    printf("usage: collapse_krawczyk n start.txt proof|wide [box file [block file [solution file]]]   (n = 0 or 4)\n");
    return 1;
  }
  nn = atoi(argv[1]);
  if (nn != 0 && nn != 4) return 1;
  bool wide = string(argv[3]) == "wide";
  FILE *f = fopen(argv[2], "r");
  if (!f) return 1;
  const double r1 = 3e-10, r2 = 3e-3;
  const int dm = 8;
  double al, c;
  int K;
  if (fscanf(f, "%lf %lf %d", &al, &c, &K) != 3) return 1;
  vector<double> X(K + 1);
  int NU = 2 + 4 * (K + 1);
  vector<double> U(NU);
  U[0] = al;
  U[1] = c;
  for (int i = 0; i <= K; i++)
    if (fscanf(f, "%lf %lf %lf %lf %lf", &X[i], &U[2 + 4 * i], &U[3 + 4 * i], &U[4 + 4 * i], &U[5 + 4 * i]) != 5)
      return 1;
  printf("START program1 n=%d %s K=%d x0=%g xend=%g r1=%g r2=%g d=%d\n", nn, wide ? "wide" : "proof", K, X[0], X[K],
         r1, r2, dm);
  fflush(stdout);
  Eg eg;
  Po<double> Yd, Fd;
  Po<Du> Y, F;
  typedef vector<vector<I>> Mat;
  typedef vector<vector<double>> MD;
  double XE = X[K];
  auto endm = [&](const vector<I> &u, bool nodal, Du *E) {
    Du v[4];
    for (int i = 0; i < 4; i++) v[i] = mk(u[2 + 4 * K + i], nodal ? i : -1);
    Du a = mk(u[0], nodal ? 4 : -1), cc = mk(u[1], nodal ? 5 : -1);
    Du x((I(XE))), x2 = x * x;
    Du iu = inv(v[2]);
    Du w = x2 * x * v[1] * inv(v[0]), V = v[0] * inv(x) * iu * iu,
       z = v[3] * inv(x) * inv(v[1]) * iu * (nn == 4 ? iu * iu * iu * iu : Du(1.0)),
       Q = cc * x2 * (nn == 4 ? iu * iu * iu : v[2]);
    Du w0 = Du(3.0) - a, A = w - w0, B = V - (Du(2.0) * a - Du(2.0));
    Du eta = A + Du(eg.mp) * B, sg = A + Du(eg.mm) * B, ep = inv(Q), z0 = (a - Du(2.0)) * half,
       V0 = Du(2.0) * a - Du(2.0), b((double)(1 - nn));
    Du psi = Q * ((Du(6.0) - a) * half * w - w0 * (V - Du(5.0) * z)), ps0 = w0 * z0 * (Du(1.0) - V0 + b * z0);
    auto ev = [&](const Po<Du> &p) {
      Du t(0.0);
      for (auto &k : p.c) {
        Du q = Du(k.second.v);
        for (int j = 0; j < k.first[0]; j++) q = q * ep;
        for (int j = 0; j < k.first[1]; j++) q = q * sg;
        t = t + q;
      }
      return t;
    };
    E[0] = eta - ev(Y);
    E[1] = psi - ps0 - ev(F);
    E[2] = sg;
    E[3] = ep;
  };
  auto sysF = [&](const vector<I> &u, vector<I> &Fv, Mat &J) -> bool {
    Fv.assign(NU, I(0.0));
    J.assign(NU, vector<I>(NU, I(0.0)));
    Du a = mk(u[0], 4), cc = mk(u[1], 5);
    St s;
    if (!centre(a, cc, X[0], s)) {
      printf(" centre failed\n");
      return false;
    }
    const Du *S0[4] = {&s.m, &s.R, &s.u, &s.l};
    for (int i = 0; i < 4; i++) {
      Fv[i] = u[2 + i] - S0[i]->v;
      J[i][2 + i] = I(1.0);
      J[i][0] = -S0[i]->d[4];
      J[i][1] = -S0[i]->d[5];
    }
    for (int k = 0; k < K; k++) {
      St y, o;
      y.m = mk(u[2 + 4 * k], 0);
      y.R = mk(u[3 + 4 * k], 1);
      y.u = mk(u[4 + 4 * k], 2);
      y.l = mk(u[5 + 4 * k], 3);
      if (!flow(X[k], X[k + 1], y, a, cc, o)) {
        printf(" flow failed seg %d\n", k);
        return false;
      }
      const Du *O[4] = {&o.m, &o.R, &o.u, &o.l};
      for (int i = 0; i < 4; i++) {
        int r = 4 + 4 * k + i;
        Fv[r] = u[6 + 4 * k + i] - O[i]->v;
        J[r][6 + 4 * k + i] = I(1.0);
        for (int j = 0; j < 4; j++) J[r][2 + 4 * k + j] = -O[i]->d[j];
        J[r][0] = -O[i]->d[4];
        J[r][1] = -O[i]->d[5];
      }
    }
    Du E[4];
    endm(u, true, E);
    for (int m = 0; m < 2; m++) {
      int r = NU - 2 + m;
      Fv[r] = E[m].v;
      for (int j = 0; j < 4; j++) J[r][2 + 4 * K + j] = E[m].d[j];
      J[r][0] = E[m].d[4];
      J[r][1] = E[m].d[5];
    }
    return true;
  };
  auto inverse = [&](const Mat &J) -> MD {
    int n = NU;
    MD a(n, vector<double>(2 * n, 0.0));
    for (int i = 0; i < n; i++) {
      for (int j = 0; j < n; j++) a[i][j] = mid(J[i][j]);
      a[i][n + i] = 1;
    }
    for (int i = 0; i < n; i++) {
      int p = i;
      for (int r = i; r < n; r++)
        if (fabs(a[r][i]) > fabs(a[p][i])) p = r;
      swap(a[i], a[p]);
      double q = 1 / a[i][i];
      for (auto &v : a[i]) v *= q;
      for (int r = 0; r < n; r++)
        if (r != i && a[r][i] != 0) {
          double g = a[r][i];
          for (int j = i; j < 2 * n; j++) a[r][j] -= g * a[i][j];
        }
    }
    MD C(n, vector<double>(n));
    for (int i = 0; i < n; i++)
      for (int j = 0; j < n; j++) C[i][j] = a[i][n + j];
    return C;
  };
  double alhat = 0; // the fixed number alpha-hat of the coordinates
  auto setEB = [&]() {
    alhat = U[0];
    eg = eig(U[0]);
    Yd.c.clear();
    Fd.c.clear();
    manif(U[0], eg, dm, Yd, Fd);
    Y.c.clear();
    F.c.clear();
    for (auto &k : Yd.c)
      if (k.first[0] + k.first[1] > 0) Y.c[k.first] = Du(k.second);
    for (auto &k : Fd.c)
      if (k.first[0] + k.first[1] > 0) F.c[k.first] = Du(k.second);
  };
  setEB();
  vector<I> Fv;
  Mat J;
  MD C;
  for (int it = 0; it < 8; it++) {
    vector<I> u(NU);
    for (int i = 0; i < NU; i++) u[i] = I(U[i]);
    if (!sysF(u, Fv, J)) return 2;
    C = inverse(J);
    double mx = 0;
    for (int i = 0; i < NU; i++) {
      double t = 0;
      for (int j = 0; j < NU; j++) t += C[i][j] * mid(Fv[j]);
      U[i] -= t;
      mx = max(mx, fabs(t) / (1e-3 + fabs(U[i])));
    }
    printf(" newton %d %.2e alpha %.15g c %.15g\n", it, mx, U[0], U[1]);
    fflush(stdout);
    if (it == 1) setEB();
    if (it > 2 && mx < 1e-12) break;
  }
  if (wide) U[0] += 0.0028235; /* centre of the box in alpha: about 2.2092 for n=0 */
  bool allok = true;
  for (int pass = wide ? 1 : 0; pass < 2; pass++) {
    double r = pass ? r2 : r1, rp = 0.5 * r;
    vector<I> u0(NU);
    for (int i = 0; i < NU; i++) u0[i] = I(U[i]);
    if (!sysF(u0, Fv, J)) return 2;
    C = inverse(J);
    vector<I> G = Fv;
    G[NU - 2] = G[NU - 2] - pm(r);
    G[NU - 1] = G[NU - 1] - pm(rp);
    vector<I> dl(NU);
    vector<double> rd(NU);
    for (int i = 0; i < NU; i++) {
      I t(0.0);
      for (int j = 0; j < NU; j++) t = t + I(C[i][j]) * G[j];
      dl[i] = t;
      rd[i] = 1.3 * mag(t) + 1e-16 * fabs(U[i]) + 1e-300;
    }
    bool ok = false;
    Mat Rm;
    vector<I> box(NU), KU(NU);
    for (int it = 0; it < 6 && !ok; it++) {
      for (int i = 0; i < NU; i++) box[i] = I(U[i]) + pm(rd[i]);
      vector<I> dum;
      if (!sysF(box, dum, J)) break;
      Rm.assign(NU, vector<I>(NU));
      for (int i = 0; i < NU; i++)
        for (int j = 0; j < NU; j++) {
          I t(i == j ? 1.0 : 0.0);
          for (int k = 0; k < NU; k++)
            if (!(J[k][j].a == 0 && J[k][j].b == 0)) t = t - I(C[i][k]) * J[k][j];
          Rm[i][j] = t;
        }
      ok = true;
      vector<double> nr(NU);
      for (int i = 0; i < NU; i++) {
        I t = -dl[i];
        for (int j = 0; j < NU; j++) t = t + Rm[i][j] * pm(rd[j]);
        KU[i] = I(U[i]) + t;
        nr[i] = mag(t);
        if (!(nr[i] < rd[i])) ok = false;
      }
      if (!ok)
        for (int i = 0; i < NU; i++) rd[i] = 1.3 * nr[i] + 1e-300;
    }
    if (!ok) {
      printf("%s Krawczyk FAILED r=%g\n", pass ? "UNIQ" : "LOC", r);
      allok = false;
      continue;
    }
    if (pass && argc > 4) {
      FILE *g = fopen(argv[4], "w");
      fprintf(g, "# box of the uniqueness statement, n=%d %s: midpoint and radius (rounded down)\n", nn, wide ? "wide" : "proof");
      fprintf(g, "alpha %.17g %.6g\nc %.17g %.6g\n", U[0], 0.9999 * rd[0], U[1], 0.9999 * rd[1]);
      const char *nm[4] = {"m", "R", "u", "l"};
      for (int k = 0; k <= K; k++)
        for (int i = 0; i < 4; i++)
          fprintf(g, "%s(%.17g) %.17g %.6g\n", nm[i], X[k], U[2 + 4 * k + i], 0.9999 * rd[2 + 4 * k + i]);
      fclose(g);
    }
    vector<array<I, 2>> S(NU);
    bool sok = false;
    for (int i = 0; i < NU; i++)
      for (int m = 0; m < 2; m++) S[i][m] = I(C[i][NU - 2 + m]) + pm(0.5 * fabs(C[i][NU - 2 + m]) + rd[i] / r);
    for (int it = 0; it < 20 && !sok; it++) {
      sok = true;
      vector<array<I, 2>> N(NU);
      for (int i = 0; i < NU; i++)
        for (int m = 0; m < 2; m++) {
          I t(C[i][NU - 2 + m]);
          for (int j = 0; j < NU; j++) t = t + Rm[i][j] * S[j][m];
          N[i][m] = t;
          if (!in(t, S[i][m])) sok = false;
        }
      for (int i = 0; i < NU; i++)
        for (int m = 0; m < 2; m++) {
          double e = sok ? 0 : 0.3 * (N[i][m].b - N[i][m].a) + 1e-300;
          S[i][m] = I(N[i][m].a - e, N[i][m].b + e);
        }
    }
    Du E[4];
    endm(KU, false, E);
    I A = KU[0];
    printf("%s r=%g alpha [%.17g,%.17g] c [%.17g,%.17g] c1 [%.13g,%.13g] c2 [%.13g,%.13g] sig %.4g eps %.4g box rad "
           "alpha %.2g c %.2g deriv %d\n",
           pass ? "UNIQ" : "LOC", r, A.a, A.b, KU[1].a, KU[1].b, (KU[1] * (I(6.0) - A)).a, (KU[1] * (I(6.0) - A)).b,
           (I(2.0) * KU[1] * (I(3.0) - A)).a, (I(2.0) * KU[1] * (I(3.0) - A)).b, mid(E[2].v), mid(E[3].v), rd[0],
           rd[1], (int)sok);
    Sy<Du> s = sys<Du>(mk(A, 4), eg, Y, F, true);
    double B[4] = {1.0001 * mag(E[3].v), 1.05 * mag(E[2].v), r, rp};
    Mo M0{0, 0, 0, 0}, m1{0, 0, 1, 0}, m2{0, 0, 0, 1}, m3{0, 1, 0, 0};
    for (auto p : {&s.P, &s.S, &s.sd}) {
      if (!in(I(0.0), p->c[M0].v) || !in(I(0.0), p->c[M0].d[4])) {
        printf("fixed point check failed\n");
        return 3;
      }
      p->c.erase(M0);
    }
    double i1 = s.P.c[m1].v.a * r - supP(s.P, B, -1, &m1), i2 = s.S.c[m2].v.a * rp - supP(s.S, B, -1, &m2),
           i3 = -s.sd.c[m3].v.b * B[1] - supP(s.sd, B, -1, &m3), mu0 = s.mu.c[M0].v.a - supP(s.mu, B, -1, &M0),
           wl = s.w.c[M0].v.a - supP(s.w, B, -1, &M0), zl = s.z.c[M0].v.a - supP(s.z, B, -1, &M0),
           qh = -s.q.c[M0].v.b - supP(s.q, B, -1, &M0);
    bool iso = i1 > 0 && i2 > 0 && i3 > 0 && mu0 > 0 && wl > 0 && zl > 0 && qh > 0;
    printf("   block eps0 %.8g sigma0 %.8g r %g r' %g\n", B[0], B[1], r, rp);
    if (pass == (wide ? 1 : 0) && argc > 5) {
      FILE *g = fopen(argv[5], "w");
      if (!g) return 1;
      fprintf(g, "# end block of program 1, n=%d %s; every number is a double printed with 17 digits\n", nn, wide ? "wide" : "proof");
      fprintf(g, "# eps=1/Q, sigma=(w-w0)+mu_minus*(V-V0), eta=(w-w0)+mu_plus*(V-V0)-Y(eps,sigma), psi=Q*[...]-psi0-F(eps,sigma)\n");
      fprintf(g, "# lines \"Y i j a\" and \"F i j a\": monomial a*eps^i*sigma^j.  eps0, sigma0, r, r_prime: the block for which (I) was checked\n");
      fprintf(g, "alpha_hat %.17g\nmu_plus %.17g\nmu_minus %.17g\neps0 %.17g\nsigma0 %.17g\nr %.17g\nr_prime %.17g\n", alhat, eg.mp, eg.mm, B[0], B[1], r, rp);
      fprintf(g, "# enclosures at x_K\nx_K %.17g\neps_at_x_K %.17g %.17g\nsigma_at_x_K %.17g %.17g\n", X[K], E[3].v.a, E[3].v.b, E[2].v.a, E[2].v.b);
      for (auto &k : Yd.c) fprintf(g, "Y %d %d %.17g\n", k.first[0], k.first[1], k.second);
      for (auto &k : Fd.c) fprintf(g, "F %d %d %.17g\n", k.first[0], k.first[1], k.second);
      fclose(g);
    }
    if (pass == (wide ? 1 : 0) && argc > 6) {
      FILE *g = fopen(argv[6], "w");
      if (!g) return 1;
      fprintf(g, "# enclosure of the node values, n=%d %s: lower and upper end, doubles printed with 17 digits\n", nn, wide ? "wide" : "proof");
      fprintf(g, "alpha %.17g %.17g\nc %.17g %.17g\n", KU[0].a, KU[0].b, KU[1].a, KU[1].b);
      const char *nm[4] = {"m", "R", "u", "l"};
      for (int k = 0; k <= K; k++)
        for (int i = 0; i < 4; i++)
          fprintf(g, "%s(%.17g) %.17g %.17g\n", nm[i], X[k], KU[2 + 4 * k + i].a, KU[2 + 4 * k + i].b);
      fclose(g);
    }
      printf("   isolating %d margins eta %.3g psi %.3g sig %.3g mu %.3g w %.3g z %.3g dens %.3g\n", (int)iso, i1 / r,
           i2 / rp, i3 / B[1], mu0, wl, zl, qh);
    allok &= iso;
    { // consistency test (floating point, guards against misprints): the block field must be the push-forward of the
      // ODE field
      vector<I> uu(NU);
      for (int i = 0; i < NU; i++) uu[i] = I(U[i]);
      double pf[4] = {1.002, 0.9985, 1.0007, 1.003};
      for (int i = 0; i < 4; i++) uu[2 + 4 * K + i] = I(U[2 + 4 * K + i] * pf[i]);
      St y;
      y.m = Du(uu[2 + 4 * K]);
      y.R = Du(uu[3 + 4 * K]);
      y.u = Du(uu[4 + 4 * K]);
      y.l = Du(uu[5 + 4 * K]);
      St f = rhs(I(X[K]), y, Du(U[0]), Du(U[1]));
      double fd[4] = {mid(f.m.v), mid(f.R.v), mid(f.u.v), mid(f.l.v)};
      Du E0[4], Ea[4], Eb[4];
      endm(uu, true, E0);
      double hx = X[K] * 1e-5;
      XE = X[K] + hx;
      endm(uu, false, Ea);
      XE = X[K] - hx;
      endm(uu, false, Eb);
      XE = X[K];
      double got[4], pt[4] = {mid(E0[3].v), mid(E0[2].v), mid(E0[0].v), mid(E0[1].v)};
      for (int i = 0; i < 4; i++) {
        double t = (mid(Ea[i].v) - mid(Eb[i].v)) / (2 * hx);
        for (int j = 0; j < 4; j++) t += mid(E0[i].d[j]) * fd[j];
        got[i] = t * X[K];
      }
      auto pe = [&](const Po<Du> &p) {
        double t = 0;
        for (auto &k : p.c) {
          double q = mid(k.second.v);
          for (int i = 0; i < 4; i++) q *= pow(pt[i], k.first[i]);
          t += q;
        }
        return t;
      };
      Sy<Du> s0 = sys<Du>(Du(U[0]), eg, Y, F, true);
      double w_ = pe(s0.w), mu_ = pe(s0.mu);
      double want[4] = {pe(s0.P), pe(s0.S) / (w_ * pt[0]), pe(s0.sd), -pt[0] * mu_};
      double er = 0;
      for (int i = 0; i < 4; i++) er = max(er, fabs(got[i] - want[i]) / (fabs(want[i]) + fabs(got[i])));
      printf("   field consistency %d max relative mismatch %.2g\n", (int)(er < 1e-5), er);
      allok &= er < 1e-5;
    }
    { // convergence to P_infinity: nu=max(|eh|/q1,|ph|/q2) against M=|sig|+K eps
      auto lin = [&](const Po<Du> &p, const Mo &sk) {
        array<double, 4> t{0, 0, 0, 0};
        for (auto &k : p.c) {
          if (k.first == sk) continue;
          int i = 0;
          while (i < 4 && !k.first[i]) i++;
          if (i == 4) continue;
          Mo m = k.first;
          m[i]--;
          double u = mag(k.second.v);
          for (int a = 0; a < 4; a++)
            for (int j = 0; j < m[a]; j++) u = up_(u * B[a]);
          t[i] = up_(t[i] + u);
        }
        return t;
      };
      auto tp_ = lin(s.P, m1), ts_ = lin(s.S, m2), td = lin(s.sd, m3);
      bool cv = false;
      for (double q : {1.0, 3.0, 10.0, 0.3})
        for (double q2 : {1.0, 0.3, 3.0})
          for (double Ke : {0.3, 1.0, 3.0}) {
            if (cv) break;
            double q1 = q, qq = q * q2;
            auto tot = [&](array<double, 4> &t) { return t[0] / Ke + t[1] + t[2] * q1 + t[3] * qq; };
            double g1 = s.P.c[m1].v.a * q1 - tot(tp_), g2 = s.S.c[m2].v.a * qq - tot(ts_),
                   cpl = td[2] * q1 + td[3] * qq, g3 = -(s.sd.c[m3].v.b + td[1] + cpl), g4 = mu0 - td[0] / Ke - cpl;
            cv = g1 > 0 && g2 > 0 && g3 > 0 && g4 > 0;
            if (cv)
              printf("   convergence 1 q1 %g q2 %g K %g margins %.3g %.3g ; decay exponent of |sig|+K eps at least "
                     "%.4g\n",
                     q1, qq, Ke, g1, g2, min(g3, g4) * (1 - 1e-12));
          }
      if (!cv) printf("   convergence 0\n");
      allok &= cv;
    }
    if (pass && sok) { // cones at equal x: N=max(|d eta|/r,|d psi|/rp), |d sig|<=k N, |d alpha|<=k1 N, |d ln Q|<=k2 N
      Du al_(A);
      al_.d[0] = S[0][0] * I(r);
      al_.d[1] = S[0][1] * I(rp);
      Du v[4];
      for (int i = 0; i < 4; i++) {
        v[i] = Du(KU[2 + 4 * K + i]);
        v[i].d[0] = S[2 + 4 * K + i][0] * I(r);
        v[i].d[1] = S[2 + 4 * K + i][1] * I(rp);
      }
      Du cc(KU[1]);
      cc.d[0] = S[1][0] * I(r);
      cc.d[1] = S[1][1] * I(rp);
      Du x((I(X[K])));
      Du iu = inv(v[2]);
      Du w = x * x * x * v[1] * inv(v[0]), V = v[0] * inv(x) * iu * iu;
      Du sgm = w - (Du(3.0) - al_) + Du(eg.mm) * (V - (Du(2.0) * al_ - Du(2.0)));
      Du Q = cc * (nn == 4 ? iu * iu * iu : v[2]);
      Du lq = Q * inv(Du(Q.v));
      auto S2 = [&](const Du &q) { return mag(q.d[0]) + mag(q.d[1]); };
      double k10 = S2(al_), ks = S2(sgm), kq = S2(lq);
      double e0 = B[0];
      bool cok = false;
      double w1 = s.w.c[M0].v.b + supP(s.w, B, -1, &M0);
      for (double fk : {1.0, 3.0, 10.0, 30.0})
        for (double fq : {1.0, 10.0, 100.0}) {
          if (cok) break;
          double k = ks * fk + 0.1 * r * fk, k1 = k10, k2 = kq * fq + 0.1 * r * fq;
          auto dv = [&](const Po<Du> &p, int i) { return supP(df(p, i), B, -1); };
          double gy = (s.P.c[m1].v.a - (dv(s.P, 2) - mag(s.P.c[m1].v))) * r - dv(s.P, 3) * rp - dv(s.P, 1) * k -
                      supP(s.P, B, 4) * k1 - dv(s.P, 0) * e0 * k2;
          double SS = supP(s.S, B, -1);
          auto dq = [&](int i) { return dv(s.S, i) / wl + SS * dv(s.w, i) / (wl * wl); };
          double gp = ((s.S.c[m2].v.a - (dv(s.S, 3) - mag(s.S.c[m2].v))) / w1 - SS * dv(s.w, 3) / (wl * wl)) * rp -
                      dq(2) * r - dq(1) * k - (supP(s.S, B, 4) / wl + SS * supP(s.w, B, 4) / (wl * wl)) * k1 -
                      dq(0) * e0 * k2 - SS / wl * k2;
          double gs = -(s.sd.c[m3].v.b + (dv(s.sd, 1) - mag(s.sd.c[m3].v))) * k - dv(s.sd, 2) * r - dv(s.sd, 3) * rp -
                      supP(s.sd, B, 4) * k1 - dv(s.sd, 0) * e0 * k2;
          double rate = min(gy / r, gp / rp / e0);
          double be = fabs(1.0 - nn);
          double dz = dv(s.z, 2) * r + dv(s.z, 3) * rp + dv(s.z, 1) * k + supP(s.z, B, 4) * k1 + dv(s.z, 0) * e0 * k2;
          double gq = rate * k2 - be * dz;
          cok = gy > 0 && gp > 0 && gs > 0 && gq > 0;
          if (cok || (fk == 30 && fq == 100))
            printf("   cones %d margins eta %.3g psi %.3g sig %.3g lnQ %.3g ; k %.3g k1 %.3g k2 %.3g rate %.3g\n",
                   (int)cok, gy / r, gp / rp, gs / k, gq / k2, k, k1, k2, rate);
        }
      allok &= cok;
    } else if (pass) allok = false;
    fflush(stdout);
  }
  bool mono = gz > 0 && gdens < 0 && gcen > 1;
  allok &= mono;
  printf("monotone %d: smallest l ratio on steps %.3g, largest dln(rho)/dlnx on steps %.3g, centre margin %.3g\n",
         (int)mono, gz, gdens, gcen);
  printf("RESULT program1 n=%d %s ok=%d steps %ld\n", nn, wide ? "wide" : "proof", (int)allok, steps);
  return allok ? 0 : 4;
}
