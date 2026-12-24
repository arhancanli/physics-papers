// Barriers: one run excludes a half-line of luminosities for all shock radii of an interval.
//
// p = momentum flux, B = Bernoulli constant, t = -x (time runs inwards), F = flux_growth, Q = net_heating,
// sigma = 4 A theta^3 V + g (3/2 ln theta + ln V), V = x^2 u: the entropy.  Along a flow p' = F, sigma' = Q/theta, B' = Q.
// A corner path (u1, theta1)(x), piecewise cubic, defines P1(x) = p(x,u1,theta1) and S1(x) = sigma(x,u1,theta1).
//   fast side:  the region { p <= P1, sigma >= S1 } keeps every flow with lambda >= lambda1, if on every piece
//                 P1' >= F on the face p = P1   and   S1' <= Q/theta on the face sigma = S1;   then u(1) >= u1(1).
//   dense side: the region { p >= P2, sigma <= S2 } keeps every flow with lambda <= lambda2, if
//                 P2' <= F on the face p = P2   and   S2' >= Q/theta on the face sigma = S2;   then u(1) <= u2(1).
// Flows that end at a sonic point before x = 1 are no solutions.  Both inequalities are checked by interval arithmetic.
#pragma once
#include "model.hpp"
#include <string>
#include <vector>

namespace barrier {
typedef Jet<Interval> N;  // value, first and second derivative in t

struct Setup {
  bool fast;         // which of the two regions
  double q1, q2;     // shock radii
  double lambda;     // lambda1 or lambda2
  double flux0;      // > 0: start at x = q1 = q2 with p <= flux0, B >= 0 (far zone); 0: start from the shock states
  bool roomy;        // only a hint for the choice of the pieces
};
struct Node {
  double x, u, th;       // state
  double du_in, dth_in;  // slopes in t at the end of the piece that ends here
  double du, dth;        // slopes in t at the start of the piece that begins here
};
struct Tuning {
  double eps;     // size of the pieces
  double margin;  // slack in the two inequalities
  double mach2;   // the corner is pushed back above this squared Mach number (fast side; only weakens the region)
};
// The face sigma = const is divided at the temperatures  fraction * theta(corner); the speed there is v * u(corner), where
//   K(v) = 4 a (fraction^3 v - 1) + g ln(fraction^(3/2) v) = 0,   a = A theta^3 V at the corner.   K increases with v.
static const int FAST_FACES = 40, DENSE_FACES = 70;
inline double fraction(bool fast, int k) {
  return fast ? 1 - .0004 * k - .0005 * k * k : 1 + .0005 * k + .0003 * k * k;
}
inline double face_speed_float(double a, double g, double part) {
  double v = std::pow(part, -2.);
  for (int i = 0; i < 60; i++) {
    const double K = 4 * a * (part * part * part * v - 1) + g * std::log(std::pow(part, 1.5) * v);
    const double step = std::max(-.5, std::min(1., -K / (4 * a * part * part * part * v + g)));
    v *= 1 + step;
    if (std::fabs(step) < 1e-15) break;
  }
  return v;
}
// enclosure of v for all a of an interval
inline Interval face_speed(const Interval& a, const Interval& g, double part) {
  if (part == 1) return 1.;
  const Interval f(part), f3 = square(f) * f, f32 = f * root(f);
  const double v1 = face_speed_float(a.lo, middle(g), part), v2 = face_speed_float(a.hi, middle(g), part);
  const double lo = std::min(v1, v2) * (1 - 1e-12), hi = std::max(v1, v2) * (1 + 1e-12);
  auto K = [&](double v) { return Interval(4.) * a * (f3 * Interval(v) - Interval(1.)) + g * logarithm(f32 * Interval(v)); };
  if (!(K(lo).hi <= 0 && K(hi).lo >= 0)) {
    // the range of a makes the direct test too coarse: test at the two ends of a (K is affine in a)
    auto Kat = [&](double a0, double v) { return Interval(4.) * Interval(a0) * (f3 * Interval(v) - Interval(1.)) + g * logarithm(f32 * Interval(v)); };
    if (!(Kat(a.lo, lo).hi <= 0 && Kat(a.hi, lo).hi <= 0 && Kat(a.lo, hi).lo >= 0 && Kat(a.hi, hi).lo >= 0)) throw Refused("speed on the face");
  }
  return Interval(lo, hi);
}
// lower bound for the momentum flux of any flow with a shock at q <= q2 (integrating F >= 2 sqrt2 x^(-7/2))
template <class T> T lowest_flux(const T& x, double q2, bool tail) {
  T s = scaled(4., reciprocal(square(x) * root(x)));
  if (!tail) s = s + T(reciprocal(square(T(q2)) * root(T(q2))));
  return scaled(.2, root(T(2.)) * s);
}
inline double shock_flux(double x) { return std::sqrt(2.) * std::pow(x, -2.5); }

// ------------------------------------------------------------------ floating-point generator (proves nothing)
struct Generator {
  const Model<double>& m;
  const Setup& s;
  const Tuning& tune;
  // Number of parts of the face that matter at the state (x, u, th); kept fixed during one step.
  int count_faces(double x, double u, double th) const {
    const double a = m.A * th * th * th * x * x * u, low = lowest_flux(x, s.q2, s.flux0 > 0);
    for (int k = 1; k <= (s.fast ? FAST_FACES : DENSE_FACES); k++) {
      const double t = th * fraction(s.fast, k);
      if (s.fast) {
        const double v = u * face_speed_float(a, m.g, fraction(true, k));
        double p, B;
        flux_and_bernoulli(m, x, v, t, p, B);
        if (p < low * .99 || !(sonic_determinant(m, x, v, t) < 0)) return k;
      } else if (s.lambda / (x * x) - m.beta * std::pow(t, 6) <= 0)
        return k;
    }
    return s.fast ? FAST_FACES : DENSE_FACES;
  }
  // slopes (in t) of the corner; false if the corner is not subsonic
  bool slopes_at(double x, double u, double th, bool in_layer, int faces, double& du, double& dth, double& rate) const {
    typedef Jet<double> D;
    D p1, B1, p2, B2, p3, B3;
    flux_and_bernoulli(m, D(x), D(u, 1, 0), D(th), p1, B1);
    flux_and_bernoulli(m, D(x), D(u), D(th, 1, 0), p2, B2);
    flux_and_bernoulli(m, D(x, 1, 0), D(u), D(th), p3, B3);
    const double V = x * x * u, a = m.A * th * th * th * V, p = p1.v;
    const double s_u = (4 * a + m.g) / u, s_th = (12 * a + 1.5 * m.g) / th, s_x = (8 * a + 2 * m.g) / x;
    const double det = p1.d1 * s_th - p2.d1 * s_u;
    if (!(det < 0)) return false;
    const double F = flux_growth(x, u), Q = net_heating(m, x, u, th, s.lambda) / th, size = std::max(std::fabs(Q), s.lambda / (V * th));
    double dp, dS = Q;
    for (int k = 1; k <= faces; k++) {
      const double f0 = fraction(s.fast, k - 1), f1 = fraction(s.fast, k), heat = s.lambda / (x * x) - m.beta * std::pow(f0 * th, 6);
      const double v0 = face_speed_float(a, m.g, f0), v1 = face_speed_float(a, m.g, f1);
      if (s.fast)
        dS = std::min(dS, heat / (u * th * (heat > 0 ? v1 * f0 : v0 * f1)));
      else
        dS = std::max(dS, heat / (u * th * (heat > 0 ? v1 * f0 : v0 * f0)));
      if (!s.fast && heat <= 0) break;
    }
    if (s.fast) {
      const double top = p * x * x / 1.6;  // largest subsonic speed on the face p = P1
      dp = (2 * x * u * top > .98 ? std::max(F, flux_growth(x, top)) : F) * (1 + tune.margin);
      const double mach2 = u * u / (m.g * th + th * square(4 * a + m.g) / (12 * a + 1.5 * m.g));
      if (mach2 > tune.mach2) dp += 400 * F * square(mach2 - tune.mach2);
      dS -= 3 * tune.margin * size + 1e-9;
      if (in_layer) dS = std::min(dS, -1e-3 * size - V * (dp - F) / th - 1e-6);  // then B1' < 0
    } else {
      dp = F * (1 - tune.margin);
      if (in_layer) dp = std::min(dp, 2.5 * std::sqrt(2.) * std::pow(x, -3.5) * (1 - 3e-3));
      dS += 3 * tune.margin * size + 1e-9;
      if (in_layer) dS = std::max(dS, 1e-3 * size + V * (F - dp) / th + 1e-6);  // then B2' > 0
    }
    const double r1 = dp + p3.d1, r2 = dS + s_x;
    du = (s_th * r1 - p2.d1 * r2) / det, dth = (p1.d1 * r2 - s_u * r1) / det;
    rate = std::fabs(du) / u + std::fabs(dth) / th + 2 / x + dp / p + 6 * m.beta * std::pow(th, 4) * std::fabs(p1.d1 / det) / u;
    return true;
  }
  bool run(std::vector<Node>& path) const {
    path.clear();
    const double tiny = 1e-9;
    double x = s.q2;
    const double p0 = s.flux0 > 0 ? s.flux0 : shock_flux(x);
    // corner at the start: p0 (1 +- tiny), Bernoulli constant -+ tiny
    double u, th;
    {
      const double sign = s.fast ? 1 : -1, ps = p0 * (1 + sign * tiny), Bs = -sign * tiny / x;
      if (s.flux0 > 0) {  // subsonic state: bisection in theta along the curve B = Bs (p increases with theta there)
        double lo = 0, hi = (Bs + 1 / x) / (2.5 * m.g);
        auto speed = [&](double t) {
          const double E = 4 * m.A * x * x * t * t * t * t, c = Bs + 1 / x - 2.5 * m.g * t;
          return 2 * c / (E + std::sqrt(E * E + 2 * c));
        };
        for (int i = 0; i < 200; i++) {
          const double t = .5 * (lo + hi), v = speed(t);
          double p, B;
          flux_and_bernoulli(m, x, v, t, p, B);
          (p < ps || !(sonic_determinant(m, x, v, t) < 0) ? lo : hi) = t;
        }
        th = hi, u = speed(th);
      } else {
        const ShockFloat c = shock_float(m, x);
        u = c.u, th = c.th;
        for (int i = 0; i < 5; i++) {
          typedef Jet<double> D;
          D p1, B1, p2, B2;
          flux_and_bernoulli(m, D(x), D(u, 1, 0), D(th), p1, B1);
          flux_and_bernoulli(m, D(x), D(u), D(th, 1, 0), p2, B2);
          const double det = p1.d1 * B2.d1 - p2.d1 * B1.d1, a = ps - p1.v, b = Bs - B1.v;
          u += (B2.d1 * a - p2.d1 * b) / det, th += (p1.d1 * b - B1.d1 * a) / det;
        }
      }
    }
    path.push_back({x, u, th, 0, 0, 0, 0});
    while (x > 1) {
      const bool layer = s.flux0 <= 0 && x > s.q1;
      const int faces = count_faces(x, u, th);
      double rate, r_, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5;
      if (!slopes_at(x, u, th, layer, faces, a1, b1, rate)) return false;
      const double end = layer ? s.q1 : 1;
      double h = tune.eps / rate, xn = x - h;
      if (x - 1.4 * h <= end) h = x - end, xn = end;
      if (!slopes_at(x - h / 2, u + h / 2 * a1, th + h / 2 * b1, layer, faces, a2, b2, r_) ||
          !slopes_at(x - h / 2, u + h / 2 * a2, th + h / 2 * b2, layer, faces, a3, b3, r_) ||
          !slopes_at(xn, u + h * a3, th + h * b3, layer, faces, a4, b4, r_))
        return false;
      u += h / 6 * (a1 + 2 * a2 + 2 * a3 + a4), th += h / 6 * (b1 + 2 * b2 + 2 * b3 + b4), x = xn;
      if (path.size() > 60000 || !(u > 0 && th > 0) || !slopes_at(x, u, th, layer, faces, a5, b5, r_)) return false;
      path.back().du = a1, path.back().dth = b1;
      path.push_back({x, u, th, a5, b5, 0, 0});
    }
    return true;
  }
};

// ------------------------------------------------------------------------------------------------ the proof part
struct Checker {
  const Model<Interval>& m;
  const Setup& s;
  std::string why;

  struct State {
    N x, u, th, p, B;
    N sigma;     // entropy; only its derivatives are used, sigma.v is not set
    Interval a;  // A theta^3 V
  };
  State state(const Node& a, const Interval& h, const Cubic& cu, const Cubic& cth, const Interval& w) const {
    State z;
    z.x = N(Interval(a.x) - w * h, -1., 0.), z.u = cu.at(w), z.th = cth.at(w);
    flux_and_bernoulli(m, z.x, z.u, z.th, z.p, z.B);
    const N V = square(z.x) * z.u, radiation = scaled(m.A, square(z.th) * z.th * V);
    auto log1 = [](const N& f) { return f.d1 / f.v; };
    auto log2 = [](const N& f) { return f.d2 / f.v - square(f.d1 / f.v); };
    z.a = radiation.v;
    z.sigma.d1 = Interval(4.) * radiation.d1 + m.g * (Interval(1.5) * log1(z.th) + log1(V));
    z.sigma.d2 = Interval(4.) * radiation.d2 + m.g * (Interval(1.5) * log2(z.th) + log2(V));
    return z;
  }
  // E >= 0 on the piece?  mean value form from the middle; "slope" is the derivative of E over the piece
  static bool nonnegative(const Interval& at_middle, const Interval& slope, const Interval& half) {
    return (at_middle + slope * half).lo >= 0;
  }
  bool fail(const char* reason) {
    why = reason;
    return false;
  }
  bool piece(const Node& a, const Node& b) {
    const Interval h = Interval(a.x) - Interval(b.x), half = Interval(-.5, .5) * h;
    const Cubic cu(a.u, b.u, a.du, b.du_in, h), cth(a.th, b.th, a.dth, b.dth_in, h);
    const State M = state(a, h, cu, cth, .5);
    State W = state(a, h, cu, cth, Interval(0, 1));
    W.x.v = Interval(b.x, a.x);
    if (!(sonic_determinant(m, W.x.v, W.u.v, W.th.v).hi < 0)) return fail("corner not subsonic");

    // ---- face p = P
    const N Fm = flux_growth(M.x, M.u), Fw = flux_growth(W.x, W.u);
    if (s.fast) {
      if (!nonnegative(M.p.d1 - Fm.v, W.p.d2 - Fw.d1, half)) return fail("flux face");
      const Interval top = W.p.v * square(W.x.v) / decimal(1.6);
      if (!((Interval(2.) * W.x.v * W.u.v * top).hi < 1)) {  // F is convex in u: check the largest speed on the face, too
        const N um = scaled(Interval(1.) / decimal(1.6), M.p * square(M.x)), uw = scaled(Interval(1.) / decimal(1.6), W.p * square(W.x));
        if (!nonnegative(M.p.d1 - flux_growth(M.x, um).v, W.p.d2 - flux_growth(W.x, uw).d1, half)) return fail("flux face, top");
      }
    } else {
      if (!((Interval(2.) * W.x.v * square(W.u.v)).hi < 1)) return fail("F not decreasing");
      if (!nonnegative(Fm.v - M.p.d1, Fw.d1 - W.p.d2, half)) return fail("flux face");
    }

    // ---- face sigma = const, divided by fractions of theta
    // heating per entropy at temperature f * theta1, divided by the product "speed * theta" = uth * (u1 theta1)
    auto rate_of = [&](const State& z, double f, const Interval& uth) {
      const N hot = scaled(Interval(f), z.th), hot2 = square(hot);
      return scaled(reciprocal(uth), (scaled(Interval(s.lambda), reciprocal(square(z.x))) - scaled(m.beta, square(hot2) * hot2)) *
                                         reciprocal(z.u * z.th));
    };
    auto compare = [&](double f, const Interval& uth) {
      const N qm = rate_of(M, f, uth), qw = rate_of(W, f, uth);
      return s.fast ? nonnegative(qm.v - M.sigma.d1, qw.d1 - W.sigma.d2, half) : nonnegative(M.sigma.d1 - qm.v, W.sigma.d2 - qw.d1, half);
    };
    auto heat = [&](double f) {
      const Interval hot2 = square(Interval(f) * W.th.v);
      return Interval(s.lambda) / square(W.x.v) - m.beta * square(hot2) * hot2;
    };
    bool complete = false;
    Interval v0 = 1.;
    const Interval low = lowest_flux(W.x.v, s.q2, s.flux0 > 0);
    for (int k = 1; k <= (s.fast ? FAST_FACES : DENSE_FACES) && !complete; k++) {
      // part of the face with theta between f0 and f1 times theta(corner); speed between v0 and v1 times u(corner)
      const double f0 = fraction(s.fast, k - 1), f1 = fraction(s.fast, k);
      const Interval v1 = face_speed(W.a, m.g, f1), H = heat(f0);
      if (s.fast) {
        // net heating at least H(f0); u theta at most v1 f0 and at least v0 f1
        if (H.hi > 0 && !compare(f0, Interval(v1.hi) * Interval(f0))) return fail("entropy face");
        if (H.lo < 0 && !compare(f0, Interval(v0.lo) * Interval(f1))) return fail("entropy face");
        const Interval t = Interval(f1) * W.th.v, v = v1 * W.u.v;
        Interval p, B;
        flux_and_bernoulli(m, W.x.v, v, t, p, B);
        complete = p.hi < low.lo || sonic_determinant(m, W.x.v, v, t).lo > 0;
      } else {
        // net heating at most H(f0); where there is none, more cooling and a smaller u theta follow: the point f0 is the worst
        if (H.lo <= 0 && !compare(f0, Interval(v0.hi) * Interval(f0))) return fail("entropy face");
        if (H.hi <= 0)
          complete = true;
        else if (!compare(f0, Interval(v1.lo) * Interval(f0)))
          return fail("entropy face");
      }
      v0 = v1;
    }
    if (!complete) return fail("entropy face not complete");

    // ---- start layer: the shock states of all q in [q1, q2] lie in the region
    if (s.flux0 <= 0 && a.x > s.q1) {
      auto ps = [&](const N& x) { return root(N(2.)) * reciprocal(square(x) * root(x)); };
      const N sm = ps(M.x), sw = ps(W.x);
      const State Z = state(a, h, cu, cth, 0.);
      const Interval p0 = Z.p.v - ps(Z.x).v, whole = Interval(0, 1) * h;
      const Interval dp = (M.p.d1 - sm.d1) + (W.p.d2 - sw.d2) * half, dB = M.B.d1 + W.B.d2 * half;
      // either the difference has the right sign at the start of the piece and a good slope, or the mean value form does it
      if (s.fast) {
        if (!((p0 + dp * whole).lo >= 0) && !nonnegative(M.p.v - sm.v, dp, half)) return fail("layer p");
        if (!((-Z.B.v - dB * whole).lo >= 0) && !nonnegative(-M.B.v, -dB, half)) return fail("layer B");
      } else {
        if (!((-p0 - dp * whole).lo >= 0) && !nonnegative(sm.v - M.p.v, -dp, half)) return fail("layer p");
        if (!((Z.B.v + dB * whole).lo >= 0) && !nonnegative(M.B.v, dB, half)) return fail("layer B");
      }
    }
    return true;
  }

  bool run(const std::vector<Node>& path) {
    if (path.empty() || path.front().x != s.q2 || path.back().x != 1) return fail("path incomplete");
    {  // start
      const Node& a = path.front();
      Interval p, B;
      const Interval x(a.x), p0 = s.flux0 > 0 ? Interval(s.flux0) : root(Interval(2.)) / (square(x) * root(x));
      flux_and_bernoulli(m, x, Interval(a.u), Interval(a.th), p, B);
      if (s.fast ? !(p.lo >= p0.hi && B.hi <= 0) : !(p.hi <= p0.lo && B.lo >= 0)) return fail("start");
    }
    for (size_t i = 0; i + 1 < path.size(); i++) {
      if (!(path[i].x > path[i + 1].x) || (path[i].x > s.q1 && path[i + 1].x < s.q1)) return fail("order of the nodes");
      if (!piece(path[i], path[i + 1])) return false;
    }
    return true;
  }
};

// True if every flow with shock radius in [q1,q2] and lambda >= lambda1 (fast) or lambda <= lambda2 (dense) either ends at a
// sonic point or satisfies u(1) > J (fast), u(1) < J (dense).  "ratio" is the bound found for u(1)/J.
inline bool excluded(const Model<Interval>& m, const Model<double>& f, const Setup& s, double* ratio = nullptr, std::string* why = nullptr) {
  // sharp runs near the curve; runs with much slack where the bound is far from J; the far zone has a stiff start
  const Tuning sharp[4] = {{.012, 1e-3, .3}, {.008, 1e-3, .5}, {.008, 1e-2, .3}, {.004, 2e-3, .5}};
  const Tuning roomy[4] = {{.008, 1e-2, .3}, {.004, 1e-2, .3}, {.008, 1e-3, .5}, {.004, 3e-3, .5}};
  const Tuning far[4] = {{.006, .03, .3}, {.004, .05, .3}, {.003, .05, .5}, {.002, .1, .5}};
  for (int attempt = 0; attempt < 4; attempt++) {
    const Tuning tune = s.flux0 > 0 ? far[attempt] : s.roomy ? roomy[attempt] : sharp[attempt];
    std::vector<Node> path;
    if (Generator{f, s, tune}.run(path)) {
      Checker c{m, s, ""};
      bool ok = false;
      try {
        ok = c.run(path);
      } catch (Refused& e) {
        c.why = e.what();
      }
      if (why) *why = c.why;
      if (ok) {
        if (ratio) *ratio = path.back().u / f.J;
        if (s.fast ? path.back().u > m.J.hi : path.back().u < m.J.lo) return true;
        if (!s.roomy || attempt >= 2) return false;  // a sharper run is worth a try only after a roomy one
      }
    } else if (why)
      *why = "no path";
  }
  return false;
}
}  // namespace barrier
