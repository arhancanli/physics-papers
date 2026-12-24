// The equations of the model in scaled form.
//
// x = r / r_n >= 1, speeds in (GM/r_n)^(1/2), theta = temperature in MeV, J = accretion rate, lambda ~ luminosity.
// C is the type of the constants: double for the floating-point parts, Interval for the proof.
#pragma once
#include "interval.hpp"

template <class C> struct Model {
  C g;           // R T_0 / v_0^2
  C beta;        // cooling: beta theta^6
  C J;           // u(1) = J is the condition at the inner radius
  C A;           // radiation pressure A theta^4 (per unit of J)
  C luminosity;  // lambda = luminosity * (L / 10^52 erg/s)
};

inline Interval decimal_or_double(double x, Interval*) { return decimal(x); }
inline double decimal_or_double(double x, double*) { return x; }

// the printed constants (cgs units) of the paper; rate in solar masses per second
template <class C> Model<C> make_model(double rate) {
  auto d = [](double x) { return decimal_or_double(x, (C*)nullptr); };
  const C G = d(6.674e-8), sun = d(1.989e33), M = d(1.4) * sun, r = d(3e6), rho = d(3e10);
  const C a = d(7.5657e-15), R = d(8.314e7), MeV = d(1.1604518e10), pi = d(3.141592653589793);
  const C heat = d(1.2e-18), cool = d(8.19e-43);
  const C v2 = G * M * reciprocal(r), v = root(v2), MeV2 = square(MeV), MeV4 = square(MeV2);
  Model<C> m;
  m.g = R * MeV * reciprocal(v2);
  m.beta = cool * MeV4 * MeV2 * r * reciprocal(v2 * v);
  m.J = d(rate) * sun * reciprocal(C(4.) * pi * square(r) * rho * v);
  m.A = C(11.) * reciprocal(C(12.)) * a * MeV4 * reciprocal(rho * v2) * reciprocal(m.J);
  m.luminosity = heat * d(1e52) * reciprocal(r * v2 * v);
  return m;
}

// momentum flux p and Bernoulli constant B of a state (u, theta) at x
template <class N, class C> void flux_and_bernoulli(const Model<C>& m, const N& x, const N& u, const N& th, N& p, N& B) {
  const N x2 = square(x), th4 = square(square(th)), gas = scaled(m.g, th);
  p = scaled(m.A, th4) + (gas * reciprocal(u) + u) * reciprocal(x2);
  B = scaled(.5, square(u)) + scaled(C(4.) * m.A, x2 * u * th4) + scaled(2.5, gas) - reciprocal(x);
}
// growth of the momentum flux on the way inwards: F(x,u) = 1/(x^4 u) + 2u/x^3
template <class N> N flux_growth(const N& x, const N& u) {
  const N x2 = square(x);
  return reciprocal(square(x2) * u) + scaled(2., u) * reciprocal(x2 * x);
}
// heating minus cooling per time on the way inwards: Q = (lambda/x^2 - beta theta^6)/u
template <class N, class C> N net_heating(const Model<C>& m, const N& x, const N& u, const N& th, const N& lambda) {
  const N th2 = square(th);
  return (lambda * reciprocal(square(x)) - scaled(m.beta, square(th2) * th2)) * reciprocal(u);
}
// determinant of d(p,B)/d(u,theta): negative exactly for subsonic states
template <class N, class C> N sonic_determinant(const Model<C>& m, const N& x, const N& u, const N& th) {
  const N x2 = square(x), w = reciprocal(u), e3 = scaled(C(4.) * m.A, x2 * square(th) * th), g(m.g);
  return ((N(1.) - scaled(m.g, th) * square(w)) * (scaled(4., u * e3) + scaled(2.5, g)) - (e3 + g * w) * (u + e3 * th)) *
         reciprocal(x2);
}
// du/dx and dtheta/dx of a stationary flow
template <class N, class C>
void slopes(const Model<C>& m, const N& x, const N& u, const N& th, const N& lambda, N& u_x, N& th_x) {
  const N w = reciprocal(u), ix = reciprocal(x), ix2 = square(ix), th2 = square(th), g(m.g);
  const N e3 = scaled(C(4.) * m.A, square(x) * th2 * th), e4 = e3 * th;
  const N a11 = N(1.) - scaled(m.g, th) * square(w), a12 = e3 + g * w, a21 = u + e4, a22 = scaled(4., u * e3) + scaled(2.5, g);
  const N r1 = (scaled(2., scaled(m.g, th) * ix) - ix2) * w;
  const N r2 = N(0.) - (lambda * ix2 - scaled(m.beta, square(th2) * th2)) * w - scaled(2., u * e4 * ix) - ix2;
  const N idet = reciprocal(a11 * a22 - a12 * a21);
  u_x = (r1 * a22 - a12 * r2) * idet;
  th_x = (a11 * r2 - a21 * r1) * idet;
}

// ------------------------------------------------------------------------------------------ state behind the shock
struct ShockFloat {
  double u, th;
};
inline ShockFloat shock_float(const Model<double>& m, double q) {  // Newton iteration in double precision
  typedef Jet<double> N;
  const double ps = std::sqrt(2.) * std::pow(q, -2.5);
  double u = std::sqrt(2 / q) / 6, th = std::pow(.6 * ps / m.A, .25);
  for (int i = 0; i < 100; i++) {
    N p, B, p2, B2;
    flux_and_bernoulli(m, N(q), N(u, 1, 0), N(th), p, B);
    flux_and_bernoulli(m, N(q), N(u), N(th, 1, 0), p2, B2);
    const double det = p.d1 * B2.d1 - p2.d1 * B.d1;
    const double du = -((p.v - ps) * B2.d1 - p2.d1 * B.v) / det, dt = -(p.d1 * B.v - B.d1 * (p.v - ps)) / det;
    double k = 1;
    while (u + k * du < .4 * u || th + k * dt < .4 * th || u + k * du > 1.8 * u) k *= .5;
    u += k * du;
    th += k * dt;
    if (std::fabs(du) < 1e-15 * u && std::fabs(dt) < 1e-15 * th) break;
  }
  return {u, th};
}
// Enclosure of the shock state S(q) for all q in an interval, with S' and S''.  Interval Newton method (Krawczyk).
struct ShockState {
  Interval u, th, u1, th1, u2, th2;
};
inline ShockState shock_state(const Model<Interval>& m, const Model<double>& f, const Interval& q) {
  typedef Jet<Interval> N;
  const ShockFloat c = shock_float(f, middle(q));
  auto mismatch = [&](const N& Q, const N& u, const N& th, N& e1, N& e2) {
    flux_and_bernoulli(m, Q, u, th, e1, e2);
    e1 = e1 - root(N(2.)) * reciprocal(square(Q) * root(Q));
  };
  Interval m11, m12, m21, m22;
  auto matrix = [&](const Interval& u, const Interval& th) {
    N a, b;
    mismatch(N(q), N(u, 1., 0.), N(th), a, b);
    m11 = a.d1, m21 = b.d1;
    mismatch(N(q), N(u), N(th, 1., 0.), a, b);
    m12 = a.d1, m22 = b.d1;
  };
  matrix(c.u, c.th);
  const double a = middle(m11), b = middle(m12), d = middle(m21), e = middle(m22), det = a * e - b * d;
  const Interval y11(e / det), y12(-b / det), y21(-d / det), y22(a / det);
  N e1, e2;
  mismatch(N(q), N(Interval(c.u)), N(Interval(c.th)), e1, e2);
  const Interval n1 = -(y11 * e1.v + y12 * e2.v), n2 = -(y21 * e1.v + y22 * e2.v);
  double r1 = 1.1 * magnitude(n1) + 1e-15 * c.u, r2 = 1.1 * magnitude(n2) + 1e-15 * c.th;
  for (int k = 0; k < 20; k++) {
    matrix(Interval(c.u) + plusminus(r1), Interval(c.th) + plusminus(r2));
    const Interval k1 = n1 + (Interval(1.) - (y11 * m11 + y12 * m21)) * plusminus(r1) - (y11 * m12 + y12 * m22) * plusminus(r2);
    const Interval k2 = n2 - (y21 * m11 + y22 * m21) * plusminus(r1) + (Interval(1.) - (y21 * m12 + y22 * m22)) * plusminus(r2);
    if (magnitude(k1) < r1 && magnitude(k2) < r2) {
      ShockState s;
      s.u = Interval(c.u) + k1, s.th = Interval(c.th) + k2;
      // compression above 4: this is the shock state, not the trivial solution without a jump (Lemma on the shock state)
      if (!((Interval(4.) * s.u).hi < root(Interval(2.) / q).lo)) throw Refused("shock state");
      matrix(s.u, s.th);
      const Interval idet = reciprocal(m11 * m22 - m12 * m21);
      mismatch(N(q, 1., 0.), N(s.u), N(s.th), e1, e2);
      s.u1 = -((m22 * e1.d1 - m12 * e2.d1) * idet), s.th1 = -((m11 * e2.d1 - m21 * e1.d1) * idet);
      mismatch(N(q, 1., 0.), N(s.u, s.u1, 0.), N(s.th, s.th1, 0.), e1, e2);
      s.u2 = -((m22 * e1.d2 - m12 * e2.d2) * idet), s.th2 = -((m11 * e2.d2 - m21 * e1.d2) * idet);
      return s;
    }
    r1 = 1.2 * std::max(r1, magnitude(k1)), r2 = 1.2 * std::max(r2, magnitude(k2));
  }
  throw Refused("no enclosure of the shock state");
}

// S''(q) from S and S' (second derivative of the two shock equations), for any number type
template <class T>
void shock_second(const Model<Interval>& m, const T& q, const T& u, const T& th, const T& u1, const T& th1, T& u2, T& th2) {
  typedef Jet<T> N;
  auto mismatch = [&](const N& Q, const N& a, const N& b, N& e1, N& e2) {
    flux_and_bernoulli(m, Q, a, b, e1, e2);
    e1 = e1 - root(N(2.)) * reciprocal(square(Q) * root(Q));
  };
  const T one(1.), zero(0.);
  N a, b, c, d, e1, e2;
  mismatch(N(q), N(u, one, zero), N(th), a, b);
  mismatch(N(q), N(u), N(th, one, zero), c, d);
  mismatch(N(q, one, zero), N(u, u1, zero), N(th, th1, zero), e1, e2);
  const T idet = reciprocal(a.d1 * d.d1 - c.d1 * b.d1);
  u2 = zero - (d.d1 * e1.d2 - c.d1 * e2.d2) * idet, th2 = zero - (a.d1 * e2.d2 - b.d1 * e1.d2) * idet;
}
// The same for all q in [q0 - r, q0 + r], sharper: mean value forms, up to the third derivative.
inline ShockState shock_state_box(const Model<Interval>& m, const Model<double>& f, double q0, double r) {
  const ShockState c = shock_state(m, f, Interval(q0));
  if (r == 0) return c;
  const Interval dq = plusminus(r), Q = Interval(q0) + dq;
  ShockState S = shock_state(m, f, Q);
  for (int i = 0; i < 3; i++) {
    S.u1 = c.u1 + S.u2 * dq, S.th1 = c.th1 + S.th2 * dq;
    S.u = c.u + S.u1 * dq, S.th = c.th + S.th1 * dq;
    typedef Dual<Interval> D;
    D u2, th2;
    shock_second(m, D(Q, 1.), D(S.u, S.u1), D(S.th, S.th1), D(S.u1, S.u2), D(S.th1, S.th2), u2, th2);
    S.u2 = c.u2 + u2.d * dq, S.th2 = c.th2 + th2.d * dq;
  }
  return S;
}

// ------------------------------------------------------------------------------------------------ cubic pieces
// The cubic polynomial in w = (t - t0)/h on [0,1] with values f0, f1 and slopes m0, m1 (d/dt) at the ends.
// All four numbers and h are doubles; the coefficients are enclosed, so the polynomial itself is exact.
struct Cubic {
  Interval c0, c1, c2, c3, ih;
  Cubic() {}
  Cubic(double f0, double f1, double m0, double m1, const Interval& h) {
    const Interval step = Interval(f1) - Interval(f0), a = h * Interval(m0), b = h * Interval(m1);
    c0 = f0, c1 = a, c2 = Interval(3.) * step - Interval(2.) * a - b, c3 = a + b - Interval(2.) * step, ih = reciprocal(h);
  }
  Jet<Interval> at(const Interval& w) const {  // value, first and second derivative with respect to t
    return Jet<Interval>(c0 + w * (c1 + w * (c2 + w * c3)), (c1 + w * (Interval(2.) * c2 + Interval(3.) * w * c3)) * ih,
                         (Interval(2.) * c2 + Interval(6.) * w * c3) * square(ih));
  }
  Interval third() const { return Interval(6.) * c3 * square(ih) * ih; }
};
