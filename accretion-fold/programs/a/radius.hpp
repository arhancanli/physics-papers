// Radius functions: enclosure of u(1) and of its derivatives for all shock radii and luminosities of a box.
//
// The flow with shock radius q is written with s in [0,1], x = q - (q-1) s, so that s = 0 is the shock and s = 1 the
// inner radius for every q.  Y(s; q, lambda) = (u, theta) solves Y' = G(s, Y, q, lambda), Y(0) = S(q).
//
// 1. A floating-point path (piecewise cubic in s) approximates, at the centre (q0, lambda0) of the box, Y, Y_q, Y_qq,
//    Y_lambda and two solutions e1, e2 of the linearised equation (e1 followed inwards, e2 followed outwards).
// 2. The proof writes every deviation as  e1 xi_1 + e2 xi_2  and shows |xi_j(s)| <= r_j(s), where the radius
//    functions r_j are piecewise linear and satisfy  r' >= defect + K r.  Nothing is integrated step by step with
//    enclosures of the solution; only this inequality is checked on every piece.
#pragma once
#include "model.hpp"
#include <vector>

struct Box {
  double q0, rq;    // shock radii q0 - rq ... q0 + rq
  double l0, rl;    // lambda between l0 - rl and l0 + rl
  bool second;      // also enclose the second derivative in q
};
struct Endpoint {   // enclosures at s = 1, that is at the inner radius
  Interval u_center;               // u(1) for the centre of the box
  Interval u, u_q, u_l, u_qq;      // for all (q, lambda) of the box
  int pieces;
};

namespace radius {
enum { YU, YT, QU, QT, QQU, QQT, LU, LT, E1U, E1T, E2U, E2T, COMPONENTS };

// right-hand side G for any number type
template <class N, class C>
void rhs(const Model<C>& m, const N& s, const N& u, const N& th, const N& q, const N& l, N& du, N& dth) {
  const N length = q - N(1.);
  N a, b;
  slopes(m, q - length * s, u, th, l, a, b);
  du = N(0.) - length * a, dth = N(0.) - length * b;
}

struct Path {
  std::vector<double> s;
  std::vector<std::vector<double>> f, d;  // values and slopes of all components at the nodes
  bool dense = false;                     // the path was given up because the flow became very slow
};

typedef std::vector<double> Vec;
typedef Jet<double> JD;

// slopes of the first ten components (everything that is followed inwards)
inline Vec forward(const Model<double>& m, double s, const Vec& y, double q, double l) {
  Vec r(COMPONENTS, 0.);
  JD a, b;
  rhs(m, JD(s), JD(y[YU], y[QU], y[QQU]), JD(y[YT], y[QT], y[QQT]), JD(q, 1, 0), JD(l), a, b);
  r[YU] = a.v, r[YT] = b.v, r[QU] = a.d1, r[QT] = b.d1, r[QQU] = a.d2, r[QQT] = b.d2;
  rhs(m, JD(s), JD(y[YU], y[LU], 0), JD(y[YT], y[LT], 0), JD(q), JD(l, 1, 0), a, b);
  r[LU] = a.d1, r[LT] = b.d1;
  rhs(m, JD(s), JD(y[YU], y[E1U], 0), JD(y[YT], y[E1T], 0), JD(q), JD(l), a, b);
  r[E1U] = a.d1, r[E1T] = b.d1;
  return r;
}

// The floating-point path. Returns false if the flow ends at a sonic point. Proves nothing.
inline bool make_path(const Model<double>& m, double q, double l, double eps, Path& P, bool frame = true) {
  P.s.clear(), P.f.clear(), P.d.clear(), P.dense = false;
  const double e = 1e-5 * q;
  const ShockFloat c = shock_float(m, q), a = shock_float(m, q - e), b = shock_float(m, q + e);
  Vec y(COMPONENTS, 0.);
  y[YU] = c.u, y[YT] = c.th;
  y[QU] = (b.u - a.u) / (2 * e), y[QT] = (b.th - a.th) / (2 * e);
  y[QQU] = (b.u - 2 * c.u + a.u) / (e * e), y[QQT] = (b.th - 2 * c.th + a.th) / (e * e);
  y[E1U] = c.u, y[E1T] = 0;
  auto add = [](const Vec& a, double h, const Vec& b) {
    Vec r(a);
    for (size_t i = 0; i < r.size(); i++) r[i] += h * b[i];
    return r;
  };
  double s = 0;
  while (true) {
    if (!(sonic_determinant(m, q - (q - 1) * s, y[YU], y[YT]) < 0)) return false;
    const Vec k1 = forward(m, s, y, q, l);
    P.s.push_back(s), P.f.push_back(y), P.d.push_back(k1);
    if (s == 1) break;
    JD g1, g2, g3, g4;
    rhs(m, JD(s), JD(y[YU], 1, 0), JD(y[YT]), JD(q), JD(l), g1, g2);
    rhs(m, JD(s), JD(y[YU]), JD(y[YT], 1, 0), JD(q), JD(l), g3, g4);
    const double rate = std::fabs(k1[YU]) / y[YU] + std::fabs(k1[YT]) / y[YT] + std::fabs(g1.d1) + std::fabs(g4.d1) + 1;
    double h = eps / rate;
    if (s + 1.3 * h >= 1) h = 1 - s;
    const Vec k2 = forward(m, s + h / 2, add(y, h / 2, k1), q, l), k3 = forward(m, s + h / 2, add(y, h / 2, k2), q, l),
              k4 = forward(m, s + h, add(y, h, k3), q, l);
    for (int i = 0; i < E2U; i++) y[i] += h / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]);
    if (!(y[YU] > 0 && y[YT] > 0) || P.s.size() > 20000) return false;
    if ((P.dense = y[YU] < 1e-4 * m.J)) return false;
    s = h == 1 - s ? 1 : s + h;
  }
  if (!frame) return true;
  // e2: from s = 1 back to the shock, along the path just computed
  double z[2] = {0, P.f.back()[YT]};
  for (size_t k = P.s.size(); k-- > 0;) {
    auto slope = [&](double w, const double* v, double* out) {  // w: position in the piece k, k+1
      double u = P.f[k][YU], t = P.f[k][YT];
      if (w > 0) {
        const double h = P.s[k + 1] - P.s[k], w2 = w * w, w3 = w2 * w;
        auto her = [&](int i) {
          return (2 * w3 - 3 * w2 + 1) * P.f[k][i] + (w3 - 2 * w2 + w) * h * P.d[k][i] + (3 * w2 - 2 * w3) * P.f[k + 1][i] +
                 (w3 - w2) * h * P.d[k + 1][i];
        };
        u = her(YU), t = her(YT);
      }
      JD a, b;
      rhs(m, JD(P.s[k] + (w > 0 ? w * (P.s[k + 1] - P.s[k]) : 0.)), JD(u, v[0], 0), JD(t, v[1], 0), JD(q), JD(l), a, b);
      out[0] = a.d1, out[1] = b.d1;
    };
    double k1[2], k2[2], k3[2], k4[2], v[2];
    if (k + 1 < P.s.size()) {
      const double h = P.s[k + 1] - P.s[k];
      slope(1, z, k1);
      for (int i = 0; i < 2; i++) v[i] = z[i] - h / 2 * k1[i];
      slope(.5, v, k2);
      for (int i = 0; i < 2; i++) v[i] = z[i] - h / 2 * k2[i];
      slope(.5, v, k3);
      for (int i = 0; i < 2; i++) v[i] = z[i] - h * k3[i];
      slope(0, v, k4);
      for (int i = 0; i < 2; i++) z[i] -= h / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]);
    }
    slope(0, z, k1);
    P.f[k][E2U] = z[0], P.f[k][E2T] = z[1], P.d[k][E2U] = k1[0], P.d[k][E2T] = k1[1];
  }
  return true;
}

// e1 is re-followed from the direction at the shock that is perpendicular to e2 (in relative units)
inline void turn_e1(const Model<double>& m, double q, double l, Path& P) {
  const Vec& a = P.f[0];
  double v[2] = {-a[E2T] / a[YT] * a[YU], a[E2U] / a[YU] * a[YT]};
  const double n = std::hypot(v[0] / a[YU], v[1] / a[YT]);
  v[0] /= n, v[1] /= n;
  auto slope = [&](size_t k, double w, const double* z, double* out) {
    double u = P.f[k][YU], t = P.f[k][YT], s = P.s[k];
    if (w > 0) {
      const double h = P.s[k + 1] - P.s[k], w2 = w * w, w3 = w2 * w;
      auto her = [&](int i) {
        return (2 * w3 - 3 * w2 + 1) * P.f[k][i] + (w3 - 2 * w2 + w) * h * P.d[k][i] + (3 * w2 - 2 * w3) * P.f[k + 1][i] +
               (w3 - w2) * h * P.d[k + 1][i];
      };
      u = her(YU), t = her(YT), s += w * h;
    }
    JD a, b;
    rhs(m, JD(s), JD(u, z[0], 0), JD(t, z[1], 0), JD(q), JD(l), a, b);
    out[0] = a.d1, out[1] = b.d1;
  };
  for (size_t k = 0; k < P.s.size(); k++) {
    double k1[2], k2[2], k3[2], k4[2], z[2];
    slope(k, 0, v, k1);
    P.f[k][E1U] = v[0], P.f[k][E1T] = v[1], P.d[k][E1U] = k1[0], P.d[k][E1T] = k1[1];
    if (k + 1 == P.s.size()) break;
    const double h = P.s[k + 1] - P.s[k];
    for (int i = 0; i < 2; i++) z[i] = v[i] + h / 2 * k1[i];
    slope(k, .5, z, k2);
    for (int i = 0; i < 2; i++) z[i] = v[i] + h / 2 * k2[i];
    slope(k, .5, z, k3);
    for (int i = 0; i < 2; i++) z[i] = v[i] + h * k3[i];
    slope(k, 1, z, k4);
    for (int i = 0; i < 2; i++) v[i] += h / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]);
  }
}

struct Pair {
  Interval u, t;
};
// The matrix with the columns e1, e2 and its inverse
struct Frame {
  Interval a, b, c, d, i11, i12, i21, i22;
  Frame(const Interval& e1u, const Interval& e2u, const Interval& e1t, const Interval& e2t) : a(e1u), b(e2u), c(e1t), d(e2t) {
    const Interval idet = reciprocal(a * d - b * c);
    i11 = d * idet, i12 = -(b * idet), i21 = -(c * idet), i22 = a * idet;
  }
  Pair spread(const double* r) const {  // all e1 xi_1 + e2 xi_2 with |xi_j| <= r_j
    return {a * plusminus(r[0]) + b * plusminus(r[1]), c * plusminus(r[0]) + d * plusminus(r[1])};
  }
  void coordinates(const Pair& z, double* size) const {
    size[0] = magnitude(i11 * z.u + i12 * z.t), size[1] = magnitude(i21 * z.u + i22 * z.t);
  }
};

enum { STATE, IN_Q, IN_L, ALONG_E1, ALONG_E2, IN_QQ, FAMILIES };

// The actual point differs from the centre (middle of the piece, centre of the box, on the path) by a step z in s and by
//   delta_q * (direction FROM_Q) + delta_l * (direction FROM_L) + (deviation FROM_REST)
//   + xi_1 * (direction FROM_SLOPE1) + xi_2 * (direction FROM_SLOPE2),
// the last two only for the path of Y_q.  Keeping the directions apart preserves the correlation of u and theta.
enum { FROM_Q, FROM_L, FROM_REST, FROM_SLOPE1, FROM_SLOPE2, DIRECTIONS };
struct Varying {
  Interval centre, centre_rate;   // value and d/ds at the centre
  Interval range, rate, rate2;    // value, first and second s-derivative over the piece and the box
  Interval direction[DIRECTIONS];
};
// Taylor's formula in s, then the mean value theorem from the path to the actual point, give for a residual R
//   R(actual)  in  R(centre) + R_s(centre) z + R_ss(range) z^2/2 + sum over directions (dR(range) in this direction) * factor,
// |z| <= half a piece.  All terms are computed by the same function "residuals" with different kinds of numbers.
struct AtCentre {
  typedef Dual<Interval> Number;
  Number operator()(const Varying& a) const { return Number(a.centre, a.centre_rate); }
};
struct AlongPiece {
  typedef Jet<Interval> Number;
  Number operator()(const Varying& a) const { return Number(a.range, a.rate, a.rate2); }
};
struct Across {
  typedef Dual<Interval> Number;
  int direction;
  Number operator()(const Varying& a) const { return Number(a.range, a.direction[direction]); }
};

struct Piece {  // everything the residuals depend on, for one piece and the whole box
  Varying s, q, l;
  Varying path[COMPONENTS], slope[COMPONENTS];  // the path and its s-derivative (nothing but s varies)
  Varying u, th, u_q, th_q;                     // the actual flow and its q-derivative
};
// Residuals "right-hand side minus slope of the path".  Families first ... last are computed.
template <class Kind>
void residuals(const Model<Interval>& m, const Piece& c, const Box& b, const Kind& kind, int first, int last,
               typename Kind::Number out[FAMILIES][2]) {
  typedef typename Kind::Number T;
  typedef Jet<T> N;
  static const int component[FAMILIES] = {YU, QU, LU, E1U, E2U, QQU};
  const T zero(0.), one(1.), s = kind(c.s), q = kind(c.q), l = kind(c.l), u = kind(c.u), th = kind(c.th);
  for (int family = first; family <= last; family++) {
    const int i = component[family];
    const T y0 = kind(c.path[i]), y1 = kind(c.path[i + 1]);
    N a, e;
    T Ru, Rt;
    if (family == STATE) {  // the path itself, at the centre of the box
      rhs(m, N(s), N(y0), N(y1), N(b.q0), N(b.l0), a, e);
      Ru = a.v, Rt = e.v;
    } else if (family == IN_QQ) {
      rhs(m, N(s), N(u, kind(c.u_q), y0), N(th, kind(c.th_q), y1), N(q, one, zero), N(l), a, e);
      Ru = a.d2, Rt = e.d2;
    } else {
      const T dq = family == IN_Q ? one : zero, dl = family == IN_L ? one : zero;
      rhs(m, N(s), N(u, y0, zero), N(th, y1, zero), N(q, dq, zero), N(l, dl, zero), a, e);
      Ru = a.d1, Rt = e.d1;
    }
    out[family][0] = Ru - kind(c.slope[i]), out[family][1] = Rt - kind(c.slope[i + 1]);
  }
}
}  // namespace radius

// The enclosure. Throws Refused if the inequality for the radius functions cannot be verified.
inline Endpoint enclose(const Model<Interval>& m, const Model<double>& f, const Box& b, double eps) {
  using namespace radius;
  Path P;
  if (!make_path(f, b.q0, b.l0, eps, P)) throw Refused("floating-point flow ends at a sonic point");
  turn_e1(f, b.q0, b.l0, P);
  const Interval dq = plusminus(b.rq), dl = plusminus(b.rl);
  const int last = b.second ? IN_QQ : ALONG_E2;
  const bool used[FAMILIES] = {true, true, true, false, false, b.second};  // families that have radius functions

  // start: distance of the path from the shock state and its derivatives, in the frame e1, e2
  double r[FAMILIES][2] = {};
  {
    const Vec& a = P.f[0];
    const Frame T(a[E1U], a[E2U], a[E1T], a[E2T]);
    const ShockState c = shock_state(m, f, Interval(b.q0)), S = shock_state_box(m, f, b.q0, b.rq);
    T.coordinates({c.u - Interval(a[YU]), c.th - Interval(a[YT])}, r[STATE]);
    T.coordinates({S.u1 - Interval(a[QU]), S.th1 - Interval(a[QT])}, r[IN_Q]);
    T.coordinates({S.u2 - Interval(a[QQU]), S.th2 - Interval(a[QQT])}, r[IN_QQ]);
  }

  for (size_t k = 0; k + 1 < P.s.size(); k++) {
    const Interval h = Interval(P.s[k + 1]) - Interval(P.s[k]), half = Interval(-.5, .5) * h;
    const Interval eighth = Interval(0, .125) * square(h);  // range of z^2/2
    Piece piece;
    piece.s = {Interval(P.s[k]) + Interval(.5) * h, 1., Interval(P.s[k], P.s[k + 1]), 1., 0., {}};
    piece.q = {b.q0, 0., Interval(b.q0) + dq, 0., 0., {1., 0., 0., 0., 0.}};
    piece.l = {b.l0, 0., Interval(b.l0) + dl, 0., 0., {0., 1., 0., 0., 0.}};
    for (int i = 0; i < COMPONENTS; i++) {
      const Cubic c(P.f[k][i], P.f[k + 1][i], P.d[k][i], P.d[k + 1][i], h);
      const Jet<Interval> z = c.at(.5), Z = c.at(Interval(0, 1));
      const Interval slope = z.d1 + Z.d2 * half;
      piece.path[i] = {z.v, z.d1, z.v + slope * half, slope, Z.d2, {}};
      piece.slope[i] = {z.d1, z.d2, slope, Z.d2, c.third(), {}};
    }
    const Frame T(piece.path[E1U].range, piece.path[E2U].range, piece.path[E1T].range, piece.path[E2T].range);
    // the terms at the centre do not depend on the deviations
    piece.u = piece.path[YU], piece.th = piece.path[YT], piece.u_q = piece.path[QU], piece.th_q = piece.path[QT];
    Dual<Interval> centre[FAMILIES][2];
    residuals(m, piece, b, AtCentre(), STATE, last, centre);

    double R[FAMILIES][2];  // proposed radii at the end of the piece (they increase, so they hold on the whole piece)
    for (int i = 0; i < FAMILIES; i++)
      for (int j = 0; j < 2; j++) R[i][j] = 1.02 * r[i][j] + 1e-14;
    bool verified = false;
    for (int attempt = 0; attempt < 14 && !verified; attempt++) {
      const Pair rest = T.spread(R[STATE]), in_q = T.spread(R[IN_Q]), in_l = T.spread(R[IN_L]);
      const Interval Yq_u = piece.path[QU].range + in_q.u, Yq_t = piece.path[QT].range + in_q.t;
      const Interval Yl_u = piece.path[LU].range + in_l.u, Yl_t = piece.path[LT].range + in_l.t;
      piece.u.range = piece.path[YU].range + rest.u + Yq_u * dq + Yl_u * dl;
      piece.th.range = piece.path[YT].range + rest.t + Yq_t * dq + Yl_t * dl;
      piece.u.direction[FROM_Q] = Yq_u, piece.u.direction[FROM_L] = Yl_u, piece.u.direction[FROM_REST] = rest.u;
      piece.th.direction[FROM_Q] = Yq_t, piece.th.direction[FROM_L] = Yl_t, piece.th.direction[FROM_REST] = rest.t;
      piece.u_q.range = Yq_u, piece.th_q.range = Yq_t;
      piece.u_q.direction[FROM_SLOPE1] = piece.path[E1U].range, piece.th_q.direction[FROM_SLOPE1] = piece.path[E1T].range;
      piece.u_q.direction[FROM_SLOPE2] = piece.path[E2U].range, piece.th_q.direction[FROM_SLOPE2] = piece.path[E2T].range;
      const Interval factor[DIRECTIONS] = {dq, dl, 1., plusminus(R[IN_Q][0]), plusminus(R[IN_Q][1])};

      Jet<Interval> along[FAMILIES][2];
      residuals(m, piece, b, AlongPiece(), STATE, last, along);
      Interval total[FAMILIES][2];
      for (int i = 0; i <= last; i++)
        for (int j = 0; j < 2; j++) total[i][j] = centre[i][j].v + centre[i][j].d * half + along[i][j].d2 * eighth;
      for (int d = 0; d < DIRECTIONS; d++) {
        const int first = d < FROM_SLOPE1 ? IN_Q : IN_QQ;  // only Y_qq depends on Y_q
        if (first > last) continue;
        Dual<Interval> across[FAMILIES][2];
        residuals(m, piece, b, Across{d}, first, last, across);
        for (int i = first; i <= last; i++)
          for (int j = 0; j < 2; j++) total[i][j] = total[i][j] + across[i][j].d * factor[d];
      }
      double defect[FAMILIES][2] = {};
      for (int i = 0; i <= last; i++) T.coordinates({total[i][0], total[i][1]}, defect[i]);

      verified = true;
      double next[FAMILIES][2] = {};
      for (int i = 0; i < FAMILIES; i++)
        for (int j = 0; j < 2 && used[i]; j++) {
          // r + h (defect + K R) <= R
          const Interval growth = Interval(defect[ALONG_E1][j]) * Interval(R[i][0]) + Interval(defect[ALONG_E2][j]) * Interval(R[i][1]);
          next[i][j] = (Interval(r[i][j]) + h * (Interval(defect[i][j]) + growth)).hi;
          if (!(next[i][j] <= R[i][j])) verified = false;
        }
      for (int i = 0; i < FAMILIES; i++)
        for (int j = 0; j < 2; j++) {
          if (verified)
            r[i][j] = next[i][j];
          else
            R[i][j] = 1.03 * std::max(R[i][j], next[i][j]) + 1e-16;
        }
    }
    if (!verified) throw Refused("radius functions");
  }

  const Vec& z = P.f.back();
  const Frame T(z[E1U], z[E2U], z[E1T], z[E2T]);
  Endpoint out;
  out.u_center = Interval(z[YU]) + T.spread(r[STATE]).u;
  out.u_q = Interval(z[QU]) + T.spread(r[IN_Q]).u;
  out.u_l = Interval(z[LU]) + T.spread(r[IN_L]).u;
  out.u_qq = b.second ? Interval(z[QQU]) + T.spread(r[IN_QQ]).u : Interval(-1e300, 1e300);
  out.u = out.u_center + out.u_q * dq + out.u_l * dl;
  out.pieces = int(P.s.size()) - 1;
  return out;
}

// floating-point value and derivatives of u(1); the result is 1, or 0 for a flow that ends at a sonic point, or -1 for a
// flow that becomes very slow
inline int endpoint_float(const Model<double>& f, double q, double l, double eps, double& u, double& u_q, double& u_l) {
  radius::Path P;
  if (!radius::make_path(f, q, l, eps, P, false)) return P.dense ? -1 : 0;
  const radius::Vec& z = P.f.back();
  u = z[radius::YU], u_q = z[radius::QU], u_l = z[radius::LU];
  return 1;
}
