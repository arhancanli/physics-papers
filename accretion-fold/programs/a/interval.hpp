// Interval arithmetic with outward rounding, and automatic differentiation on top of it.
//
// Every operation is done in double precision (round to nearest) and the result is widened by 4.5e-16 of its
// size plus 1e-300 on each side.  One operation rounded to nearest is wrong by at most 1.2e-16 of its size, so
// the widened interval contains the exact result, also after the rounding in the widening itself.
// Compile with -ffp-contract=off and without -ffast-math.
#pragma once
#include <algorithm>
#include <cmath>
#include <stdexcept>

// Thrown whenever a proof step is not possible (for example a division by an interval that contains zero).
// A refusal never proves anything; the driver then tries smaller boxes or stops.
struct Refused : std::runtime_error {
  using std::runtime_error::runtime_error;
};

struct Interval {
  double lo, hi;
  Interval() : lo(0), hi(0) {}
  Interval(double x) : lo(x), hi(x) {}
  Interval(double a, double b) : lo(a), hi(b) {}
};

inline Interval widen(double lo, double hi) {
  const double rel = 4.5e-16, tiny = 1e-300;
  return Interval(lo - (std::fabs(lo) * rel + tiny), hi + (std::fabs(hi) * rel + tiny));
}
inline Interval operator+(const Interval& a, const Interval& b) { return widen(a.lo + b.lo, a.hi + b.hi); }
inline Interval operator-(const Interval& a, const Interval& b) { return widen(a.lo - b.hi, a.hi - b.lo); }
inline Interval operator-(const Interval& a) { return Interval(-a.hi, -a.lo); }
inline Interval operator*(const Interval& a, const Interval& b) {
  const double p = a.lo * b.lo, q = a.lo * b.hi, r = a.hi * b.lo, s = a.hi * b.hi;
  return widen(std::min(std::min(p, q), std::min(r, s)), std::max(std::max(p, q), std::max(r, s)));
}
inline Interval reciprocal(const Interval& a) {
  if (!(a.lo > 0 || a.hi < 0)) throw Refused("division by an interval that contains zero");
  return widen(1 / a.hi, 1 / a.lo);
}
inline Interval operator/(const Interval& a, const Interval& b) { return a * reciprocal(b); }
inline Interval square(const Interval& a) {
  if (a.lo >= 0) return widen(a.lo * a.lo, a.hi * a.hi);
  if (a.hi <= 0) return widen(a.hi * a.hi, a.lo * a.lo);
  const double m = std::max(-a.lo, a.hi);
  return Interval(0, widen(0, m * m).hi);
}
inline Interval root(const Interval& a) {
  if (!(a.lo >= 0)) throw Refused("square root of a negative number");
  const Interval r = widen(std::sqrt(a.lo), std::sqrt(a.hi));
  return Interval(std::max(0., r.lo), r.hi);
}
inline Interval plusminus(double r) { return Interval(-r, r); }
inline double middle(const Interval& a) { return .5 * (a.lo + a.hi); }
inline double magnitude(const Interval& a) { return std::max(std::fabs(a.lo), std::fabs(a.hi)); }
inline Interval join(const Interval& a, const Interval& b) { return Interval(std::min(a.lo, b.lo), std::max(a.hi, b.hi)); }
inline Interval decimal(double x) { return widen(x, x); }  // contains the decimal number that x was typed as

// natural logarithm: ln y = 2 (z + z^3/3 + z^5/5 + ...), z = (y-1)/(y+1), with the remainder of the geometric series
inline Interval logarithm_point(double y) {
  const Interval z = (Interval(y) - Interval(1.)) / (Interval(y) + Interval(1.)), z2 = square(z);
  Interval power = z, sum = z;
  for (int k = 3; k < 200; k += 2) {
    power = power * z2;
    sum = sum + power / Interval(double(k));
    if (magnitude(power) < 1e-18) break;
  }
  const double rest = (Interval(magnitude(power)) * z2 / (Interval(1.) - z2)).hi;
  return Interval(2.) * (sum + plusminus(rest));
}
inline Interval logarithm(const Interval& y) {
  if (!(y.lo > 0)) throw Refused("logarithm of a number that is not positive");
  return Interval(logarithm_point(y.lo).lo, logarithm_point(y.hi).hi);
}

// the same names for plain double precision
inline double reciprocal(double a) { return 1 / a; }
inline double square(double a) { return a * a; }
inline double root(double a) { return std::sqrt(a); }
inline double middle(double a) { return a; }

// scaled(c, a): a constant times a number of any of the types below
inline double scaled(double c, double a) { return c * a; }
inline Interval scaled(const Interval& c, const Interval& a) { return c * a; }

// ---------------------------------------------------------------------------------------------------------------
// Dual<T>: value and derivative with respect to the independent variable of the differential equation.
template <class T> struct Dual {
  T v, d;
  Dual() : v(0.), d(0.) {}
  Dual(const T& value, const T& derivative) : v(value), d(derivative) {}
  template <class C> Dual(const C& c) : v(c), d(0.) {}
  friend Dual operator+(const Dual& a, const Dual& b) { return Dual(a.v + b.v, a.d + b.d); }
  friend Dual operator-(const Dual& a, const Dual& b) { return Dual(a.v - b.v, a.d - b.d); }
  friend Dual operator*(const Dual& a, const Dual& b) { return Dual(a.v * b.v, a.v * b.d + a.d * b.v); }
};
template <class T> Dual<T> square(const Dual<T>& a) { return Dual<T>(square(a.v), scaled(2., a.v * a.d)); }
template <class T> Dual<T> reciprocal(const Dual<T>& a) {
  const T r = reciprocal(a.v);
  return Dual<T>(r, T(0.) - a.d * square(r));
}
template <class C, class T> Dual<T> scaled(const C& c, const Dual<T>& a) { return Dual<T>(scaled(c, a.v), scaled(c, a.d)); }

// Jet<T>: value, first and second derivative with respect to one parameter (or one variable).
template <class T> struct Jet {
  T v, d1, d2;
  Jet() : v(0.), d1(0.), d2(0.) {}
  Jet(const T& value, const T& first, const T& second) : v(value), d1(first), d2(second) {}
  template <class C> Jet(const C& c) : v(c), d1(0.), d2(0.) {}
  friend Jet operator+(const Jet& a, const Jet& b) { return Jet(a.v + b.v, a.d1 + b.d1, a.d2 + b.d2); }
  friend Jet operator-(const Jet& a, const Jet& b) { return Jet(a.v - b.v, a.d1 - b.d1, a.d2 - b.d2); }
  friend Jet operator*(const Jet& a, const Jet& b) {
    return Jet(a.v * b.v, a.v * b.d1 + a.d1 * b.v, a.v * b.d2 + scaled(2., a.d1 * b.d1) + a.d2 * b.v);
  }
};
template <class T> Jet<T> square(const Jet<T>& a) {
  return Jet<T>(square(a.v), scaled(2., a.v * a.d1), scaled(2., a.v * a.d2 + square(a.d1)));
}
template <class T> Jet<T> reciprocal(const Jet<T>& a) {
  const T r = reciprocal(a.v), r2 = square(r);
  return Jet<T>(r, T(0.) - a.d1 * r2, (scaled(2., square(a.d1) * r) - a.d2) * r2);
}
template <class T> Dual<T> root(const Dual<T>& a) {
  const T r = root(a.v);
  return Dual<T>(r, scaled(.5, a.d * reciprocal(r)));
}
template <class T> Jet<T> root(const Jet<T>& a) {
  const T r = root(a.v), half = scaled(.5, reciprocal(r)), r1 = a.d1 * half;
  return Jet<T>(r, r1, (a.d2 - scaled(2., square(r1))) * half);
}
template <class C, class T> Jet<T> scaled(const C& c, const Jet<T>& a) {
  return Jet<T>(scaled(c, a.v), scaled(c, a.d1), scaled(c, a.d2));
}
