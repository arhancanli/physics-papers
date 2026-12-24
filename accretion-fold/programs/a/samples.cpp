// samples RATE NUMBER SEED : prints enclosures for boxes chosen at random, for the comparison with raw values
// (check_samples.py).  Lines:  box q0 rq L0 rL  u.lo u.hi  uq.lo uq.hi  uL.lo uL.hi  uqq.lo uqq.hi     (u in units of J)
//                              fast q1 q2 L bound     every flow with luminosity >= L is choked or has u(1)/J >= bound
//                              dense q1 q2 L bound    every flow with luminosity <= L has u(1)/J <= bound
#include "barrier.hpp"
#include "radius.hpp"
#include <cstdio>
#include <cstdlib>
#include <random>

int main(int argc, char** argv) {
  if (argc < 4) return 2;
  const double rate = atof(argv[1]);
  const int number = atoi(argv[2]);
  std::mt19937_64 random(atoi(argv[3]));
  auto between = [&](double a, double b) { return a + (b - a) * std::uniform_real_distribution<double>(0, 1)(random); };
  const auto m = make_model<Interval>(rate);
  const auto f = make_model<double>(rate);
  int done = 0;
  for (int attempt = 0; done < number && attempt < 50 * number; attempt++) {
    // a point near the curve: random radius, luminosity by bisection
    const double q = between(rate < .5 ? 2.5 : 1.3, rate < .5 ? 7 : 3 / std::sqrt(rate));
    double lo = 0, hi = 2, u, uq, ul;
    for (int i = 0; i < 50; i++) {
      const double l = .5 * (lo + hi);
      const int kind = endpoint_float(f, q, l, .05, u, uq, ul);
      (kind == 0 || (kind == 1 && u > f.J) ? hi : lo) = l;
    }
    const double unit = f.luminosity, J = f.J;
    try {
      const Box b = {q, q * between(1e-4, 1.5e-3), lo * between(.97, 1.03), lo * between(1e-4, 2e-3), true};
      const Endpoint e = enclose(m, f, b, .04);
      printf("box %.17g %.17g %.17g %.17g %.9g %.9g %.9g %.9g %.9g %.9g %.9g %.9g\n", b.q0, b.rq, b.l0 / unit, b.rl / unit, e.u.lo / J, e.u.hi / J,
             e.u_q.lo / J, e.u_q.hi / J, e.u_l.lo / J * unit, e.u_l.hi / J * unit, e.u_qq.lo / J, e.u_qq.hi / J);
      for (int fast = 0; fast < 2; fast++) {
        barrier::Setup s = {fast == 1, q, q * between(1, 1.01), lo * (fast ? between(1.02, 1.3) : between(.6, .97)), 0, false};
        double ratio = -1;
        barrier::excluded(m, f, s, &ratio);
        if (ratio > 0) printf("%s %.17g %.17g %.17g %.9g\n", fast ? "fast" : "dense", s.q1, s.q2, s.lambda / unit, ratio);
      }
      done++;
    } catch (Refused&) {
    }
  }
  return done == number ? 0 : 1;
}
