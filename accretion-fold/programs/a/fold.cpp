// fold RATE FRACTION [CELLS] [CONTROL]
//
// Certifies the diagram of stationary solutions for one accretion rate (solar masses per second):
//   (i)   for every luminosity L > L_crit there is no solution, whatever the shock radius;
//   (ii)  in the interval of shock radii [q_a, q_b] every radius belongs to exactly one luminosity Lambda(q);
//         Lambda has exactly one critical point, a strict maximum L_crit = max Lambda;
//   (iii) for q < q_a there is no solution with L >= 0, for q > q_b none with L >= FRACTION * L_crit(float).
// CELLS: file for the list of cells ("-" for none).  CONTROL: a deliberately wrong claim that has to be refused:
//   nofold   Lambda has no critical point              lower    no solution above 0.997 L_crit
//   convex   critical points would have to be minima   gap      a cell of radii is left out
// The last line begins with RESULT and contains PROVED or REFUSED.
#include "barrier.hpp"
#include "radius.hpp"
#include <cstdio>
#include <cstdlib>
#include <ctime>

struct Diagram {
  double rate, fraction;
  std::string control;
  Model<Interval> m;
  Model<double> f;
  double q_fold = 0, l_fold = 0;  // floating-point position of the maximum
  FILE* cells = nullptr;
  double seconds() const { return clock() / double(CLOCKS_PER_SEC); }

  // ---------------------------------------------------------------- floating point: Lambda(q)
  double lambda_float(double q, double guess, double* slope = nullptr) const {
    double lo = -1e300, hi = 1e300, l = guess, u, u_q = 0, u_l = 1;
    const double scale = l_fold > 0 ? l_fold : .05;
    double step = .02 * scale;
    for (int i = 0; i < 200; i++) {
      double next;
      const int kind = endpoint_float(f, q, l, .05, u, u_q, u_l);
      if (kind == 0) {
        hi = l, next = lo > -1e299 ? .5 * (lo + hi) : l - (step *= 1.5);
      } else if (kind < 0) {
        lo = l, next = hi < 1e299 ? .5 * (lo + hi) : l + (step *= 1.5);
      } else {
        const double e = std::log(u / f.J) * u / u_l;
        (e > 0 ? hi : lo) = l;
        next = l - std::max(-.3 * scale, std::min(.3 * scale, e));
        if (std::fabs(e) < 1e-13 * scale) break;
        if (!(next > lo && next < hi)) next = .5 * (lo + hi);
      }
      if (hi - lo < 1e-14 * scale) break;
      l = next;
    }
    if (slope) *slope = -u_q / u_l;
    return l;
  }
  void find_fold() {
    double q = 1.2, l = 0, best = -1e300, at = 0;
    for (; q < 100; q *= 1.1) {
      l = lambda_float(q, l);
      if (l > best) best = l, at = q;
      if (best > 0 && l < .95 * best) break;
    }
    double a = at / 1.11, b = at * 1.11, slope;
    for (int i = 0; i < 45; i++) {
      const double c = .5 * (a + b);
      lambda_float(c, best, &slope);
      (slope > 0 ? a : b) = c;
    }
    q_fold = .5 * (a + b), l_fold = lambda_float(q_fold, best);
  }
  double unit() const { return f.luminosity; }  // lambda per 10^52 erg/s

  // ---------------------------------------------------------------- one interval of shock radii near the curve
  struct Cell {
    char kind;                // L: Lambda' > 0;  R: Lambda' < 0;  F: Lambda' = 0 implies Lambda'' < 0
    double low, high;         // all solutions of the cell have lambda in [low, high]
    double centre_low;        // lower bound of Lambda at the middle of the cell
    double band_low, band_high;
    int boxes;
  };
  double up = .02, down = .02, extra = 4e-4;  // adaptive widths in units of l_fold
  std::string why;

  bool curve_cell(double q1, double q2, Cell& c) {
    const double q0 = .5 * (q1 + q2), rq = std::max(q2 - q0, q0 - q1) * (1 + 1e-14) + 1e-16;
    double slope;
    const double l0 = lambda_float(q0, l_fold * .9, &slope);
    c.boxes = 0;
    // 1. barriers: all solutions with lambda >= 0 lie between band_low and band_high
    bool ok = false;
    for (int i = 0; i < 9 && !ok; i++) {
      c.band_high = l0 + up * l_fold;
      ok = barrier::excluded(m, f, barrier::Setup{true, q1, q2, c.band_high, 0, false}, nullptr, &why);
      up *= ok ? .97 : 1.3;
    }
    if (!ok) return why = "upper barrier: " + why, false;
    ok = false;
    for (int i = 0; i < 9 && !ok; i++) {
      c.band_low = l0 - down * l_fold;
      ok = c.band_low <= 0 || barrier::excluded(m, f, barrier::Setup{false, q1, q2, c.band_low, 0, false}, nullptr, &why);
      if (c.band_low > 0 || !ok) down *= ok ? .97 : 1.3;
    }
    if (!ok) return why = "lower barrier: " + why, false;

    // 2. the box around the curve: u(1) increases with lambda and crosses J exactly once for every q
    double w = 0;
    const bool near = std::fabs(q0 / q_fold - 1) < .12;
    const double fine = rate < .5 ? .02 : .035;  // size of the pieces; the long flows at the lowest rate need finer ones
    ok = false;
    for (int attempt = 0; attempt < 8 && !ok; attempt++) try {
      w = 1.2 * std::fabs(slope) * rq + extra * l_fold;
      const Endpoint e = enclose(m, f, Box{q0, rq, l0, w, near}, near ? fine : 1.4 * fine);
      c.boxes++;
      if (!(e.u_l.lo > 0)) return why = "u_lambda", false;
      const Interval across_q = e.u_center + e.u_q * plusminus(rq), room = e.u_l * Interval(w);
      if (!((across_q - room).hi < m.J.lo && (across_q + room).lo > m.J.hi)) {
        extra = std::min(extra * 1.3, 3e-3);
        why = "crossing";
        continue;
      }
      if (e.u_q.hi < 0)
        c.kind = 'L';
      else if (e.u_q.lo > 0)
        c.kind = 'R';
      else if (near && (control == "convex" ? e.u_qq.hi < 0 : e.u_qq.lo > 0) && control != "nofold")
        c.kind = 'F';
      else {
        why = "sign of the slope";
        if (!near || extra < 1.2e-4) return false;
        extra = std::max(extra * .7, 1e-4);  // a thinner box has sharper derivatives
        continue;
      }
      const Interval shift = (m.J - across_q) / e.u_l, middle_shift = (m.J - e.u_center) / e.u_l;
      c.low = (Interval(l0) + shift).lo, c.high = (Interval(l0) + shift).hi, c.centre_low = (Interval(l0) + middle_shift).lo;
      ok = true;
    } catch (Refused& r) {
      return why = std::string("curve box: ") + r.what(), false;
    }
    if (!ok) return false;
    extra = std::max(extra * .97, 1e-4);

    // 3. the rest of the band: u(1) < J below, u(1) > J above
    return sweep(q0, rq, l0, l0 - w, c.band_low, w, c.boxes) && sweep(q0, rq, l0, l0 + w, c.band_high, w, c.boxes);
  }

  // Boxes for the radii q0 - rq ... q0 + rq and all lambda from "at" to "end": u(1) < J if end < at, u(1) > J if end > at.
  // l0 = Lambda(q0) and w (width of the box around the curve) only steer the choice of the boxes.
  bool sweep(double q0, double rq, double l0, double at, double end, double w, int& boxes) {
    const int side = end < at ? -1 : 1;
    double half = std::max(w, 1e-3 * l_fold), pieces = rate < .5 ? .022 : .05;
    while (side < 0 ? at > end : at < end) {
      const double centre = at + side * half, r = half * (1 + 1e-12) + 1e-15;
      bool fits = false;
      try {
        const Endpoint e = enclose(m, f, Box{q0, rq, centre, r, false}, pieces);
        boxes++;
        fits = side < 0 ? e.u.hi < m.J.lo : e.u.lo > m.J.hi;
      } catch (Refused&) {
      }
      if (fits) {
        at = centre + side * half, half *= 1.3;
        if (std::fabs(at - l0) > 6e-3 * l_fold) pieces = std::max(pieces, std::min(pieces * 1.3, .05));  // coarser far from the curve
      } else if ((half *= .6) < 1e-4 * l_fold) {
        if (pieces > .015) {  // finer pieces before smaller boxes
          pieces *= .6, half = 1e-3 * l_fold;
          continue;
        }
        if (std::fabs(at - l0) < 3 * w) extra = std::min(extra * 1.5, 3e-3);
        return why = "band", false;
      }
    }
    return true;
  }

  // Radii beyond the curve: no solution with lambda >= l1.  One barrier, or a barrier from a larger lambda on and boxes below it.
  // Result 2: barrier alone; 1: with boxes; 0: not proved.
  int far_cell(double q1, double q2, double l1, int& boxes) {
    if (rate >= .5) return barrier::excluded(m, f, barrier::Setup{true, q1, q2, l1, 0, control != "lower"}, nullptr, &why) ? 2 : 0;
    const double q0 = .5 * (q1 + q2), rq = std::max(q2 - q0, q0 - q1) * (1 + 1e-14) + 1e-16, l0 = lambda_float(q0, l_fold * .9);
    if (l0 + .8 * up * l_fold < l1 && barrier::excluded(m, f, barrier::Setup{true, q1, q2, l1, 0, control != "lower"}, nullptr, &why)) return 2;
    if (q2 / q1 > 1.0021) return 0;  // too wide for boxes
    for (int i = 0; i < 6; i++) {
      const double high = l0 + up * l_fold;
      if (high > l1 && barrier::excluded(m, f, barrier::Setup{true, q1, q2, high, 0, false}, nullptr, &why)) {
        up *= .97;
        return sweep(q0, rq, l0, l1, high, 1e-3 * l_fold, boxes) ? 1 : 0;
      }
      up *= 1.3;
    }
    return 0;
  }

  // ---------------------------------------------------------------- shock radii beyond every bound (Lemma on the far zone)
  // lambda' = 0.999 lambda1, B* = lambda'^2/8, P* = x^2 p <= lambda'/4 + sqrt2 w with w = x^(-1/2).
  bool tail(double lambda1, double& q_m, double& ratio) {
    const Interval l1(lambda1), l = l1 * decimal(.999), Bs = square(l) / Interval(8.), r2 = root(Interval(2.));
    for (q_m = 100; q_m < 1e6; q_m *= 1.5) {
      const Interval X(q_m), wm = root(Interval(1.) / X);
      const Interval P = l / Interval(4.) + r2 * wm, c = P / m.A;
      bool ok = (m.beta * c * root(c) / X).hi <= (l1 * (Interval(1.) - decimal(.999))).lo;  // cooling is at most a thousandth
      const int pieces = 400;
      for (int i = 0; i < pieces && ok; i++) {
        const Interval w = wm * Interval(double(i) / pieces, double(i + 1) / pieces) + plusminus(1e-15), w2 = square(w);
        const Interval pi = l / Interval(4.) + r2 * w, bound = l / Interval(2.) + Interval(2.5) * r2 * w;
        const Interval slow = (Bs + w2) / (Interval(4.) * pi), fast = pi / decimal(1.6);
        ok = (w2 / slow + Interval(2.) * slow).hi <= bound.lo && (w2 / fast + Interval(2.) * fast).hi <= bound.lo;
      }
      if (!ok) continue;
      const double flux = (P / square(X)).hi * (1 + 1e-12);
      if (barrier::excluded(m, f, barrier::Setup{true, q_m, q_m, lambda1, flux, true}, &ratio, &why)) return true;
    }
    return false;
  }

  int run() {
    m = make_model<Interval>(rate), f = make_model<double>(rate);
    find_fold();
    printf("rate %.4f: floating-point fold at q = %.6f, r_s = %.3f km, L = %.5f e52 erg/s; J %.8f A %.8g lambda per e52 %.8g\n", rate, q_fold,
           30 * q_fold, l_fold / unit(), f.J, f.A, unit());
    auto refuse = [&](const char* where, double q) {
      printf("RESULT rate %.4f REFUSED %s at q = %.6f (%s) time %.0f s\n", rate, where, q, why.c_str(), seconds());
      return 1;
    };
    const double l_far = fraction * l_fold * (1 - 1e-9);

    // part 1: small shock radii, no solution with lambda >= 0
    double q = 1, width = .004;
    int n1 = 0, n2 = 0, n3 = 0;
    while (true) {
      const double next = q * (1 + width);
      if (barrier::excluded(m, f, barrier::Setup{true, q, next, 0, 0, true}, nullptr, &why))
        q = next, width = std::min(width * 1.3, .02), n1++;
      else if ((width *= .5) < 4e-4)
        break;
    }
    const double q_a = q;
    printf("part 1: no solution with L >= 0 for r_s/r_n in [1, %.6f], %d intervals, time %.0f s\n", q_a, n1, seconds());

    // part 2: the curve
    width = .002;
    std::string order;
    double lc_low = -1e300, lc_high = -1e300, F1 = 1e300, F2 = 0, q_neg = 0;
    long boxes = 0;
    int nL = 0, nR = 0, nF = 0;
    bool skipped = false;
    while (true) {
      const double next = q * (1 + width);
      Cell c;
      if (curve_cell(q, next, c)) {
        if (control == "gap" && !skipped && q > q_fold * 1.02) {
          skipped = true, q = next * 1.0001;
          continue;
        }
        if (cells) fprintf(cells, "%.9f %.9f %c %.6f %.6f %.6f %.6f\n", q, next, c.kind, c.low / unit(), c.high / unit(), c.band_low / unit(), c.band_high / unit());
        if (cell_end != q && n2) return why = "the cells do not join", refuse("curve", q);
        cell_end = next;
        if (c.band_low < 0) {
          if (c.kind != 'L') return why = "negative band", refuse("curve", q);
          q_neg = next;
        }
        if (order.empty() || order.back() != c.kind) order += c.kind;
        (c.kind == 'L' ? nL : c.kind == 'R' ? nR : nF)++;
        if (c.kind == 'F') F1 = std::min(F1, q), F2 = std::max(F2, next);
        lc_low = std::max(lc_low, c.centre_low), lc_high = std::max(lc_high, c.high);
        boxes += c.boxes, n2++, q = next, width = std::min(width * 1.2, .006);
        // at the lowest rate the barriers are less sharp and the curve cells expensive: leave the curve early
        if (q > q_fold && c.high < (fraction - (rate < .5 ? .006 : 1.6 * up)) * l_fold) break;
      } else if ((width *= .6) < 1e-5)
        return refuse("curve", q);
    }
    const double q_b = q;
    // order of the kinds: starts with L, ends with R; critical points only in F, and all of them are strict maxima
    if (order.front() != 'L' || order.back() != 'R') return why = "order " + order, refuse("curve", q);
    printf("part 2: %d cells (%d with Lambda' > 0, %d with F, %d with Lambda' < 0), order %s, %ld boxes, r_s/r_n in [%.6f, %.6f], time %.0f s\n", n2, nL,
           nF, nR, order.c_str(), boxes, q_a, q_b, seconds());
    printf("        bands reach below L = 0 for r_s/r_n < %.6f; fold radius in [%.5f, %.5f] r_n = [%.3f, %.3f] km\n", q_neg, F1, F2, 30 * F1, 30 * F2);

    // part 3: large shock radii
    double l1 = l_far;
    if (control == "lower") l1 = .997 * l_fold, q = q_fold * .97;
    double q_m, ratio;
    if (!tail(l1, q_m, ratio)) return refuse("far zone", q_m);
    printf("part 3: far zone r_s >= %.0f r_n: u(1)/J >= %.4f\n", q_m, ratio);
    width = .002;
    int far_boxes = 0;
    while (q < q_m) {
      const double next = std::min(q_m, q * (1 + width));
      const int result = far_cell(q, next, l1, far_boxes);
      if (result)
        q = next, width = std::min(width * 1.3, result == 2 ? .02 : .002), n3++;
      else if ((width *= .5) < 1e-5)
        return refuse("large radii", q);
    }
    printf("        r_s/r_n in [%.6f, %.0f]: no solution with L >= %.5f e52 erg/s, %d intervals, %d boxes, time %.0f s\n", q_b, q_m,
           (Interval(l1) / m.luminosity).hi, n3, far_boxes, seconds());
    const double L1 = (Interval(lc_low) / m.luminosity).lo, L2 = (Interval(lc_high) / m.luminosity).hi;
    printf("RESULT rate %.4f PROVED exactly one fold; L_crit in [%.5f, %.5f] e52 erg/s; fold radius in [%.3f, %.3f] km; exactly two solutions for "
           "%.5f <= L < L_crit; time %.0f s\n",
           rate, L1, L2, 30 * F1, 30 * F2, (Interval(l_far) / m.luminosity).hi, seconds());
    return 0;
  }
  double cell_end = 0;
};

int main(int argc, char** argv) {
  if (argc < 3) return fprintf(stderr, "usage: fold RATE FRACTION [CELLS] [CONTROL]\n"), 2;
  setvbuf(stdout, nullptr, _IOLBF, 0);
  Diagram d;
  d.rate = atof(argv[1]), d.fraction = atof(argv[2]);
  if (argc > 3 && std::string(argv[3]) != "-") d.cells = fopen(argv[3], "w"), setvbuf(d.cells, nullptr, _IOLBF, 0);
  if (argc > 4) d.control = argv[4];
  const int status = d.run();
  if (d.cells) fclose(d.cells);
  return status;
}
