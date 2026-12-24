// Chain 1, check C8. Ranges of |x1|, |x2|, |x1-x2| and of the osculating a, e of both planets for ALL angles and in the whole box of actions.
// Direct separable summation (no FFT) in double precision; a-priori rounding error below 1200 * 2^-53 * |c|_1 < 1e-12, allowance used 1e-10. Between grid points: gradient at the point + second-order
// remainder with l1 norms. In a cell of half widths h: |f - f(g)| <= sum h_a |d_a f(g)| + F2/2, F2 = bound of the second derivative along the segment, from X1=sum h_a|d_a x|_1, X2=sum h_a h_b |d_ab x|_1 (V1,V2 for v):
//   |x|: X2+X1^2/r ; 1/|x|: X2/r^2+2X1^2/r^3 ; |v|^2: 2V1^2+2VmV2 ; x/|x|: X2/r+1.2(X1/r)^2 ; v h with h=Im(conj(x)v): V2 Xm Vm+2V1 H1+Vm H2.
// usage: chain1_ranges family.bin N1,N2,N3 dx1 dx2 d12 (km) dv1 dv2 (units) [factor on the displacements] [factor on GM]     the two factors are controls
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <complex>
#include <algorithm>
typedef __int128 I;
typedef std::complex<double> cd;
using std::max;
using std::min;
using std::vector;
int main(int c, char **v) {
  FILE *f = fopen(v[1], "rb");
  vector<I> h;
  auto rd = [&](size_t n) {
    vector<I> a(n);
    if (fread(a.data(), 16, n, f) != n)
      exit(3);
    return a;
  };
  int B[3];
  size_t th = 0;
  for (int d = 0; d < 4; d++) {
    auto a = rd(4);
    if (d == 0)
      for (int i = 0; i < 3; i++)
        B[i] = (int)a[i];
    rd(4 * (size_t)a[3]);
    th += 4 * (size_t)a[3];
  }
  rd(th);
  auto mm = rd(4);
  double mu[2] = {ldexp((double)mm[0], -120), ldexp((double)mm[1], -120)};
  int M[3] = {min(B[0], 40), min(B[1], 30), min(B[2], 16)}, N[3];
  sscanf(v[2], "%d,%d,%d", N, N + 1, N + 2);
  double fac = c > 8 ? atof(v[8]) : 1, gm = c > 9 ? atof(v[9]) : 1;
  const double n2 = 0.03395880413, LEN = pow(n2, -2. / 3), KM = 149597870.7 * LEN;
  double dx[3], dv[2];
  for (int i = 0; i < 3; i++)
    dx[i] = atof(v[3 + i]) / KM * fac * (1 + 1e-6);
  for (int i = 0; i < 2; i++)
    dv[i] = atof(v[6 + i]) * fac * (1 + 1e-6);
  int s[3] = {2 * M[0] + 1, 2 * M[1] + 1, 2 * M[2] + 1};
  size_t nb = (size_t)s[0] * s[1] * s[2];
  vector<double> C[4];
  double lost = 0;
  for (int q = 0; q < 4; q++) {
    C[q].assign(nb, 0);
    auto a = rd((size_t)(2 * B[0] + 1) * (2 * B[1] + 1) * (2 * B[2] + 1));
    size_t p = 0;
    for (int k = -B[0]; k <= B[0]; k++)
      for (int u = -B[1]; u <= B[1]; u++)
        for (int r = -B[2]; r <= B[2]; r++) {
          double x = ldexp((double)a[p++], -120);
          if (abs(k) <= M[0] && abs(u) <= M[1] && abs(r) <= M[2])
            C[q][((k + M[0]) * (size_t)s[1] + u + M[1]) * s[2] + r + M[2]] = x;
          else
            lost += fabs(x);
        }
  }
  const double SL = 1e-10 + 20 * lost;
  vector<double> Z[4];
  Z[0] = C[0];
  Z[1] = C[1];
  for (int j = 0; j < 2; j++) {
    Z[2 + j].resize(nb);
    for (size_t i = 0; i < nb; i++)
      Z[2 + j][i] = C[2 + j][i] + mu[0] * C[2][i] + mu[1] * C[3][i];
  } // x_j' = i Z[2+j]
  double hw[3];
  for (int a = 0; a < 3; a++)
    hw[a] = M_PI / N[a] * (1 + 1e-12);
  double S0[5] = {0}, S1[5] = {0}, S2[5] = {0};
  size_t p = 0;
  for (int k = -M[0]; k <= M[0]; k++)
    for (int u = -M[1]; u <= M[1]; u++)
      for (int r = -M[2]; r <= M[2]; r++, p++) {
        double w = hw[0] * abs(k) + hw[1] * abs(u) + hw[2] * abs(r);
        for (int q = 0; q < 5; q++) {
          double z = fabs(q < 4 ? Z[q][p] : Z[0][p] - Z[1][p]);
          S0[q] += z;
          S1[q] += z * w;
          S2[q] += z * w * w;
        }
      }
  for (int q = 0; q < 5; q++) {
    S0[q] = S0[q] * (1 + 1e-9) + SL;
    S1[q] *= 1 + 1e-9;
    S2[q] *= 1 + 1e-9;
  }
  vector<cd> E[3];
  for (int a = 0; a < 3; a++) {
    E[a].resize(N[a]);
    for (int j = 0; j < N[a]; j++)
      E[a][j] = cd(cos(2 * M_PI * j / N[a]), sin(2 * M_PI * j / N[a]));
  }
  auto e = [&](int a, long j, long k) {
    long q = (j * k) % N[a];
    if (q < 0)
      q += N[a];
    return E[a][q];
  };
  // pass 1: least and largest |x|; pass 2: a and e (they need the least r)
  double lo[7], hi[7];
  for (int i = 0; i < 7; i++) {
    lo[i] = 1e9;
    hi[i] = -1e9;
  }
  double gl[7], gh[7];
  std::copy(lo, lo + 7, gl);
  std::copy(hi, hi + 7, gh);
  double rm[3];
  size_t bc = (size_t)s[1] * s[2], pt = (size_t)N[1] * N[2];
  // functions: q=0..3 value (Z), 4+3q+a derivative in angle a, divided by i
  vector<vector<cd>> A(16, vector<cd>(bc)), D(16, vector<cd>((size_t)N[1] * s[2])), V(16, vector<cd>(pt));
  vector<vector<cd>> T1(16);
  for (int pass = 0; pass < 2; pass++) {
    for (int g = 0; g <= N[0] / 2; g++) {
      for (auto &x : A)
        std::fill(x.begin(), x.end(), 0);
      for (int k = 0; k < s[0]; k++) {
        cd w = e(0, g, k - M[0]);
        for (int q = 0; q < 4; q++) {
          const double *z = &Z[q][k * bc];
          cd *a0 = A[q].data(), *a1 = A[4 + 3 * q].data(), *a2 = A[5 + 3 * q].data(), *a3 = A[6 + 3 * q].data();
          size_t i = 0;
          for (int u = 0; u < s[1]; u++)
            for (int r = 0; r < s[2]; r++, i++) {
              cd y = w * z[i];
              a0[i] += y;
              a1[i] += y * (double)(k - M[0]);
              a2[i] += y * (double)(u - M[1]);
              a3[i] += y * (double)(r - M[2]);
            }
        }
      }
      for (int q = 0; q < 16; q++) {
        for (int j = 0; j < N[1]; j++) {
          cd *d = &D[q][(size_t)j * s[2]];
          std::fill(d, d + s[2], 0);
          for (int u = 0; u < s[1]; u++) {
            cd w = e(1, j, u - M[1]);
            const cd *a = &A[q][(size_t)u * s[2]];
            for (int r = 0; r < s[2]; r++)
              d[r] += cd(w.real() * a[r].real() - w.imag() * a[r].imag(), w.real() * a[r].imag() + w.imag() * a[r].real());
          }
        }
        for (int j = 0; j < N[1]; j++) {
          cd *d = &V[q][(size_t)j * N[2]];
          const cd *a = &D[q][(size_t)j * s[2]];
          for (int l = 0; l < N[2]; l++) {
            double x = 0, y = 0;
            for (int r = 0; r < s[2]; r++) {
              cd w = e(2, l, r - M[2]);
              x += w.real() * a[r].real() - w.imag() * a[r].imag();
              y += w.real() * a[r].imag() + w.imag() * a[r].real();
            }
            d[l] = cd(x, y);
          }
        }
      }
      const cd i1(0, 1);
      auto put = [&](int i, double val, double sp) {
        lo[i] = min(lo[i], val - sp);
        hi[i] = max(hi[i], val + sp);
        gl[i] = min(gl[i], val);
        gh[i] = max(gh[i], val);
      };
      for (size_t t = 0; t < pt; t++) {
        if (pass == 0) {
          for (int j = 0; j < 3; j++) {
            cd x = j < 2 ? V[j][t] : V[0][t] - V[1][t];
            double r = abs(x), sp = 0;
            for (int a = 0; a < 3; a++) {
              cd d = i1 * (j < 2 ? V[4 + 3 * j + a][t] : V[4 + a][t] - V[7 + a][t]);
              sp += hw[a] * fabs((conj(x) * d).real()) / r;
            }
            put(j, r, sp);
          }
        } else
          for (int j = 0; j < 2; j++) {
            double G = (1 + mu[j]) * gm;
            cd x = V[j][t], w = i1 * V[2 + j][t];
            double r = abs(x), hh = (conj(x) * w).imag();
            cd ev = -i1 * w * hh / G - x / r;
            double f = 2 / r - norm(w) / G, sf = 0, se = 0;
            for (int a = 0; a < 3; a++) {
              cd xa = i1 * V[4 + 3 * j + a][t], wa = -V[10 + 3 * j + a][t];
              double ra = (conj(x) * xa).real() / r, ha = (conj(xa) * w + conj(x) * wa).imag();
              sf += hw[a] * fabs(-2 * ra / (r * r) - 2 * (conj(w) * wa).real() / G);
              se += hw[a] * abs(-i1 * (wa * hh + w * ha) / G - xa / r + x * ra / (r * r));
            }
            put(3 + 2 * j, f, sf);
            put(4 + 2 * j, abs(ev), se);
          }
      }
    }
    if (pass == 0)
      for (int j = 0; j < 3; j++) {
        int q = j < 2 ? j : 4;
        double r0 = lo[j] - SL - S2[q], x = r0;
        for (int it = 0; it < 5; it++)
          x = lo[j] - SL - (S2[q] + S1[q] * S1[q] / max(x, .05)) / 2;
        if (!(x > .05) || !(x <= r0 + S2[q])) {
          printf("ABORT grid too coarse %g\n", x);
          return 1;
        }
        // verification: with r>=y on the torus for y slightly smaller than x the bound returns a value >= y (continuity argument along each segment from the grid point)
        double y = x * (1 - 1e-9);
        if (!(lo[j] - SL - (S2[q] + S1[q] * S1[q] / y) / 2 >= y)) {
          printf("ABORT remainder\n");
          return 1;
        }
        rm[j] = y - dx[j];
        double rem = (S2[q] + S1[q] * S1[q] / y) / 2 + SL + dx[j];
        lo[j] -= rem;
        hi[j] += rem;
      }
  }
  for (int j = 0; j < 2; j++) {
    double r = rm[j], G = (1 + mu[j]) * gm, Xm = S0[j] + dx[j], X1 = S1[j], X2 = S2[j], Vm = S0[2 + j] + dv[j], V1 = S1[2 + j], V2 = S2[2 + j];
    double f2 = 2 * (X2 / (r * r) + 2 * X1 * X1 / (r * r * r)) + (2 * V1 * V1 + 2 * Vm * V2) / G,
           ff = f2 / 2 + SL * 100 + 2 * dx[j] / (r * r) + 2 * Vm * dv[j] / G;
    lo[3 + 2 * j] -= ff;
    hi[3 + 2 * j] += ff;
    double H1 = X1 * Vm + Xm * V1, H2 = X2 * Vm + 2 * X1 * V1 + Xm * V2,
           e2 = (V2 * Xm * Vm + 2 * V1 * H1 + Vm * H2) / G + X2 / r + 1.2 * X1 * X1 / (r * r),
           ee = e2 / 2 + SL * 100 + (dv[j] * Xm * Vm + Vm * (dx[j] * Vm + Xm * dv[j])) / G + dx[j] / r;
    lo[4 + 2 * j] -= ee;
    hi[4 + 2 * j] += ee;
    printf("planet %d: second-order remainder 1/a %.2e, e %.2e\n", j + 1, f2 / 2, e2 / 2);
  }
  double o = 1e-9;
  double R[7][2];
  for (int i = 0; i < 7; i++) {
    if (i == 3 || i == 5) {
      R[i][0] = LEN / hi[i] * (1 - o);
      R[i][1] = LEN / lo[i] * (1 + o);
    } else if (i < 3) {
      R[i][0] = LEN * lo[i] * (1 - o);
      R[i][1] = LEN * hi[i] * (1 + o);
    } else {
      R[i][0] = lo[i] - 1e-12;
      R[i][1] = hi[i] + 1e-12;
    }
  }
  const char *nm[7] = {"|x1| au", "|x2| au", "|x1-x2| au", "a_J au", "e_J", "a_S au", "e_S"};
  double P[7][2] = {{4.88, 5.53}, {8.71, 10.38}, {3.64, 99}, {5.19, 5.22}, {.022, .064}, {9.48, 9.62}, {.005, .092}};
  bool all = true;
  for (int i = 0; i < 7; i++) {
    bool ok = R[i][0] >= P[i][0] && R[i][1] <= P[i][1];
    all &= ok;
    double a = gl[i], b = gh[i];
    if (i == 3 || i == 5) {
      a = LEN / gh[i];
      b = LEN / gl[i];
    } else if (i < 3) {
      a *= LEN;
      b *= LEN;
    }
    printf("%-11s enclosed in [%.6f, %.6f]  grid values [%.6f, %.6f]  printed [%g, %g] %s\n", nm[i], R[i][0], R[i][1], a, b, P[i][0], P[i][1],
           ok ? "inside" : "NOT INSIDE");
  }
  printf("RESULT C8 %s grid %d,%d,%d displacement factor %g, GM factor %g, coefficients dropped %.1e\n", all ? "PASS" : "FAIL", N[0], N[1], N[2], fac,
         gm, lost);
}
