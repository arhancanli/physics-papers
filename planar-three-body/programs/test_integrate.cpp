// Test (proves nothing): the planar three-body problem as THREE bodies with masses 1, mu1, mu2 in an inertial frame, units au and yr/(2 pi) (Gaussian), G M_sun = 1.
// Taylor series of order N in double-double arithmetic; written independently of the two chains.
// usage: test_integrate init.txt step order > out     init.txt is written by test_normal_form.py
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
struct dd {
  double h, l;
  dd(double a = 0, double b = 0) : h(a), l(b) {}
};
static inline dd qs(double a, double b) {
  double s = a + b;
  return dd(s, b - (s - a));
}
static inline dd ts(double a, double b) {
  double s = a + b, z = s - a;
  return dd(s, (a - (s - z)) + (b - z));
}
static inline dd tp(double a, double b) {
  double p = a * b;
  return dd(p, std::fma(a, b, -p));
}
static inline dd operator+(dd a, dd b) {
  dd s = ts(a.h, b.h), t = ts(a.l, b.l);
  s.l += t.h;
  s = qs(s.h, s.l);
  s.l += t.l;
  return qs(s.h, s.l);
}
static inline dd operator-(dd a) { return dd(-a.h, -a.l); }
static inline dd operator-(dd a, dd b) { return a + (-b); }
static inline dd operator*(dd a, dd b) {
  dd p = tp(a.h, b.h);
  p.l += a.h * b.l + a.l * b.h;
  return qs(p.h, p.l);
}
static inline dd operator*(dd a, double b) {
  dd p = tp(a.h, b);
  p.l += a.l * b;
  return qs(p.h, p.l);
}
static inline dd operator/(dd a, dd b) {
  double q = a.h / b.h;
  dd r = a - b * q;
  double q2 = r.h / b.h;
  r = r - b * q2;
  double q3 = r.h / b.h;
  return qs(q, q2) + dd(q3);
}
static dd sq(dd a) {
  double x = std::sqrt(a.h);
  dd r = dd(x);
  for (int i = 0; i < 3; i++)
    r = (r + a / r) * .5;
  return r;
}
int main(int c, char **v) {
  FILE *f = fopen(v[1], "r");
  double hs = atof(v[2]);
  int N = atoi(v[3]);
  auto rd = [&] {
    double x;
    if (fscanf(f, "%la", &x) != 1)
      exit(2);
    return x;
  };
  double a = rd(), b = rd(), M = rd();
  dd m[3] = {dd(1), tp(a, M), tp(b, M)};
  dd q[3][2], w[3][2];
  for (auto &x : q)
    for (auto &y : x)
      y = dd(rd());
  for (auto &x : w)
    for (auto &y : x)
      y = dd(rd());
  int n = (int)rd();
  dd tp2(6.283185307179586, 2.4492935982947064e-16);
  double t0 = 0;
  typedef std::vector<dd> V;
  V Q[3][2], W[3][2], D[3][2], S(N + 1), U[3];
  for (int i = 0; i < 3; i++) {
    U[i].resize(N + 1);
    for (int k = 0; k < 2; k++) {
      Q[i][k].resize(N + 2);
      W[i][k].resize(N + 2);
      D[i][k].resize(N + 1);
    }
  }
  V s[3] = {S, S, S};
  int pa[3][2] = {{0, 1}, {0, 2}, {1, 2}};
  long steps = 0;
  auto energy = [&] {
    dd e;
    for (int i = 0; i < 3; i++)
      e = e + m[i] * (w[i][0] * w[i][0] + w[i][1] * w[i][1]) * .5;
    for (auto &p : pa) {
      dd x = q[p[0]][0] - q[p[1]][0], y = q[p[0]][1] - q[p[1]][1];
      e = e - m[p[0]] * m[p[1]] / sq(x * x + y * y);
    }
    return e;
  };
  dd e0 = energy();
  for (int o = 0; o < n; o++) {
    double ty = rd();
    dd span = tp2 * (ty - t0);
    long ns = (long)std::ceil(std::fabs(span.h) / hs);
    dd h = ns ? span / dd((double)ns) : dd(0);
    for (long st = 0; st < ns; st++, steps++) {
      for (int i = 0; i < 3; i++)
        for (int k = 0; k < 2; k++) {
          Q[i][k][0] = q[i][k];
          W[i][k][0] = w[i][k];
        }
      for (int j = 0; j < N; j++) {
        dd A[3][2];
        for (int p = 0; p < 3; p++) {
          int i = pa[p][0], l = pa[p][1];
          for (int k = 0; k < 2; k++)
            D[p][k][j] = Q[l][k][j] - Q[i][k][j];
          dd z;
          for (int r = 0; r <= j; r++)
            z = z + D[p][0][r] * D[p][0][j - r] + D[p][1][r] * D[p][1][j - r];
          s[p][j] = z;
          if (j == 0)
            U[p][0] = dd(1) / (z * sq(z));
          else {
            dd y;
            for (int r = 1; r <= j; r++)
              y = y + (s[p][r] * U[p][j - r]) * (-1.5 * r - (j - r));
            U[p][j] = y / (s[p][0] * (double)j);
          }
          for (int k = 0; k < 2; k++) {
            dd y;
            for (int r = 0; r <= j; r++)
              y = y + D[p][k][r] * U[p][j - r];
            A[i][k] = A[i][k] + m[l] * y;
            A[l][k] = A[l][k] - m[i] * y;
          }
        }
        for (int i = 0; i < 3; i++)
          for (int k = 0; k < 2; k++) {
            Q[i][k][j + 1] = W[i][k][j] / dd(j + 1.);
            W[i][k][j + 1] = A[i][k] / dd(j + 1.);
          }
      }
      for (int i = 0; i < 3; i++)
        for (int k = 0; k < 2; k++) {
          dd x = Q[i][k][N], y = W[i][k][N];
          for (int j = N - 1; j >= 0; j--) {
            x = x * h + Q[i][k][j];
            y = y * h + W[i][k][j];
          }
          q[i][k] = x;
          w[i][k] = y;
        }
    }
    t0 = ty;
    printf("T %a", ty);
    for (int j = 1; j < 3; j++)
      for (int k = 0; k < 2; k++)
        printf(" %a", (q[j][k] - q[0][k]).h);
    for (int j = 1; j < 3; j++)
      for (int k = 0; k < 2; k++)
        printf(" %a", w[j][k].h);
    dd e = energy() - e0;
    printf(" %.2e\n", e.h / e0.h);
    fflush(stdout);
  }
  printf("RESULT %ld steps\n", steps);
}
