/* conditions_2.c: the conditions F_T(B) < B_T of Section 6 a second time, written separately: logarithms in double precision, no error control.
   Own computation of the resistance numbers r_T (conjugate gradients) and of the weight 17 (enumeration), own fixed point, own choice of k_e;
   the formulas are those of the paper, so this program can find slips of arithmetic and of programming, not errors in the formulas.
   It is a comparison, not a part of the proof. Not contained here: the source term and Lemma 6.2 beyond the largest regime of the table.
   usage: cc -O2 -o conditions_2 conditions_2.c -lm ; ./conditions_2          the nine rows (about 40 seconds)
                                                     ./conditions_2 control  sizes that must be refused                                          */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#define L2(x) log2(x)
#define KM 1500
static int A, QT, NR, J1;                       /* A = 1: case R (range), A = 0: case S (spin) */
static double M, zhi, zlo, nn, zs, g0, g1, gr, ce, LZ, B[80], U1, rh[16];
static double m, m2, eps, aw, tt, base, Am[65][KM+1], Bd[65][KM+1], Lv[65][KM+1];
static int mx(int a, int b) { return a > b ? a : b; }

/* ---- blocks */
static void sh(int q, int s[3]) {
  if (A) { if (q == 0) s[0] = s[1] = s[2] = 1; else { s[0] = q; s[1] = s[2] = q+1; } }
  else { s[0] = s[1] = s[2] = 1; for (int i = 0; i < q; i++) s[i%3]++; } }
static double vol(int q) { int s[3]; sh(q, s); return (double)s[0]*s[1]*s[2]; }
static int hop(int q) { if (A) return q; int s[3]; sh(q, s); return s[0]+s[1]+s[2]-2; }
static double envl(double q) { return ce*pow(q, 1.75); }
static double BB(int q) { return q < QT ? B[q] : envl(q); }
static double weight(int q) { int s[3]; sh(q, s); return A ? 12*pow(3*q+2, 3) : 3.*(s[0]+1)*(s[1]+1)*(s[2]+1); }

/* ---- resistance numbers: conjugate gradients on the free cube of side N with unit conductances */
static void lap(int N, const float *x, float *y) {
  long N2 = (long)N*N;
  for (int a = 0; a < N; a++) for (int b = 0; b < N; b++) for (int c = 0; c < N; c++) {
    long i = a*N2+(long)b*N+c; double s = 0; int d = 0;
    if (!A) {
      if (a) { s += x[i-N2]; d++; } if (a < N-1) { s += x[i+N2]; d++; }
      if (b) { s += x[i-N]; d++; } if (b < N-1) { s += x[i+N]; d++; }
      if (c) { s += x[i-1]; d++; } if (c < N-1) { s += x[i+1]; d++; }
    } else for (int da = -1; da <= 1; da++) { int a2 = a+da; if (a2 < 0 || a2 >= N) continue;
      for (int db = -1; db <= 1; db++) { int b2 = b+db; if (b2 < 0 || b2 >= N) continue;
        for (int dc = -1; dc <= 1; dc++) { int c2 = c+dc; if (c2 < 0 || c2 >= N || (!da && !db && !dc)) continue; s += x[a2*N2+(long)b2*N+c2]; d++; } } }
    y[i] = (float)(d*(double)x[i]-s); } }
#define EACH_NB(a, b, c, code) for (int da = -1; da <= 1; da++) for (int db = -1; db <= 1; db++) for (int dc = -1; dc <= 1; dc++) { \
    int w1 = abs(da)+abs(db)+abs(dc); if (w1 == 0 || (!A && w1 > 1)) continue; long j = ((long)(a+da)*N+(b+db))*N+(c+dc); code }
#define EACH_CELL for (int a = o[0]; a < o[0]+s[0]; a++) for (int b = o[1]; b < o[1]+s[1]; b++) for (int c = o[2]; c < o[2]+s[2]; c++)
static double rowmax(int q, int N) {
  long n = (long)N*N*N; float *f = calloc(n, 4), *x = calloc(n, 4), *r = malloc(n*4), *p = malloc(n*4), *w = malloc(n*4);
  int s[3], o[3]; sh(q, s); for (int i = 0; i < 3; i++) o[i] = N/2-s[i]/2; double nb = A ? 26 : 6, T = vol(q);
  if (!f || !x || !r || !p || !w) { puts("no memory"); exit(1); }
  EACH_CELL EACH_NB(a, b, c, f[j] += (float)(1/nb);)
  for (long i = 0; i < n; i++) f[i] -= (float)(T/n);
  memcpy(r, f, n*4); memcpy(p, f, n*4); double rr = 0; for (long i = 0; i < n; i++) rr += (double)r[i]*r[i]; double r0 = rr;
  for (int it = 0; it < 4000 && rr > 1e-9*r0; it++) {
    lap(N, p, w); double pw = 0, nr = 0; for (long i = 0; i < n; i++) pw += (double)p[i]*w[i]; double al = rr/pw;
    for (long i = 0; i < n; i++) { x[i] += (float)(al*p[i]); r[i] -= (float)(al*w[i]); nr += (double)r[i]*r[i]; }
    double be = nr/rr; rr = nr; for (long i = 0; i < n; i++) p[i] = (float)(r[i]+be*p[i]); }
  double mean = 0, best = 0; for (long i = 0; i < n; i++) mean += x[i]; mean /= n;
  EACH_CELL { double v = 0; EACH_NB(a, b, c, v += (x[j]-mean)/nb;) if (v > best) best = v; }
  free(f); free(x); free(r); free(p); free(w); return best; }

/* ---- the weight 17 of Lemma 5.2 */
#define EQ(u, v) (u[0] == v[0] && u[1] == v[1] && u[2] == v[2])
static double use1(void) {
  int best = 0;
  for (int bb = 0; bb < 27; bb++) { int b[3] = {bb%3-1, bb/3%3-1, bb/9-1}, z[3] = {0, 0, 0}, tot = 0; if (bb == 13) continue;
    for (int cc = 0; cc < 729; cc++) for (int e = 0; e < 3; e++) { int c[3] = {cc%9-4, cc/9%9-4, cc/81-4}, wt = 0;
      for (int st = 0; st < 16; st++) {
        int x[3] = {c[0], c[1]+(st&1), c[2]+(st>>1&1)}, y[3] = {c[0]+(e == 0), c[1]+(e == 1)+(st>>2&1), c[2]+(e == 2)+(st>>3&1)}, D = 0;
        for (int i = 0; i < 3; i++) D = mx(D, abs(x[i]-y[i]));
        if (D == 1 && ((EQ(x, z) && EQ(y, b)) || (EQ(y, z) && EQ(x, b)))) wt = mx(wt, 1);
        if (D == 2) for (int k = 0; k < 2; k++) { int *p = k ? b : z, *h = k ? z : b, d1 = 0, d2 = 0; if (!(EQ(x, p) || EQ(y, p))) continue;
          for (int i = 0; i < 3; i++) { d1 = mx(d1, abs(h[i]-x[i])); d2 = mx(d2, abs(h[i]-y[i])); } if (d1 <= 1 && d2 <= 1) wt = 2; } }
      tot += wt; }
    best = mx(best, tot); }
  return best; }

/* ---- regimes: log2 of the amplitude, of the weight of the bad configurations, and of v */
static double Xb(int q, double g) { return (1-2*g)*(1-2*g)*m2*M*vol(q)/(4*sqrt(2.)*(1+BB(q)))/log(2.); }
static double side(double k, double add) { return k < 60 ? L2(pow(2, k+1)+add) : k+1+1e-12; }
static void reg(int q, int k, double *am, double *bd, double *lvo) {
  double be = L2(7./96*(1+2/pow(4., k < 400 ? k : 400))), l = L2(M), lg = L2(gr*m); int s[3]; sh(q, s); double add = 4*mx(mx(s[0], s[1]), s[2])+4; *lvo = 0;
  if (q == 0) { double N = pow(2, k < 900 ? k : 900); *am = .5*(be-k+(A ? 2*L2(1/3.+4/(9*N)) : 0))-L2(g0); *bd = 1+3*side(k, 8)-Xb(0, g0); return; }
  if (A && q == 1) { *am = .5*(be-k+L2(U1))-L2(g1); *bd = 1+L2(3)+3*side(k, add)-Xb(1, g1); return; }
  int K = hop(q), Ks = A ? q : mx(2, K-1); double D = 2*(2+LZ)*zhi, ke = 30, lv, ex;
  for (;;) { lv = L2(8*D*ke*ke); ex = 3*side(k, add)+3*L2(2*K+1)+(K+1)*l+3*L2(K)+2-2*lg+2*(K-1)*lv+L2(32*D*D)+4*L2(ke)-2*ke;
    double a2 = 2*Ks*lv-2*lg; ex += (a2 > 0 ? a2 : 0)+2; if (ex < -(4.*k+77)) break; ke += 1+floor((ex+4.*k+77)/3 > 0 ? (ex+4.*k+77)/3 : 0); }
  *am = .5*(be-k+L2(weight(q)*4*K*(double)K*K)+(K-1)*lv)-L2(gr);
  double t1 = 1+(A ? L2(3) : 0)+3*side(k, add)-Xb(q, gr), t2 = 1-Xb(q, gr), b = pow(2, t1 > -1000 ? t1 : -1000)+pow(2, t2 > -1000 ? t2 : -1000)+pow(2, ex > -1000 ? ex : -1000);
  *bd = b > 0 && t1 > -900 ? L2(b) : fmax(fmax(t1, t2), ex)+2; *lvo = lv; }
static double add2(double a, double b) { double x = fmax(a, b), y = fmin(a, b); return x+(y-x < -1000 ? 0 : log1p(pow(2, y-x))/log(2.)); }
static double tail(int k0, int q, double lT, double p) {                       /* sum over the scales, cheapest nondecreasing regimes */
  double tot = -1e9; for (int k = k0; k <= KM; k++) { double best = 1e18; int bq = q;
    for (int r = q; r <= q+4 && r <= 60; r++) { double c = add2(L2(p*aw)+.5*lT+Am[r][k], L2(202)+L2(M)+lT+Bd[r][k]); if (c < best) { best = c; bq = r; } }
    q = bq; tot = add2(tot, best); }
  return tot; }
static double Fq(int q, int j, double lT, double p) {                          /* log2 of F_T, the best of the starts (S1) to (S4) */
  double ev = L2(202)+L2(M)+lT, best = 1e18, c; int jj = j < 1 ? 1 : j;
  if (q >= 0 && q < NR) { c = add2(add2(L2(p*(sqrt(1/((A ? 52 : 12)*g0))+pow(2, .5*lT)*aw*rh[q]/g0)), ev+Bd[0][J1]), tail(J1, 0, lT, p)); best = fmin(best, c); }
  c = add2(add2(L2(p*aw/sqrt(8.)/g0)+jj, ev+Bd[0][jj]), tail(jj, 0, lT, p)); best = fmin(best, c);
  if (A) { c = add2(add2(L2(p*sqrt(1/(2*g1))+p*aw*sqrt(U1/8)/g1*pow(2, jj < 900 ? jj : 900)), ev+Bd[1][jj]), tail(jj, 1, lT, p)); best = fmin(best, c); }
  if (j >= 30) for (int r = A ? 2 : 1; r <= 16; r++) { int K = hop(r), Ks = A ? r : mx(2, K-1); double lv = Lv[r][j];
    double th = .5*(2-2*L2(gr*m)+(2*Ks-1)*lv+L2(pow(Ks, 4)*pow(2*Ks+1, 3))), me = j-1.5+.5*(L2(weight(r)*4*K*(double)K*K)+(K-1)*lv)-L2(gr);
    c = add2(add2(L2(p)+th, L2(p*aw)+me), add2(ev+Bd[r][j], tail(j, r, lT, p))); best = fmin(best, c); }
  return best; }
static double nbar(int q) {                                                    /* mean number of partners inside the block, divided by z */
  int s[3]; sh(q, s); double p = 1, t = 0;
  if (A) { double R = 2*nn; for (int i = 0; i < 3; i++) { double Ls = s[i]*nn, c = 0; for (double x = 0; x < Ls; x++) c += fmin(Ls-1, x+R)-fmax(0, x-R)+1; p *= c/Ls; } return (p-1)/zlo; }
  for (int i = 0; i < 3; i++) t += 2.*(s[i]-1)/s[i]; return t/6; }
static int setup(void) {
  tt = A ? fmin(12*B[3], 5.6*B[4])/zlo : B[0]/M; double d = sqrt(1.5*tt); m2 = 1-(zs+d)*(zs+d)-3*tt; if (m2 < .001) return 0;
  m = sqrt(m2); eps = d+LZ*zs/sqrt(1-zs*zs); aw = sqrt(m2/4+(B[0]/2+1)/M)/m; base = 2*eps*(zs+d)+4*tt+2*LZ;
  for (int q = 0; q <= 64; q++) for (int k = 0; k <= KM; k++) reg(q, k, &Am[q][k], &Bd[q][k], &Lv[q][k]);
  return 1; }
static int level(int q) { int s[3], j = 0; sh(q, s); while ((1<<j) < mx(mx(s[0], s[1]), s[2])) j++; return j; }

static int one(int geo, double size, double zeta) {
  A = geo; zs = zeta; if (A) { nn = size; M = size*size*size; zhi = pow(4*size+1, 3)-1; zlo = pow(4*size-1, 3)-1; } else { M = size; zhi = zlo = 6*M; }
  double pz = zhi/M, N[80], w = 0, st = 0, bg = 0; int fixed = 0; for (int q = 0; q < QT; q++) B[q] = 3+q;
  for (int it = 0; it < 60; it++) { if (!setup()) break; double ch = 0;
    for (int q = 0; q < QT; q++) N[q] = pow(2, fmin(Fq(q, level(q), L2(vol(q)), 1.01*sqrt(pz*(1+nbar(q)+base))), 300));
    for (int q = 0; q < QT; q++) { ch = fmax(ch, fabs(N[q]/B[q]-1)); B[q] = N[q]; }
    if (B[0] > 60) break; if (ch < 1e-4) { fixed = 1; break; } }
  printf("case %s size %.0f zeta_* %g: ", A ? "R" : "S", size, zs); if (!fixed) { puts("no fixed point REFUSED"); fflush(stdout); return 0; }
  for (int q = 0; q < QT; q++) B[q] *= 1.01; setup();
  for (int q = 0; q < QT; q++) { double sg = 1+nbar(q)+base; w = fmax(w, pow(2, Fq(q, level(q), L2(vol(q)), 1.01*sqrt(pz*sg)))/B[q]); st = fmax(st, sqrt(sg/(2*LZ))/B[q]); }
  for (int j = A ? 7 : 5; j <= 600; j++) { double q0 = A ? fmax(64, pow(2, j-1)) : fmax(61, 3*pow(2, j-1)-2); bg = fmax(bg, pow(2, Fq(-1, j, 3.*j, 1.01*sqrt(pz*(2+base)))-L2(ce)-1.75*L2(q0))); }
  /* scales from 600 up to the last one that the largest regime of the table serves: X >= 5k+100 bits, cost at most .85 k */
  int top = A ? 64 : 61; double lo = 600, cost = 0;
  for (int q = A ? 2 : 1; q <= top; q++) { double kt = floor((Xb(q, gr)-100)/5), a, b, lv; if (kt < lo) continue; reg(q, (int)lo, &a, &b, &lv); cost = fmax(cost, (2*a+lo)/lo); lo = kt+1; }
  int ok = w < 1 && st < 1 && bg < 1 && cost <= .85 && envl(QT) >= B[QT-1];
  printf("m^2 >= %.4f 3t <= %.3e F_T/B_T <= %.4f large blocks <= %.3f start/B_T <= %.4f cost <= %.3f up to k = %.3g B_0 = %.4f %s\n", m2, 3*tt, w, bg, st, cost, lo-1, B[0], ok ? "HOLDS" : "REFUSED");
  fflush(stdout); return ok; }

static void constants(int geo) {
  A = geo; if (A) { LZ = .02; QT = 64; NR = 8; J1 = 6; g0 = .15; g1 = gr = .1; ce = 3; U1 = use1(); } else { LZ = .025; QT = 61; NR = 10; J1 = 7; g0 = .15; gr = .07; ce = .5; }
  if (A) printf("weight %g; ", U1); printf("case %s r_T:", A ? "R" : "S"); for (int q = 0; q < NR; q++) { rh[q] = sqrt(rowmax(q, A ? 64 : 128)/vol(q))*1.0005; printf(" %.4f", rh[q]); } puts(""); }
int main(int argc, char **argv) {
  int control = argc > 1 && !strcmp(argv[1], "control"), bad = 0, held = 0;
  static const double R[2][5][2] = {{{18, 0}, {20, .5}, {27, .8}, {35, .9}, {54, .96}}, {{17, 0}, {19, .5}, {18, .5}, {45, .96}, {35, .92}}};
  static const double S[2][4][2] = {{{12000, 0}, {17000, .5}, {38000, .8}, {78000, .9}}, {{10500, 0}, {14500, .5}, {38000, .9}, {78000, .95}}};
  constants(1); for (int i = 0; i < 5; i++) { int h = one(1, R[control][i][0], R[control][i][1]); held += h; bad += !h; }
  constants(0); for (int i = 0; i < 4; i++) { int h = one(0, S[control][i][0], S[control][i][1]); held += h; bad += !h; }
  if (control) puts(held ? "RESULT CONTROL ACCEPTED (BAD)" : "RESULT CONTROLS REFUSED"); else puts(bad ? "RESULT FAIL" : "RESULT PASS");
  return 0; }
