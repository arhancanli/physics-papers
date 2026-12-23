/* Metropolis sampling of |psi|^2 for the lattice Laughlin state at filling 1/2 on a torus, with one quasi-hole at w (N_phi = 2N+1) or without (2N).
   |psi|^2 = |centre of mass|^2 prod_{i<j} |theta_1((z_i-z_j)/L1)|^4 prod_i |theta_1((z_i-w)/L1)|^2 exp(-2 pi phi y_i^2).
   prints the missing charge sum_{|z-w|<=R} (phi/2 - <n_z>).   usage: hole L1 L2 N hole(0/1) wx wy sweeps seed */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
typedef double complex cd;
static const double PI = 3.14159265358979323846;
static cd J, om;                                   /* J = i in double precision; om = i L2/L1 */
static unsigned long long state;
static double rnd(void) { state ^= state << 13; state ^= state >> 7; state ^= state << 17; return (state >> 11) * (1.0/9007199254740992.0); }
static double lth(cd z) {                          /* log |theta_1(z)|, first reduced to |Im z| <= Im(om)/2 */
  double m = floor(cimag(z)/cimag(om) + .5), pre; cd s = 0; z -= m*om; pre = PI*m*m*cimag(om) + 2*PI*m*cimag(z);
  for (int k = -6; k < 6; k++) s += ((k & 1) ? -1 : 1) * cexp(J*PI*om*(k+.5)*(k+.5) + 2*J*PI*(k+.5)*z);
  double a = cabs(s); return a < 1e-12 ? -1e9 : pre + log(a); }
int main(int c, char **v) {
  if (c < 9) return 2;
  int L1 = atoi(v[1]), L2 = atoi(v[2]), N = atoi(v[3]), h = atoi(v[4]), M = L1*L2; double wx = atof(v[5]), wy = atof(v[6]); long sw = atol(v[7]);
  state = 88172645463325252ULL + atol(v[8])*7919; __real__ J = 0; __imag__ J = 1; om = J*((double)L2/L1);
  double phi = (2.0*N + h)/M; cd w = (wx + J*wy)/L1;
  double *T = malloc(sizeof(double)*4*M), *W = malloc(sizeof(double)*M), *n = calloc(M, sizeof(double));
#define TT(a,b) T[((a)+L1)*2*L2 + (b)+L2]
  for (int a = -L1+1; a < L1; a++) for (int b = -L2+1; b < L2; b++) TT(a,b) = (a || b) ? 4*lth((a + J*b)/L1) : -1e9;
  for (int y = 0; y < L2; y++) for (int x = 0; x < L1; x++) W[y*L1+x] = (h ? 2*lth((x + J*y)/L1 - w) : 0) - 2*PI*phi*y*y;
  cd s1 = (h ? -w/2 : 0) + .23 + .31*om, s2 = (h ? -w/2 : 0) - .23 - .31*om;
#define COM(X,Y) (2*(lth(((X) + J*(Y))/L1 - s1) + lth(((X) + J*(Y))/L1 - s2)))
  int *px = malloc(sizeof(int)*N), *py = malloc(sizeof(int)*N), *occ = calloc(M, sizeof(int)), SX = 0, SY = 0;
  for (int i = 0; i < N; i++) { int z; do z = rnd()*M; while (occ[z]); occ[z] = 1; px[i] = z % L1; py[i] = z/L1; SX += px[i]; SY += py[i]; }
  double cc = COM(SX, SY);
  for (long t = 0; t < sw + sw/10; t++) {
    for (int m = 0; m < N; m++) {
      int i = rnd()*N, nx, ny;
      if (rnd() < .8) { nx = (px[i] + (int)(rnd()*5) - 2 + L1) % L1; ny = (py[i] + (int)(rnd()*5) - 2 + L2) % L2; } else { nx = rnd()*L1; ny = rnd()*L2; }
      if (occ[ny*L1+nx]) continue;
      double d = W[ny*L1+nx] - W[py[i]*L1+px[i]];
      for (int j = 0; j < N; j++) if (j != i) d += TT(nx-px[j], ny-py[j]) - TT(px[i]-px[j], py[i]-py[j]);
      int X = SX+nx-px[i], Y = SY+ny-py[i]; double c2 = COM(X, Y); d += c2 - cc;
      if (d >= 0 || rnd() < exp(d)) { occ[py[i]*L1+px[i]] = 0; occ[ny*L1+nx] = 1; px[i] = nx; py[i] = ny; SX = X; SY = Y; cc = c2; }
    }
    if (t >= sw/10) for (int i = 0; i < N; i++) n[py[i]*L1+px[i]] += 1;
  }
  /* test: the weight must not change when one particle moves by L2 in y */
  double a = 0, b = 0; cd z0 = (px[0] + J*py[0])/L1;
  for (int j = 1; j < N; j++) { cd z = ((px[0]-px[j]) + J*(py[0]-py[j]))/L1; a += 4*lth(z); b += 4*lth(z + om); }
  if (h) { a += 2*lth(z0 - w); b += 2*lth(z0 + om - w); }
  a += COM(SX, SY) - 2*PI*phi*py[0]*py[0]; b += COM(SX, SY+L2) - 2*PI*phi*(py[0]+L2)*(py[0]+L2);
  printf("flux %.4f, torus %dx%d, N = %d, hole %d at (%.1f,%.1f), %ld sweeps, periodicity %s\n missing charge", phi, L1, L2, N, h, wx, wy, sw, fabs(a-b) < 1e-9 ? "holds" : "FAILS");
  double Rm = (L1 < L2 ? L1 : L2)/2.0, last = 0;
  for (double R = 2; R <= Rm + .01; R += 1) { double q = 0;
    for (int z = 0; z < M; z++) { double dx = fabs(z % L1 - wx), dy = fabs(z/L1 - wy); if (dx > L1/2.) dx = L1-dx; if (dy > L2/2.) dy = L2-dy;
      if (dx*dx + dy*dy <= R*R + 1e-9) q += phi/2 - n[z]/sw; }
    printf("  R=%.0f: %.3f", R, q); last = q; }
  printf("\nRESULT hole %s\n", fabs(a-b) < 1e-9 && fabs(last - .5*h) < .03 ? "OK" : "FAIL"); return 0; }
