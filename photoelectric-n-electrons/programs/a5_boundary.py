# The two packets of Table 1 whose centre is below the threshold: why do a2 and a3 differ there?   usage: a5_boundary.py
# (1) Grid: the spacings are 0.7 and 0.6, the nearest points beyond the distance 16 are 16.1 and 16.2, and slow electrons are still near this distance at
#     the end.  Here a grid point stands for its cell (x-h/2, x+h/2), and the cell that contains 16 is counted with the part that lies beyond 16.
# (2) Background: the starting state of a2 is not exactly stationary for the discrete motion; already without coupling a small part gets beyond 16.
import contextlib, io, os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); sys.argv = sys.argv[:1]
import guard; guard.check()
with contextlib.redirect_stdout(io.StringIO()): import a2_dynamics as a2, a3_formula as a3
d, g0 = 0.15, 1e-4
motion = lambda e: lambda g, R=16.: a2.run(a2.I+e, d, g, R=R)[0]
def cells(f, h, x):                                    # f(R): weight on the grid points beyond R;  x: nearest grid point beyond 16
    w = (x+h/2-16)/h; p, q = f(x-h/2), f(x+h/2); return p, w*p+(1-w)*q
b = cells(lambda R: motion(-0.5)(g0, R)*g0**2, a2.h, 16.1)
print('background beyond 16 without coupling: probability %.1e; divided by g^2: %.4f for g = 0.02, %.4f for g = 0.01' % (b[0], b[0]/4e-4, b[0]/1e-4))
m = cells(lambda R: motion(-0.3)(0.02, R), a2.h, 16.1); r = cells(lambda R: a3.P1(-0.3, d, R=R)[0], a3.h, 16.2); c = m[1]-b[1]/4e-4
print('E-I = -0.30, g = 0.02: as in Table 1: motion %.4f, golden rule %.4f;  by cells and without background: motion %.4f, golden rule %.4f' % (m[0], r[0], c, r[1]))
p = a3.P1(-0.5, d)[0]; q = [motion(-0.5)(g)-b[0]/g**2 for g in (0.02, 0.01)]
print('E-I = -0.50: golden rule %.4f;  motion without background %.4f for g = 0.02, %.4f for g = 0.01' % (p, q[0], q[1]))
good = abs(c/r[1]-1) < 0.01 and abs(q[1]-p) < 0.5*abs(q[0]-p)
print('RESULT a5 %s   memory %.0f MB' % ('PASSED' if good else 'FAILED', guard.mem())); sys.exit(0 if good else 1)
