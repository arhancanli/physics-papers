# Ring of four, half filled: U, V1 (neighbours), V2 (across), hopping t. W = U - V2, d = U + V2 - 2 V1, a^2 = 8 t^2.
import numpy as np
from ed import *
M_S = lambda W, d, t: np.array([[0, 0, 2*3**.5*t], [0, 2*W, 2*t], [2*3**.5*t, 2*t, (W+d)/2]])
M_T = lambda W, d, t: np.array([[0, 0, 8**.5*t], [0, W, 8**.5*t], [8**.5*t, 8**.5*t, (W+d)/2]])
M_E = lambda W, d, t: np.array([[W, W, 8**.5*t, 0], [W, W, 0, 0], [8**.5*t, 0, (W+d)/2, 8**.5*t], [0, 0, 8**.5*t, 2*d]])
low = lambda M: np.linalg.eigvalsh(M)[0]
def ring(U, V1, V2, t):
    T = np.zeros((4, 4)); T[:2, 2:] = -t; T += T.T
    return T, np.array([[U, V2, V1, V1], [V2, U, V1, V1], [V1, V1, U, V2], [V1, V1, V2, U]], float)
rng = np.random.default_rng(1); worst = 0; wrong = 0; inv = 0; n = 0
for c in range(600):
    W = rng.uniform(.05, 1); d = rng.uniform(0, .15 if c % 2 else 1.5) * W; V2 = rng.uniform(0, 1); U = W + V2; V1 = (U + V2 - d) / 2; t = np.exp(rng.uniform(-3, 1.5)) * W
    T, V = ring(U, V1, V2, t); a = dense(T, V, np.zeros(4), 2, 2); b = dense(T, V, np.zeros(4), 3, 1); s = without(a, b)
    worst = max(worst, abs(s[0] - low(M_S(W, d, t))), abs(b[0] - low(M_T(W, d, t))), min(abs(s - low(M_E(W, d, t)))), 0)
    G = (W+d)/2; a_ = 8**.5*t; two = lambda p: list(np.linalg.eigvalsh(np.array([[p, 2*t], [2*t, G]]))); X = list(np.linalg.eigvalsh(np.array([[W, a_, 0], [a_, G, a_], [0, a_, 2*d]])))   # all 20 singlets and 15 triplets, block by block
    full_s = list(np.linalg.eigvalsh(M_S(W, d, t))) + [G] + list(np.linalg.eigvalsh(M_E(W, d, t))) + X + [W] + 2*(two(W) + two(2*W)); q5 = dense(T, V, np.zeros(4), 4, 0)
    full_t = list(np.linalg.eigvalsh(M_T(W, d, t))) + [W, G] + [G, G] + 2*(two(0.) + two(W)); trip = without(b, q5); assert len(full_s) == 20 and len(full_t) == 15
    worst = max(worst, np.abs(np.sort(full_s) - np.sort(s)).max(), np.abs(np.sort(full_t) - np.sort(trip)).max())
    x = -b[0]; rule = 2 * d * (x*x + 3*W*x + W*W) >= x * W * W; n += 1; inv += s[1] < b[0]; wrong += rule != (s[1] >= b[0])
print('random squares %d: largest error of the block spectra (20 singlets, 15 triplets) %.1e; inverted %d; criterion wrong %d' % (n, worst, inv, wrong)); assert worst < 1e-9 and wrong == 0 and inv > 20
from fractions import Fraction as Fr                                                    # exact check of the two identities used in the proof, A = a^2
P_S = lambda l, W, d, A: l*(l-2*W)*(l-(W+d)/2) - A*(2*l-3*W)
P_T = lambda l, W, d, A: l*(l-W)*(l-(W+d)/2) - A*(2*l-W)
P_E = lambda l, W, d, A: l*(l-2*W)*((l-(W+d)/2)*(l-2*d) - A) - A*(l-W)*(l-2*d)
for c in range(300):
    W, x, d = [Fr(int(k), 97) for k in rng.integers(1, 1000, 3)]; A = x*(x+W)*(x+(W+d)/2)/(2*x+W)
    assert P_T(-x, W, d, A) == 0 and P_E(-x, W, 0, A) == -x*P_S(-x, W, 0, A) and P_S(-x, W, d, A) == W*(2*A - x*(x+(W+d)/2)) > 0
    assert P_E(-x, W, d, A) * (2*x+W) == x*(x+(W+d)/2) * (2*d*(x*x+3*W*x+W*W) - x*W*W)
    w, e, t, l = float(W), float(d), float(A/8)**.5, float(rng.normal())
    for P, M in ((P_S, M_S), (P_T, M_T), (P_E, M_E)): m = M(w, e, t); q = np.linalg.det(l*np.eye(len(m)) - m); assert abs(q - P(l, w, e, 8*t*t)) < 1e-8 * (1 + np.abs(m).max()**4)
print('identities for the characteristic polynomials: exact at 300 rational points')
for V2, f in ((0, .455), (.547, .752)):
    lo, hi = .5*(1+V2)*.8, .5*(1+V2)
    for _ in range(60):
        m = (lo+hi)/2; w, dd = 1-V2, 1+V2-2*m; lo, hi = (m, hi) if low(M_E(w, dd, .216)) > low(M_T(w, dd, .216)) else (lo, m)
    print('U = 1, t = .216, V2 = %.3f: inversion above V1 = %.5f; for no t below V1 = %.5f' % (V2, hi, .45+.55*V2)); assert abs(hi - f) < 6e-4
W, d = 1., .0999; t = (W*(3*W+d)/24)**.5; print('d = .0999 W at the best t: S1 - T1 = %.2e;  d = .1001 W: %.2e' % (low(M_E(W, d, t)) - low(M_T(W, d, t)), low(M_E(W, .1001, t)) - low(M_T(W, .1001, t))))
for d in (.1, .05, .02, 0.):
    g = [(low(M_E(1, d, t)) - low(M_T(1, d, t)), t) for t in np.exp(np.linspace(-4, 3, 3000))]; m = min(g); print('U - V2 = 1, d = %.2f: most negative S1 - T1 = %.4f at t = %.3f, there T1 - S0 = %.3f' % (d, m[0], m[1], low(M_T(1, d, m[1])) - low(M_S(1, d, m[1]))))
print(peak()); print('SQUARE OK')
