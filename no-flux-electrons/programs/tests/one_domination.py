# Direct test of Section 4: the bound (4.3) and one reflection step, for the smallest system: a ring of L = 4 points (d = 1), one orbital, no spin, k = 0.
# Two time cells: w(t,t') = w for t in the later, t' in the earlier cell, antisymmetric. Then D_x = lam w eta2_x eta1_x, D'_x = -lam w eta2*_x eta1*_x,
# eta = integral of the letter over its cell, omega = 2 (w Theta/2)^2. The words commute and square to zero under the time order, so the exponential of K_h
# is a finite sum over sets of words, and each cell needs only sorted integrals of sets of letters, which solve a linear differential equation.
import numpy as np, itertools, resource
from scipy.optimize import minimize
rng = np.random.default_rng(7); L = 4; n = 2**L
def mode(j):
    r = np.eye(1)
    for i in range(L): r = np.kron(r, np.diag([1., -1.]) if i < j else np.array([[0, 1.], [0, 0]]) if i == j else np.eye(2))
    return r
c = [mode(j) for j in range(L)]; letters = c + [x.T for x in c]                      # letter j: a_j, letter L+j: a*_j
sets = sorted(range(2**(2*L)), key=lambda s: bin(s).count('1')); full = 2**(2*L)
def hamiltonian(A, lam, sign):                                                         # bonds (x,x+1), pair phase A_x, signs: product around the ring = sign
    H = np.zeros((n, n), complex)
    for x in range(L):
        s = sign if x == L-1 else 1.; h = np.exp(.5j*A[x])*c[x].T@c[(x+1) % L]; H -= lam*s*(h+h.conj().T)
    return H
def cell(H, tau, steps=16):                                                            # M_S(tau): sorted integrals of the letters in S with the semigroup
    M = np.zeros((full, n, n), complex); M[0] = np.eye(n)
    src = np.zeros((2*L, full), int); sg = np.zeros((2*L, full))
    for j in range(2*L):
        for S in range(full):
            if S >> j & 1: src[j, S] = S ^ (1 << j); sg[j, S] = (-1)**bin(S & ((1 << j)-1)).count('1')
    q = np.array(letters)
    def f(M):
        r = -H@M
        for j in range(2*L): r += sg[j][:, None, None]*(q[j]@M[src[j]])
        return r
    d = tau/steps
    for _ in range(steps):
        k1 = f(M); k2 = f(M+d/2*k1); k3 = f(M+d/2*k2); k4 = f(M+d*k3); M = M+d/6*(k1+2*k2+2*k3+k4)
    return M
order = np.array([(-1)**(bin(S).count('1')*(bin(S).count('1')-1)//2) for S in range(full)])
bits = np.array([[S >> j & 1 for S in range(full)] for j in range(2*L)], bool)
def traces(A, lam, Theta, sign=-1.): M = cell(hamiltonian(A, lam, sign), Theta/2); return np.einsum('sij,sji->s', M, M)      # everything that depends on A
def value(A, h, lam, w, t, phase=1.):
    v = np.zeros(L, complex); v2 = np.zeros(L, complex)                                # K = sum v_x D_x + v2_x D'_x
    for x in range(L):
        y = (x+1) % L; v[x] += np.conj(h[x]); v[y] -= np.conj(h[x])*np.exp(1j*phase*A[x]); v2[x] += h[x]; v2[y] -= h[x]*np.exp(-1j*phase*A[x])
    co = np.concatenate([lam*w*v, -lam*w*v2]); p = np.where(bits, co[:, None], 1).prod(0)
    return np.sum(order*p*t)
def ratio(A, h, lam, Theta, w, t, **k): return abs(value(A, h, lam, w, t, **k))*np.exp(-.5*2*(w*Theta/2)**2*np.sum(np.abs(h)**2))
def reflect(A, h):                                                                     # halves {0,1} and {2,3}, cut bonds (1,2), (3,0); mirror 0<->3, 1<->2
    Al = np.array([A[0], 0, -A[0], 0]); hl = np.array([h[0], 0, -np.exp(-1j*A[0])*h[0], 0])     # bond (2,3) is the reversed mirror image of (0,1)
    Ar = np.array([-A[2], 0, A[2], 0]); hr = np.array([-np.exp(-1j*A[2])*h[2], 0, h[2], 0])
    return (Al, hl), (Ar, hr)
worst = worst2 = wrong = -9.; imag = 0.; neg = 1e99
for it in range(20):
    lam, Theta, w = rng.uniform(.2, 1.2), rng.uniform(1, 5), rng.uniform(.2, 1.2); A = rng.uniform(-6.3, 6.3, L)*rng.choice([.1, 1.]); z0 = traces(np.zeros(L), lam, Theta)[0].real; t = traces(A, lam, Theta)
    (Al, _), (Ar, _) = reflect(A, np.zeros(L)); tl = traces(Al, lam, Theta); tr = traces(Ar, lam, Theta)
    for k in range(200):
        h = (rng.normal(size=L)+1j*rng.normal(size=L))*rng.choice([.2, .7, 1.5]); r = ratio(A, h, lam, Theta, w, t); worst = max(worst, r/z0); (_, hl), (_, hr) = reflect(A, h)
        wrong = max(wrong, ratio(A, h, lam, Theta, w, t, phase=-1.)**2/(ratio(Al, hl, lam, Theta, w, tl, phase=-1.)*ratio(Ar, hr, lam, Theta, w, tr, phase=-1.)))
        z = value(Al, hl, lam, w, tl); neg = min(neg, z.real); imag = max(imag, abs(z.imag)/abs(z)); worst2 = max(worst2, r**2/(ratio(Al, hl, lam, Theta, w, tl)*ratio(Ar, hr, lam, Theta, w, tr)))
print(f"4000 random cases: largest value/bound of (4.3) = {worst:.6f}; largest value/bound of one reflection = {worst2:.6f}; reflected values: smallest {neg:.3f}, imaginary part {imag:.1e}", flush=True)
def climb(A, lam, Theta, w, sign=-1., phase=1.):                                       # over all complex h, for one field A
    z0 = traces(np.zeros(L), lam, Theta, sign)[0].real; t = traces(A, lam, Theta, sign); best = 0
    for s in range(6):
        r = minimize(lambda x: -np.log(ratio(A, x[:L]+1j*x[L:], lam, Theta, w, t, phase=phase)/z0+1e-300), rng.normal(size=2*L)*.7, method='BFGS'); best = max(best, np.exp(-r.fun))
    return best
chi = np.array([.7, -1.1, 2., .4]); flat = np.array([chi[x]-chi[(x+1) % L] for x in range(L)])          # a pure gauge: E(A) = E(0), the bound is attained at h = 0
fields = [flat, .2*rng.normal(size=L), rng.uniform(-3, 3, L), np.array([0, 0, 0, np.pi])]
print("climbing over h, fields: pure gauge, weak, strong, twist: value/bound", [round(float(climb(A, 1., 3., .8)), 6) for A in fields], flush=True)
print(f"not decisive here: with the wrong phase e^(-iA) the largest values are {wrong:.4f} for one reflection and {climb(flat, 1., 12., .8, phase=-1.):.4f} for a pure gauge; this small system does not see it (two_operator does)")
print(f"CONTROL wrong crystal sign, electron flux pi: {climb(np.array([0, 0, 0, 2*np.pi]), 1., 3., .8, sign=1.):.4f}")
print("RESULT done, MB", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
