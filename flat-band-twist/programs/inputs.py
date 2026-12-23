# Inputs that both programs read: the flat-band models and the random frames.  No Hamiltonian is built here.
import numpy as np, itertools
from math import pi
def bond_lattice(d):                       # two sites (+,-) on every bond of Z^d; orbital of vertex 0 as {cell: amplitudes}
    amp = 1/np.sqrt(4*d); u = {(0,)*d: np.full(2*d, amp)}
    for i in range(d):
        v = np.zeros(2*d); v[2*i], v[2*i+1] = amp, -amp; u[tuple(-int(j == i) for j in range(d))] = v
    return u
w3 = np.exp(2j*pi/3)
COMPACT = {'chain': bond_lattice(1), 'square': bond_lattice(2),
           'phase3': {(0,): np.array([1, 1, 1])/6**.5, (1,): np.array([1, w3, w3*w3])/6**.5},   # complex, 3 sites per cell
           'broken': {(0,): np.array([1, 1])/2**.5}}                                           # control: cells not connected
def sawtooth(nu2):                         # Tasaki's chain; uniform pairing only for nu2 = 3/4
    return lambda k: np.array([1, -np.sqrt(nu2)*(1 + np.exp(1j*k[0]))])
def bloch(name):                           # (d, normalised Bloch vector as a function of k)
    if name in COMPACT:
        u = COMPACT[name]; return len(next(iter(u))), lambda k: sum(np.exp(-1j*np.dot(k, R))*a for R, a in u.items())
    f = sawtooth({'sawtooth': .75, 'nonuniform': 4.}[name]); return 1, lambda k: f(k)/np.linalg.norm(f(k))
# explicit constants of the lower bound: (eps, s, C*^2, l*) for the two bond lattices, every used overlap is 1/2
CONST = {'chain': (.5, 2, (4*.75**.5 + 2)**2/.5, 2), 'square': (.25, 4, (4*.75**.5 + 2)**2/.5, 2)}
def equal_norm(F, it=4000):                # nearest-type iteration to a tight frame with rows of equal length
    N, M = F.shape
    for _ in range(it):
        a, _, b = np.linalg.svd(F, full_matrices=False); F = a@b; q = np.linalg.norm(F, axis=1)
        if abs(q - (M/N)**.5).max() < 1e-12: return F
        F = F/q[:, None]*(M/N)**.5
    return None
def gauss(rng, N, M, real): return rng.normal(size=(N, M)) + (0 if real else 1j*rng.normal(size=(N, M)))
def random_frames(M, N, count, seed):      # even numbers: uniform pairing; odd numbers: arbitrary lengths (= arbitrary weights)
    rng = np.random.default_rng(seed); k = 0
    while k < count:
        F = gauss(rng, N, M, k % 4 > 1)
        F = equal_norm(F) if k % 2 == 0 else F*np.exp(rng.normal(size=(N, 1)))
        if F is None: continue
        k += 1; yield F
def lattice_frame(name, L):                # rows: sites of a chain of L cells at zero twist, columns: band momenta
    _, g = bloch(name); R = np.arange(L)
    return np.concatenate([np.kron(np.exp(2j*pi*j*R/L)[:, None], g((2*pi*j/L,))[:, None])/L**.5 for j in range(L)], axis=1)
def near_frames(name, count, seed):        # perturbations of the ring of four cells, where one pair and two pairs are degenerate
    F0 = lattice_frame(name, 4); rng = np.random.default_rng(seed); k = 0
    while k < count:
        F = F0 + (.02, .05, .15, .4)[k % 4]*gauss(rng, *F0.shape, False)/12**.5
        if k % 8 < 4: F = equal_norm(F)
        if F is None: continue
        k += 1; yield F
def random_graph(rng):                     # number of vertices, edges (i, j, weight, phase), site weights
    M = int(rng.integers(3, 7)); dens = rng.choice([.5, .8, 1.]); sc = rng.choice([.3, 1.5, 3.]); ph = rng.random() < .6
    E = [(i, j) for i in range(M) for j in range(i+1, M) if rng.random() < dens]; E += [e for e in E if rng.random() < .3]
    return M, [(i, j, float(np.exp(sc*rng.normal())), float(rng.uniform(0, 2*pi)*ph)) for i, j in E], \
        np.exp(sc*rng.normal(size=M))*(rng.random(M) < .5)*(rng.random() < .5)
TWISTS = {'chain': (0, .1, .5, 1., pi/2, 2.5, pi), 'phase3': (0, .1, .5, pi/2, pi), 'square': (0, .1, .5, pi/2, pi),
          'sawtooth': (0, pi/4, pi/2, 3*pi/4, pi), 'broken': (0, pi/2), 'nonuniform': (0, pi/2, pi)}
def fillings(name, M): return range(1, min(M//2, 3) + 1)
