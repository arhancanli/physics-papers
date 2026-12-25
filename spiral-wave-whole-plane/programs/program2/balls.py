"""Second program, helpers: enclosures of the form "array of doubles plus one radius", for the tail (s6_tail.py) and the assembly (s7_assembly.py).
Standard model of floating-point arithmetic: every sum, product, quotient of doubles has relative error <= U=2^-53; a sum of n products has error <= g(n) times the sum of the absolute values,
in any order of the operations (g contains a factor 4 for complex numbers and for the evaluation of the radii themselves). UP rounds computed bounds up.
Seq(x, r): sequence x of Fourier coefficients (modes -n..n), l1 distance to the exact one <= r.   Mat(a, r): matrix, spectral norm of the difference to the exact one <= r."""
import numpy as np
U = 2.**-53; UP = 1+1e-9
def g(n): return 4.*(n+8)*U
def fro(a): return float(np.sqrt((np.abs(a)**2).sum()))*UP
def spec(a):                                              # certified upper bound of the spectral norm: c-a*a >= 0 is proved by a Cholesky factorization with a shift above its rounding error
    a = a if a.shape[0] >= a.shape[1] else a.conj().T; n = a.shape[1]; f2 = fro(a)**2
    if n == 1 or f2 == 0: return np.sqrt(f2)*UP
    G = a.conj().T@a; G = .5*(G+G.conj().T); err = (g(a.shape[0])+4*U)*f2; c = max(np.linalg.eigvalsh(G)[-1], 0.)*(1+1e-10)+4*err
    accept(G, c, err); return float(np.sqrt(c))*UP
def accept(G, c, err):                                    # raises LinAlgError unless c-G >= err (G Hermitian doubles)
    n = len(G); B = -G; B[np.arange(n), np.arange(n)] += c-err-9*(n+3)*U*n*c; np.linalg.cholesky(B)
class Mat:
    __slots__ = ("a", "r", "f_")
    def __init__(s, a, r=0.): s.a, s.r, s.f_ = a, float(r), None
    def f(s):
        if s.f_ is None: s.f_ = fro(s.a)
        return s.f_
    def __matmul__(s, o): return Mat(s.a@o.a, (s.f()*o.r+s.r*(o.f()+o.r)+g(s.a.shape[1])*s.f()*o.f())*UP)
    def __add__(s, o): a = s.a+o.a; return Mat(a, (s.r+o.r+2*U*fro(a))*UP)
    def __sub__(s, o): a = s.a-o.a; return Mat(a, (s.r+o.r+2*U*fro(a))*UP)
    def __rmul__(s, c): a = c*s.a; return Mat(a, (abs(c)*s.r+16*U*fro(a))*UP)   # scalar with relative error <= 12 U
    def dl(s, d): a = d[:, None]*s.a; return Mat(a, (np.abs(d).max()*s.r+16*U*fro(a))*UP)   # diagonal matrix from the left, relative error <= 12 U
    def rows(s, i): return Mat(s.a[i], s.r)
    def norm(s): return (spec(s.a)+s.r)*UP
class Seq:
    __slots__ = ("x", "r")
    def __init__(s, x, r=0.): s.x, s.r = np.asarray(x, complex), float(r)
    def n1(s): return (float(np.abs(s.x).sum())+s.r)*UP
    def pad(s, k): q = (k-len(s.x))//2; return np.pad(s.x, q) if q else s.x
    def __add__(s, o): k = max(len(s.x), len(o.x)); x = s.pad(k)+o.pad(k); return Seq(x, (s.r+o.r+2*U*np.abs(x).sum())*UP)
    def __mul__(s, o): a, b = s.n1(), o.n1(); return Seq(np.convolve(s.x, o.x), (s.r*b+o.r*a+g(min(len(s.x), len(o.x)))*a*b)*UP)
    def sc(s, c): x = s.x*c; return Seq(x, (np.abs(c).max()*s.r+16*U*np.abs(x).sum())*UP)   # number or multiplier (one entry a mode), relative error <= 12 U
    def sym(s): return Seq(.5*(s.x+s.x[::-1].conj()), s.r)      # the exact function is real: symmetrizing does not increase the error
def total(l):                                             # sum of a list of sequences
    s = l[0]
    for y in l[1:]: s = s+y
    return s
