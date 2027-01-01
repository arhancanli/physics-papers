# Loops that exclude t layers of nearest-neighbour gates on the toric code: direct test that no input reaches S, S' and W. Plain Python.
# qubits = edges of the square lattice, doubled midpoints: (odd, even) horizontal, (even, odd) vertical; a gate joins edges that differ by (+-1, +-1)
import itertools, resource, sys
def xor(fs):
    s = set()
    for f in fs: s ^= f
    return s
plaq = lambda x, y: {(2*x+1, 2*y), (2*x+1, 2*y+2), (2*x, 2*y+1), (2*x+2, 2*y+1)}
star = lambda x, y: {(2*x+1, 2*y), (2*x-1, 2*y), (2*x, 2*y+1), (2*x, 2*y-1)}
nb = lambda q: [(q[0]+a, q[1]+b) for a in (1, -1) for b in (1, -1)]
def grow(S, t):
    S = set(S)
    for _ in range(t): S |= {r for q in S for r in nb(q)}
    return S
def cut(B, W, t):                                                  # a cut of B into S, S' that meets W once each and has no common input with W, or None
    cr = sorted(B & W)
    if len(cr) != 2: return None
    gates = {tuple(sorted((q, r))) for q in grow(W, t) for r in nb(q)}; cones = [C for C in (grow(g, t - 1) for g in gates) if C & W and C & B]
    S = {cr[0]}; old = 0
    while len(S) > old:
        old = len(S)
        for C in cones:
            if C & S: S |= C & B
    Sp = B - S
    if cr[1] in S: return None
    assert not any(C & S and C & Sp and C & W for C in cones) and len(S & W) == 1 == len(Sp & W) and not (S & Sp)
    return S, Sp
def test(t, size):
    w, h, a, b = size; B = xor(plaq(x, y) for x in range(w) for y in range(h))
    for x0 in range(-a, w + 2):
        for y0 in range(-b, h + 2):
            c = cut(B, xor(star(x, y) for x in range(x0, x0 + a) for y in range(y0, y0 + b)), t)
            if c: return x0, y0, len(c[0]), len(c[1]), len(B), 2 * (a + b)
    return None
bad = 0
for t, size in ((1, (2, 1, 1, 1)), (2, (2, 5, 3, 5)), (3, (3, 7, 5, 7)), (4, (4, 9, 7, 9))):
    r = test(t, size) or test(t, (size[1], size[0], size[2], size[3])) or test(t, (size[0], size[1], size[3], size[2])); n = size[0]*size[1] + size[2]*size[3]; c = any(test(t + 1, s) for s in (size, (size[1], size[0], size[2], size[3])))
    good = bool(r) and not c; bad += not good
    print("ok  " if good else "FAILED", "%d layers: loops round %dx%d plaquettes and %dx%d stars, %s qubits long; mean violation >= 1/%d = %.5f ; control: the same loops fail for %d layers" % (t, *size, "%d and %d" % r[4:] if r else "-", 2 * n, .5 / n, t + 1), flush=True)
print("number of FAILED checks:", bad, " peak memory %.0f MB" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6)); sys.exit(bad > 0)
