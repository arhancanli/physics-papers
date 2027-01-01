# Second, independent check: no two pairs of levels with the same sum, by rigorous enclosure.
# H has integer entries (real and imaginary parts).  Floating point only PROPOSES eigenvectors V and levels L;
# they are rounded to integers / 2^S and everything after that is exact integer arithmetic:
#   d >= |V*V - 1|_F,  r >= |HV - VL|_F  =>  sorted levels of H lie within e = (1+d) r + 2 (1+d) |L| d of sorted L
#   (polar factor U = V P^-1, |P^-1 - 1| <= d for d <= 1/2, Weyl).  Smallest distance of the sums L_i+L_j > 4e  =>  all sums differ.
import sys, math, resource, numpy as np
S = 46; ONE = 1 << S
PAULI = [np.array(m) for m in ([[1,0],[0,1]], [[0,1],[1,0]], [[0,-1j],[1j,0]], [[1,0],[0,-1]])]
def ring(N, terms):                                       # terms: list of (coefficient, [pauli index on site x, x+1, ...])
    n = 2**N; H = np.zeros((n, n), complex)
    for c, word in terms:
        for x in range(N):
            f = [PAULI[0]]*N
            for i, a in enumerate(word): f[(x+i) % N] = PAULI[a] if i < N else f[(x+i) % N]
            M = np.array([[1]])
            for m in f: M = np.kron(M, m)
            H += c*M
    return H
def ints(M): return np.array([[int(round(float(v)*ONE)) for v in row] for row in M], dtype=object)
def up(num, den): return (num + den - 1)//den
def enclose(H):
    E, V = np.linalg.eigh(H); n = len(E)
    Hr, Hi = H.real.round().astype(int).astype(object), H.imag.round().astype(int).astype(object)
    assert np.abs(H - (Hr.astype(float) + 1j*Hi.astype(float))).max() == 0
    A, B = ints(V.real), ints(V.imag); L = [int(round(float(x)*ONE)) for x in E]; La = np.array(L, dtype=object)
    Gr = A.T.dot(A) + B.T.dot(B) - np.eye(n, dtype=int).astype(object)*ONE*ONE; Gi = A.T.dot(B) - B.T.dot(A)   # times ONE^2
    d = math.isqrt(int((Gr*Gr).sum() + (Gi*Gi).sum())) + 1                                                    # times ONE^2
    Rr = (Hr.dot(A) - Hi.dot(B))*ONE - A*La; Ri = (Hr.dot(B) + Hi.dot(A))*ONE - B*La                          # times ONE^2
    r = math.isqrt(int((Rr*Rr).sum() + (Ri*Ri).sum())) + 1
    Q = ONE*ONE; assert 2*d <= Q
    Lm = max(abs(x) for x in L)                                                                               # times ONE
    e = up((Q+d)*r, Q) + up(2*(Q+d)*Lm*d, Q*ONE)                                                              # times ONE^2
    s = sorted(L[i]+L[j] for i in range(n) for j in range(i, n)); g = min(b-a for a, b in zip(s, s[1:]))*ONE
    return n*(n+1)//2, g/Q, 4*e/Q, g > 4*e
def family(J, D, h, g): return [(J,[1,1]), (J,[2,2]), (D,[1,2]), (-D,[2,1]), (h,[3]), (g,[1])]
def ladder(N, m, par, g):                                 # m qubits per site: free chains (J,D,h) in the layers, coupled by g * prod_i X
    q = N*m; n = 2**q; s = np.arange(n); H = np.zeros((n, n), complex); bit = lambda x, i: 1 - 2*((s >> (i*N + x % N)) & 1)
    for i, (J, D, h) in enumerate(par):
        for x in range(N):
            a, b = bit(x, i), bit(x+1, i); H[s ^ (1 << (i*N+x)) ^ (1 << (i*N+(x+1) % N)), s] += J*(1-a*b) + 1j*D*(b-a); H[s, s] += h*a
    for x in range(N): H[s ^ sum(1 << (i*N+x) for i in range(m)), s] += g
    return H
def randomk(rng, k):
    t = []
    for w in np.ndindex(*(4,)*k):
        if w[0]: t.append((int(rng.integers(-9, 10)), list(w)))
    return t
if __name__ == "__main__":
    rng = np.random.default_rng(20270101); bad = 0
    jobs = [("family (3,2,1,4), two sites", 5, family(3,2,1,4), True), ("family (3,2,1,4), two sites", 7, family(3,2,1,4), True)]
    for N in (3, 4, 5, 6): jobs.append(("random three-site couplings", N, randomk(rng, 3), True))
    for N in (5, 6): jobs.append(("random two-site couplings", N, randomk(rng, 2), True))
    jobs += [("CONTROL g=0, free", 5, family(3,2,1,0), False), ("CONTROL D=0, mirror symmetric", 5, family(3,0,1,4), False)]
    for N in (3, 4):
        for i in range(3): jobs.append(("CONTROL random two-site couplings", N, randomk(rng, 2), False))
    jobs += [("family (3,2,1,4), two sites", 8, family(3,2,1,4), True), ("two qubits per site, two sites", 3, ladder(3, 2, [(3,2,1), (5,1,2)], 4), True),
             ("CONTROL two qubits per site, g=0", 3, ladder(3, 2, [(3,2,1), (5,1,2)], 0), False)]
    for name, N, t, want in jobs:
        c, g, e, ok = enclose(t if isinstance(t, np.ndarray) else ring(N, t)); bad += ok != want
        print("N=%d %-36s %5d sums, smallest distance %.3e, 4*error %.1e  %s%s" % (N, name, c, g, e, "ALL DIFFERENT (proved)" if ok else "not separated", "" if ok == want else "  UNEXPECTED"), flush=True)
        if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss > 280e6: sys.exit("memory limit")
    print("unexpected results:", bad, " peak MB %.0f" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)); sys.exit(bad > 0)
