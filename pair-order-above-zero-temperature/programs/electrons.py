# True electrons: two vertices, one edge, M = 1 (orbitals 1, 1', edge, idle on each vertex; 16 modes, 65536 states) with Jordan-Wigner signs.
# The singlets and q are built from creation operators; exp(-H/T) and <q_1* q_2> are compared with formulas (3) and (4) of the paper. Exact up to rounding.
import numpy as np, itertools, math, sys, resource
bad = 0
def say(ok, text):
    global bad
    bad += (not ok); print(("PASS " if ok else "FAIL ") + text, flush=True)
NM = 16; DIM = 1 << NM; I = np.arange(DIM)
par = np.array([bin(i).count("1") & 1 for i in range(1 << 8)], dtype=np.int8)
def parity(x): return par[x & 255] ^ par[x >> 8]
def mode(v, o, s): return 8*v+2*o+s                      # o = 0, 1 (site orbitals of group 1, 2), 2 (edge), 3 (idle)
def ann(m, psi):                                         # c_m psi
    out = np.zeros_like(psi); src = I[(I >> m) & 1 == 1]; out[src ^ (1 << m)] = psi[src]*(1-2*parity(src & ((1 << m)-1))).astype(float); return out
def cre(m, psi):
    out = np.zeros_like(psi); src = I[(I >> m) & 1 == 0]; out[src | (1 << m)] = psi[src]*(1-2*parity(src & ((1 << m)-1))).astype(float); return out
def pair(v, a, b, psi, dag):                             # singlet of the orbitals a, b: q = (c_b,dn c_a,up - c_b,up c_a,dn)/sqrt 2
    if dag: return (cre(mode(v, a, 0), cre(mode(v, b, 1), psi))-cre(mode(v, a, 1), cre(mode(v, b, 0), psi)))/math.sqrt(2)
    return (ann(mode(v, b, 1), ann(mode(v, a, 0), psi))-ann(mode(v, b, 0), ann(mode(v, a, 1), psi)))/math.sqrt(2)
EV = [A for r in (0, 2, 4) for A in itertools.combinations(range(4), r)]
def sing(v, A, psi):                                     # creates the chosen singlet s_A on vertex v
    A = list(A)
    if A == [0, 1, 2, 3]: return pair(v, 0, 1, pair(v, 2, 3, psi, 1), 1)
    return pair(v, A[0], A[1], psi, 1) if A else psi
vac = np.zeros(DIM); vac[0] = 1
good = {(A, B): sing(0, A, sing(1, B, vac)) for A in EV for B in EV}; keys = list(good); G = np.array([good[k] for k in keys])
say(abs(G @ G.T-np.eye(64)).max() < 1e-12, "the 64 states s_A s_B are orthonormal")
ix = {k: i for i, k in enumerate(keys)}; tog = lambda A, *o: tuple(sorted(set(A) ^ set(o)))
h = np.zeros((64, 64)); h0 = np.zeros((64, 64))
for (A, B), j in ix.items():
    for f in (0, 1):
        if f not in A and f in B:
            i = ix[tog(A, f, 2), tog(B, f, 2)]; h0[i, j] += 1
            if (2 in A) != (2 in B): h[i, j] += 1
def num(k): return len(k[0])+len(k[1])
say(all(num(keys[i]) == num(keys[j]) for i, j in zip(*np.nonzero(h))), "each term of H keeps the number of electrons")
say(any(num(keys[i]) != num(keys[j]) for i, j in zip(*np.nonzero(h0))), "control, must fail: without the condition on the edge the number is not kept")
mv = {abs(len(keys[i][0])-len(keys[j][0])) for i, j in zip(*np.nonzero(h))}; say(mv == {0, 2}, f"a hop changes the number of electrons of a vertex by {sorted(mv)}: with the edge electron two electrons can pass at once")
q = [lambda psi, v=v: pair(v, 0, 1, psi, 0) for v in (0, 1)]; qd = [lambda psi, v=v: pair(v, 0, 1, psi, 1) for v in (0, 1)]
# q_1* q_2 between good states; states with a broken vertex have the energy J per broken vertex, no hop, and no mean of q_1* q_2 (last test)
O = np.array([G @ qd[0](q[1](g)) for g in G]).T
On = np.zeros((64, 64)); Os = np.zeros((64, 64))              # neutral operator (group 1 to group 2) and one hole alone (with the idle orbital)
for (A, B), j in ix.items():
    if 0 in B and 1 not in B and 1 in A and 0 not in A: On[ix[tog(A, 0, 1), tog(B, 0, 1)], j] = 1
    if 0 in B and 0 not in A: Os[ix[tog(A, 0, 3), tog(B, 0, 3)], j] = 1
for t, J, T in ((1., 3., .7), (.8, 1., 2.), (1.5, 20., .4)):
    b = 1/T; H = -t*(h+h.T); e, U = np.linalg.eigh(H); R = (U*np.exp(-b*e)) @ U.T; D = 4**4-2**3
    Zf = np.trace(R)+2*8*D*math.exp(-b*J)+D*D*math.exp(-2*b*J); cor = np.trace(R @ O)/Zf
    lam = 2*t; z = 0; g2 = 0; Sx = np.array([[0, .5], [.5, 0]]); Sy = np.array([[0, -.5j], [.5j, 0]]); X = (np.kron(Sx, Sx)+np.kron(Sy, Sy)).real
    for c, p in ((0, .5), (1, .25), (-1, .25)):
        w, V = np.linalg.eigh(X); r = (V*np.exp(b*lam*c*w)) @ V.T; zz = np.trace(r); gg = np.trace(r @ np.kron(Sx, Sx)); z += 4*p*zz*zz; g2 += 4*p*gg*gg
    zb = 2*(2*4)*D*math.exp(-b*J)+D*D*math.exp(-2*b*J)
    say(abs(Zf/(z+zb)-1) < 1e-12 and abs(cor-4*g2/(z+zb)) < 1e-12, f"t, J, T = {t}, {J}, {T}: trace {Zf:.6f} = formula (3) {z+zb:.6f}; <q_1* q_2> = {cor:.8f} = formula (4) {4*g2/(z+zb):.8f}")
    cn = np.trace(R @ On)/Zf; cs = np.trace(R @ Os)/Zf; say(abs(cn-cor) < 1e-12 and abs(cs) < 1e-12, f"the neutral operator has the same correlation {cn:.8f}, one hole alone {abs(cs):.1e}")
# q on one vertex, all 256 states
one = [np.array([sing(v, A, vac) for A in EV]) for v in (0, 1)]
loc = [o.reshape(8, 256, 256)[:, 0, :] if v == 0 else o.reshape(8, 256, 256)[:, :, 0] for v, o in enumerate(one)]   # coefficients in the 256 states of one vertex
P0 = loc[0].T @ loc[0]; P1 = loc[1].T @ loc[1]
nq = [0, 0]
for v, L in enumerate(loc):
    d = 256; qm = np.zeros((d, d))
    for k in range(d):
        x = np.zeros(DIM); x[k if v == 0 else k << 8] = 1; y = q[v](x); qm[:, k] = y.reshape(256, 256)[0, :] if v == 0 else y.reshape(256, 256)[:, 0]
    P = L.T @ L; Q = np.eye(d)-P; nq[v] = abs(np.trace(Q @ qm @ Q))+abs(P @ qm @ P-qm @ P).max()
say(max(nq) < 1e-12 and abs(np.trace(np.eye(256)-P0)-(4**4-2**3)) < 1e-9, "q maps good states to good states; its trace over the D = 248 broken states of a vertex is zero")
m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform == "darwin" else 2**10); say(m < 280, f"peak {m:.0f} MB")
print("RESULT: all passed" if not bad else f"RESULT: {bad} FAILED")
