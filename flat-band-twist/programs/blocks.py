# Theorem 1.6 block by block.  For M >= 4 the gap itself never sees lambda_ij (text after (1.11)); so the blocks of the conserved set D are
# diagonalised one by one, for one and more pairs.  Third program, imports neither holes.py nor electrons.py: basis states e_I (x) e_J, I = orbitals
# with an electron of spin up, J = of spin down; D is the symmetric difference of I and J; one-body operators from minors, without occupation signs.
# Tested: D is conserved; lowest level for |D| = 2 is lambda_ij (1.10); second level for D empty is lambda_2; lowest level for |D| >= 4 is not below
# the smallest lambda_ij with i, j in D; lambda_2 <= lambda_ij.   usage: blocks.py M COUNT SEED [control]  (control: e^(i phi) for e^(2 i phi) in (1.10))
import sys, itertools, numpy as np
from math import pi
M, count, seed = map(int, sys.argv[1:4]); wrong = 'control' in sys.argv; rng = np.random.default_rng(seed); I0 = np.eye(M); PAIRS = list(itertools.combinations(range(M), 2))
def second(n):                              # c_i^+ c_j on n electrons: <I|dGamma(A)|J> = d/dt det (1 + tA)[I, J] at t = 0
    S = list(itertools.combinations(range(M), n)); E = np.zeros((M, M, len(S), len(S)))
    for i, j, p, q in itertools.product(range(M), range(M), range(len(S)), range(len(S))):
        for k in range(n): E[i, j, p, q] += round(np.linalg.det(np.array([[float((a, b) == (i, j)) if c == k else float(a == b) for c, b in enumerate(S[q])] for a in S[p]])))
    return S, E
SEC = {n: second(n) for n in range(1, M//2+1)}
def matrix(vec, w, n):                      # sum_x w_x (n_up(v_x) - n_down(v_x))^2 ; spin down lives in the complex conjugate vectors
    E = SEC[n][1]; D = E.shape[2]; one = np.eye(D); U = np.einsum('xi,xj,ijab->xab', vec, vec.conj(), E, optimize=True); S = np.einsum('x,xab,xbc->ac', w, U, U, optimize=True)
    return np.kron(S, one) + np.kron(one, S.conj()) - 2*np.einsum('x,xac,xbd->abcd', w, U, U.conj(), optimize=True).reshape(D*D, D*D)
dev = dict(conserved=0., two=0., empty=0.); below = order = 0; n2 = n4 = sec = phases = 0
for q in range(count):
    ed = [(i, j, rng.gamma(.7)+.02, rng.uniform(0, 2*pi)) for i, j in PAIRS if rng.random() < (.5, .8, 1.)[q % 3] for _ in range(rng.integers(1, 4))] or [(0, 1, 1., 0.)]
    eta = rng.gamma(.4, size=M)*(q % 4 == 0); vec, w = [I0[i]+0j for i in range(M)], list(eta); d = np.zeros(M); C = np.zeros((M, M)); Z = C+0j
    for i, j, c, ph in ed: vec += [(I0[i] + s*np.exp(1j*ph)*I0[j])/2**.5 for s in (1, -1)]; w += [c, c]; d[i] += c; d[j] += c; C[i, j] += c; Z[i, j] += c*np.exp((1j if wrong else 2j)*ph)
    vec, w = np.array(vec), np.array(w); lam = {(i, j): eta[i]+eta[j]+d[i]+d[j]-C[i, j]-abs(Z[i, j]) for i, j in PAIRS}; l2 = np.linalg.eigvalsh(np.diag(d)-C-C.T)[1]; sc = w.max(); order += M >= 4 and min(lam.values()) < l2-1e-9*sc
    phases += any(abs(C[p]-abs(Z[p])) > 1e-6 for p in PAIRS)
    for n, (S, _) in SEC.items():
        K = matrix(vec, w, n); lab = [tuple(sorted(set(I) ^ set(J))) for I in S for J in S]; blocks = {}; sec += 1
        for k, x in enumerate(lab): blocks.setdefault(x, []).append(k)
        num = np.array([list(blocks).index(x) for x in lab]); dev['conserved'] = max(dev['conserved'], abs(K*(num[:, None] != num[None])).max()/sc)
        for x, ix in blocks.items():
            e = np.linalg.eigvalsh(K[np.ix_(ix, ix)])
            if len(x) == 0: dev['empty'] = max(dev['empty'], abs(e[0])/sc, abs(e[1]-l2)/sc)
            elif len(x) == 2: n2 += 1; r = abs(e[0]-lam[x])/sc; dev['two'] = max(dev['two'], r); below += wrong and r > 1e-6
            else: n4 += 1; below += e[0] < min(lam[p] for p in itertools.combinations(x, 2))-1e-9*sc and not wrong
if wrong: print(f'REFUSED: with the phase of one electron formula (1.10) fails in {below} of {n2} blocks with |D| = 2' if below else 'accepted'); sys.exit(1)
ok = max(dev.values()) < 1e-9 and below == 0 and order == 0
print(f'RESULT blocks M={M}: {count} graphs ({phases} with phases that matter), {sec} sectors, {n2} blocks with |D| = 2 and {n4} with |D| >= 4: D conserved, levels as in Section 6, lambda_2 not above lambda_ij: {ok}'); sys.exit(int(not ok))
