"""Lattice check (needs python-flint, mpmath, numpy).  Ring of 3000 coupled oscillators H = 1/2 sum p_j^2 + m^2 q_j^2 + (q_{j+1}-q_j)^2, exact ground state,
two blocks of n sites with g sites missing between them.  No continuum formula and no modular theory is used: the normal modes of one block are computed from
its covariance matrix, the other block is the mirror image, and the CHSH value of four projections on two modes per side is evaluated exactly (floating point, many digits).
The trial modes come from a small search over windows of normal modes; so a negative V is no statement about the best possible value.
usage: chain.py m n g[,g...] digits [n g[,g...] digits ...]"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from modes_b import chsh, guard
from flint import arb, arb_mat, acb_mat, ctx
from mpmath import mp, mpf, matrix, nstr
import numpy as np
RING = 3000; lam = lambda q: -float(q.log().mid())/6.283185307
def modes(m, N, gaps, dps):
    ctx.dps = dps; mp.dps = dps-10; m = arb(m); z = arb(0)
    co = [(2*arb(j)/RING).cos_pi().mid() for j in range(RING)]; w = [(m*m+2-2*c).sqrt().mid() for c in co]; iw = [(1/x).mid() for x in w]
    X, P = [[(sum((v[k]*co[k*d % RING] for k in range(RING)), z)/(2*RING)).mid() for d in range(2*N+max(gaps)+2)] for v in (iw, w)]; guard()
    XB, PB = [arb_mat([[v[abs(i-j)] for j in range(N)] for i in range(N)]) for v in (X, P)]
    ev, R = acb_mat(PB*XB).eig(right=True, algorithm='approx'); half = arb(1)/2; tiny = arb(10)**(-dps//3); occ = [(ev[i].real.mid().sqrt()-half).mid() for i in range(N)]
    U, W, n = [], [], []
    for i in sorted((i for i in range(N) if occ[i] > tiny), key=lambda i: -float(occ[i].log().mid())):
        nu = (occ[i]+half).mid(); re = [R[r, i].real.mid() for r in range(N)]; im = [R[r, i].imag.mid() for r in range(N)]
        u = arb_mat([[q] for q in (re if max(abs(float(q)) for q in re) > max(abs(float(q)) for q in im) else im)])
        s = (nu/(u.transpose()*XB*u)[0, 0]).sqrt(); u = arb_mat([[(u[r, 0]*s).mid()] for r in range(N)]); v = XB*u*(1/nu)
        U.append([u[r, 0].mid() for r in range(N)]); W.append([v[r, 0].mid() for r in range(N)]); n.append(occ[i])
    K = len(n); UM, WM = arb_mat(U), arb_mat(W); err = 0
    for E, diag in ((UM*WM.transpose(), [arb(1)]*K), (UM*XB*UM.transpose(), [q+half for q in n]), (WM*PB*WM.transpose(), [q+half for q in n])):
        err = max(err, max(abs(float((E[i, j]-(diag[i] if i == j else 0)).mid())) for i in range(K) for j in range(K)))
    print(f"chain m={m.str(4, radius=False)} block={N} normal modes kept={K} largest error of the normal form={err:.0e}", flush=True); out = {}
    for g in gaps:
        XA, PA = [arb_mat([[v[i+j+g+1] for j in range(N)] for i in range(N)]) for v in (X, P)]; a, b = UM*XA*UM.transpose(), WM*PA*WM.transpose()
        out[g] = [[[((a[i, j]+e*b[i, j])/2).mid() for j in range(K)] for i in range(K)] for e in (-1, 1)]
    return n, out
def best(N, g, n, C, D):
    K = len(n); lm = [lam(q) for q in n]; z = arb(0); res = None; dot = lambda u, v: sum((p*q for p, q in zip(u, v)), z)
    for j0 in range(2, K-1, 2):
        if lm[j0] < 2: continue
        if lm[j0] > 22: break
        for c in np.arange(lm[j0]+1, min(lm[-1], lm[j0]*1.75+2), 1.0):
            J = [j for j in range(j0, K) if lm[j] < c+5]
            if len(J) < 3: continue
            r0 = (-arb.pi()*arb(float(c))).exp(); M = [(n[j]/r0+r0)/2 for j in J]; Cx = lambda x: [sum((C[i][j]*x[b] for b, j in enumerate(J)), z) for i in J]
            Ch = np.array([[float((C[i][j]/(M[a]*M[b]).sqrt()).mid()) for b, j in enumerate(J)] for a, i in enumerate(J)])
            for pen in (0, 1, 2):                          # weights that narrow the packet
                wd = np.array([np.exp(-pen*.15*(lm[j]-c)**2) for j in J]); e, U = np.linalg.eigh(Ch*wd[:, None]*wd[None, :]); y = U[:, int(np.argmax(abs(e)))]*wd
                x1 = [arb(float(y[a]))/M[a].sqrt() for a in range(len(J))]; x1 = [q/dot(x1, x1).sqrt() for q in x1]; c1 = Cx(x1)
                x2 = [c1[a]/(1+n[j]) for a, j in enumerate(J)]; x2 = [q/dot(x2, x2).sqrt() for q in x2]; nm = lambda u: sum((n[j]*u[a]*u[a] for a, j in enumerate(J)), z)
                n1 = nm(x1); kap = dot(x1, c1)**2/n1; eta = 1-sum((c1[a]**2/(1+n[j]) for a, j in enumerate(J)), z)/n1
                est = float((kap-2*eta-4*abs(dot(x2, Cx(x2)))*nm(x2)/n1).mid()); sc = est*float(n1.mid()) if est > 0 else est
                if res is None or sc > res[0]: res = (sc, J, x1, x2, float(kap.mid()), float(eta.mid()))
    _, J, x1, x2, kap, eta = res; X = [x1, x2]; A2 = lambda x: mpf(x.mid().str(mp.dps, radius=False))
    G = lambda F: matrix([[A2(F(X[i], X[j])) for j in range(2)] for i in range(2)]); bil = lambda Q: (lambda u, v: sum((u[a]*Q[i][j]*v[b] for a, i in enumerate(J) for b, j in enumerate(J)), z))
    r = chsh(G(dot), G(lambda u, v: sum((n[j]*u[a]*v[a] for a, j in enumerate(J)), z)), G(bil(C)), G(bil(D))); f = lambda q: nstr(q, 5)
    print(f"  block={N} missing sites={g} window=[{lm[J[0]]:.1f},{lm[J[-1]]:.1f}] kappa={kap:.4g} eta={eta:.4g} P(a1)={f(r['pa'])} P11/P={f(r['r11'])} loss={f(r['loss'])} P22/P={f(r['r22'])} V/P={f(r['V']/r['pa'])} V={f(r['V'])}", flush=True); guard()
if __name__ == '__main__':
    a = sys.argv[2:]
    for q in range(0, len(a), 3):
        gaps = [int(x) for x in a[q+1].split(',')]; n, out = modes(sys.argv[1], int(a[q]), gaps, int(a[q+2]))
        for g in gaps: best(int(a[q]), g, n, *out[g])
