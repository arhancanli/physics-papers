"""Untrusted part: finds the matrices F (floating point) and the boxes. Nothing in the proof depends on this file.

usage: python generate.py boxes boxes.jsonl        computes F for a list of boxes and writes certificates/sNN.jsonl and sNN.npy
       python generate.py search out.jsonl R0 R1 ..  searches boxes that cover all alpha and n for Re in [R0,R1], [R1,R2], ...

F comes from a robust Lyapunov iteration: solve X A + A* X = 2 Q at the centre of the box, with Q first the dissipation form; then add to Q
the positive parts of the losses at the four corners of the box and repeat, at most ten times. F is rounded to single precision."""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
import numpy as np, scipy.linalg as sl
import program1, program2
HERE = os.path.dirname(os.path.abspath(__file__)); _G = {}
def fl(X): return np.array([[complex(float(X[i, j].real.mid()), float(X[i, j].imag.mid())) for j in range(X.ncols())] for i in range(X.nrows())])
def fast(kind, n, qq, rot=0):
    k = (kind, n, qq, Fr(rot), program1.SHEAR)
    if k not in _G:
        if len(_G) > 6: _G.clear()
        M, K0, K1, fam = program1.pieces(kind, n, qq, rot); _G[k] = ([fl(x) for x in M], [fl(x) for x in K0], [fl(x) for x in K1], fam)
    return _G[k]
def ev(P, idx, a, R):
    M, K0, K1, _ = P; ix = np.ix_(idx, idx)
    return sum(a**i*M[i][ix] for i in range(3)), sum(a**i*(K0[i][ix]+R*K1[i][ix]) for i in range(5))
def pos(E): w, U = np.linalg.eigh(E); return (U*np.clip(w, 0, None))@U.conj().T
def h2(X): return (X+X.conj().T)/2
def tau(kind, n, q, R): return float((1-abs(program1.A(program1.SHEAR))*program1.A(R)*program1.tail_b2(kind, n, q)).mid())
def robust(kind, n, a1, a2, R1, R2, p, q, rot=0, iters=10, safety=1.15, target=0.3):
    qq = q+4; P = fast(kind, n, qq, rot); fam = P[3]; idx = np.concatenate([f*qq+np.arange(p) for f in range(fam)]); a0 = (a1+a2)/2
    M, K = ev(P, idx, a0, R2); Mi = h2(np.linalg.inv(M)); D = h2(ev(P, idx, a0, 0.)[1]); Tc, U = sl.schur((Mi@K).conj().T, output='complex')
    if np.min(np.diag(Tc).real) <= 0: return None, -9.        # unstable at the centre: no certificate exists
    trs = sl.get_lapack_funcs('trsyl', (Tc,)); V = [ev(P, idx, a, R) for a, R in ((a1, R2), (a2, R2), (a1, R1), (a2, R1))]; Q = D.copy(); best = (None, -9.)
    for it in range(iters):
        Y, sc, info = trs(Tc, Tc, U.conj().T@(2*Q)@U, tranb='C'); X = h2(U@Y@U.conj().T/sc); F = h2(Mi@(X-M)@Mi); mn = 9; add = []
        for Mv, Kv in V: T = h2(Kv+Mv@(F@Kv)); mn = min(mn, np.linalg.eigvalsh(T)[0]); add.append(pos(Q-T))
        if mn > best[1]: best = (F, mn)
        if mn > target: break
        Q = D+safety*(add[0]+add[1]+0.7*(add[2]+add[3]))
        if not np.isfinite(Q).all() or np.linalg.norm(Q) > 1e7*np.linalg.norm(D): break
    return best
def pack(F): return (np.tril(F.real)+np.tril(F.imag, -1).T).astype('<f4')
def certificates(c, depth=0):
    """list of (certificate, packed F) for a box; a box refused by program 2 is halved in alpha (6 more functions)"""
    F, mn = robust(c['kind'], c['n'], *[float(Fr(x)) for x in c['box']], c['p'], c['q'])
    if F is not None:
        G = pack(F)
        if program2.check(c['kind'], c['n'], c['box'], c['p'], c['q'], program1.unpack(G))[0]: return [(c, G)]
    if depth >= 5: raise SystemExit(('no certificate', c))
    a, b, R1, R2 = c['box']; m = str((Fr(a)+Fr(b))/2); e = 6 if depth == 0 else 0; out = []
    for bx in ([a, m, R1, R2], [m, b, R1, R2]): out += certificates(dict(c, box=bx, p=c['p']+e, q=c['q']+e), depth+1)
    return out
def q_for(kind, n, R, want=0.35, extra=0):
    q = 6
    while tau(kind, n, q, R) < want: q += 1
    return q+extra
def boxes(f, only=None):
    B = [json.loads(l) for l in open(f)]; strips = sorted({(Fr(b['box'][2]), Fr(b['box'][3])) for b in B})
    for k, s in enumerate(strips, 1):
        name = 's%02d' % k
        if only and name not in only: continue
        L = sorted([b for b in B if (Fr(b['box'][2]), Fr(b['box'][3])) == s], key=lambda b: (b['n'], Fr(b['box'][0]))); t0 = time.time(); at = i = 0; data = []
        with open(f'{HERE}/certificates/{name}.jsonl', 'w') as o:
            for b in L:
                for c, G in certificates(b):
                    i += 1; o.write(json.dumps(dict(id='%s-%04d' % (name, i), kind=c['kind'], n=c['n'], box=c['box'], p=c['p'], q=c['q'], N=len(G), at=at))+'\n'); data.append(G.ravel()); at += G.size
        np.save(f'{HERE}/certificates/{name}.npy', np.concatenate(data))
        print('RESULT', name, 'Re', *s, len(L), 'boxes', i, 'certificates', '%.0f s' % (time.time()-t0), flush=True)
def search(out, Rs):
    def analytic(kind, n, a, R): return bool((program1.A(R)-program1.A(a)**2)*program1.tail_b2(kind, n, 0) < 1)
    fo = open(out, 'a')
    for R1, R2 in zip(Rs[:-1], Rs[1:]):
        f1, f2 = float(Fr(R1)), float(Fr(R2)); n = 0
        while not analytic('pipe' if n else 'axi', n, Fr(0), Fr(R2)):
            kind = 'pipe' if n else 'axi'; a = Fr(0); w = 5.0/max(f2, 50); q1 = max(q_for(kind, n, f2), 14 if f2 <= 400 else 18); fails = cnt = 0
            while not analytic(kind, n, a, Fr(R2)):
                q = q1+(0 if fails < 5 else 8); p = q-4; a2 = a+Fr(max(1, round(w*2**20)), 2**20); bx = [str(a), str(a2), R1, R2]
                F, mn = robust(kind, n, float(a), float(a2), f1, f2, p, q)
                if F is not None and mn > 0.05 and program2.check(kind, n, bx, p, q, program1.unpack(pack(F)))[0]:
                    fo.write(json.dumps(dict(kind=kind, n=n, box=bx, p=p, q=q))+'\n'); fo.flush(); a = a2; cnt += 1
                    w *= 1.5 if fails == 0 else 1.15; fails = 0; w = min(w, max(3*float(a), w if cnt < 3 else 0))
                else:
                    w *= 0.6; fails += 1; w = w/0.6**5 if fails == 5 else w
                    if fails > 25: raise SystemExit(('stuck', n, float(a), R1, R2))
            print('Re', R1, R2, 'n', n, cnt, 'boxes, alpha to %.2f' % float(a), flush=True); n += 1
if __name__ == "__main__":
    if sys.argv[1] == 'boxes': boxes(sys.argv[2], sys.argv[3:])
    else: search(sys.argv[2], sys.argv[3:])
