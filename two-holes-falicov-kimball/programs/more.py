# Up to eight holes: for every U in [A,B] and n = 3,..,8 one patch s' with E_n - E_0 <= n (U/2 - tau), where tau is the number of the certificate (its log is read).
# With the one-hole bound of the certificate, E_1 - E_0 >= U/2 - tau + d, this gives n E_1 - E_n - (n-1) E_0 >= n d. Ball arithmetic as in certificate.py.
# usage: more.py LOG_OF_CERTIFICATE A B STEP
import sys, re, time
from certificate import *
LOG = sys.argv[1]; q = lambda s: fmpq(int(round(float(s)*10**6)), 10**6); A, B, h = map(q, sys.argv[2:5])
cells = [(q(a), q(b), math.ceil(float(t)*UNIT)+10**6) for a, b, t in re.findall(r'^\[([\d.]+),([\d.]+)\] .*?tau>=([\d.]+) .* OK', open(LOG).read(), re.M)]
PATCH = {(p, r): star(tilt(p, r)) for p, r in ((3, 2), (4, 2), (5, 2), (6, 2), (3, 3), (4, 3), (5, 3), (4, 4), (5, 4), (5, 5), (6, 5), (6, 6))}
LT = 22; _A = np.zeros((LT*LT, LT*LT)); ix = lambda x, y: (x % LT)*LT+y % LT
for x in range(LT):
    for y in range(LT):
        for z in (ix(x+1, y), ix(x, y+1)): _A[ix(x, y), z] = _A[z, ix(x, y)] = 1
_ev = np.linalg.eigvalsh(_A); _ch = np.array([1. if (x+y) % 2 else -1. for x in range(LT) for y in range(LT)]); LAM = {k: np.linalg.eigvalsh((np.abs(np.array(C)[:, None]-np.array(C)[None]).sum(2) == 1)*1.)[-1] for k, C in PATCH.items()}
def guess(U):          # floating point: which patch for which n
    T = {}
    for (p, r) in PATCH:
        if LAM[p, r] >= U/2-.02: continue
        s = _ch.copy()
        for x, y in tilt(p, r): s[ix(x+8, y+11)] = -1
        w = np.linalg.eigvalsh(np.diag(U/2*s)-_A); n = int((s < 0).sum()); D = .5*(np.sqrt(_ev**2+U*U/4).sum()-np.abs(w).sum()); l = -w[n-8:n][::-1]; T[p, r] = [(k*U/2-D-l[:k].sum())/k for k in range(1, 9)]
    return T
bad = cnt = 0; small = 9; a = A; t0 = time.time(); end = A
while a < B:
    b = min(a+h, B); hit = [c for c in cells if c[0] < b and c[1] > a]; cover = sum((min(c[1], b)-max(c[0], a) for c in hit), fmpq(0)); assert cover == b-a, 'the log does not cover the interval'; tau = max(c[2] for c in hit); cell = Cell(a, b); g = guess(float(a.p)/float(a.q)); ok = True
    done = {}; cand = {n: set(g) for n in range(3, 9)}
    while len(done) < 6:   # best patch for each n; if its levels cannot be certified, the next one
        n0 = [n for n in cand if n not in done and not cand[n]]
        if n0: ok = False; done[n0[0]] = f'{n0[0]}: none'; continue
        g2 = {n: max(cand[n], key=lambda z: g[z][n-1]) for n in cand if n not in done}; z = min(g2.values()); ns = [n for n in g2 if g2[n] == z]; C = PATCH[z]
        try: D = cell.upper(C); l = levels(C, a, max(ns), 3e-6)
        except (ArithmeticError, AssertionError): cand[max(ns)].discard(z); continue
        for n in ns:
            t = down((arb(a)*n/2-D-sum((arb(x) for x in l[:n]), arb(0)))/n); m = (t-tau)/UNIT; ok = ok and t >= tau; small = min(small, m); done[n] = f'{n}: {z[0]}x{z[1]} {m:+.4f}'
    cnt += 1; bad += not ok; print(f'[{dec(a)},{dec(b)}] tau {tau/UNIT:.6f}; gain per hole beyond tau: '+', '.join(done[n] for n in sorted(done)), 'OK' if ok else 'FAIL', flush=True); a = b
print(f'RESULT more [{dec(A)},{dec(B)}] cells {cnt}, n = 3 to 8, smallest gain {small:.4f}, failures {bad} {"OK" if not bad else "FAIL"} time {time.time()-t0:.0f} s'); sys.exit(bad > 0)
