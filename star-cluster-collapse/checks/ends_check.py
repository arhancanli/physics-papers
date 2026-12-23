# The ends of the branch (n=0, n=4) are the solutions that program 2 finds for Theorem 3.1.  Rigorous (ball arithmetic), but it uses the modules
# collapse_ball.py and collapse_family.py, so it is a supplement to program 2 and not independent of it.  About 1.5 minutes.
# usage: python checks/ends_check.py . n [control]     n = 0 or 4; control: compares with the point t+0.01 of the piece, must end with ok=False
#
# Let p* be the solution of the one-shot proof (collapse_ball.py proof n): |p1|,|p2|<=1, its orbit is in the block N1 from x1 on for ever.
# 1. (al,c)(p) for the whole square of p lies in the parameter square of the piece of the family at the end t = -4/5 (n=0) or 4/5 (n=4).
# 2. The piece has the block N2 from x2 < x1 on.  From x2 to x1 the orbit is followed in steps of 1/1024 (in ln x); at every node it is in N2 with
#    A=|eta^|/r, B=|B^|/r'.  In N2:  |eta^|' <= amax(|eta^|+theta r), |B^|' <= bmax/emin (|B^|+theta' r').  If (A+theta)exp(amax h) < 1+theta and
#    (B+theta')exp(bmax h/emin) < 1+theta' it cannot leave before the next node (the other faces cannot be crossed, condition (I)).
# 3. N1 (for the al of the square) is contained in N2, so the orbit stays in N2 for ever.
# By the uniqueness in the piece, p* is the solution of the branch at this n.
import sys, os, json, math
R, n = sys.argv[1], int(sys.argv[2])
ctl = len(sys.argv) > 3
sys.path.insert(0, os.path.join(R, 'program2'))
import collapse_ball as cb, collapse_family as cf
from flint import arb, ctx
ctx.prec = 160
o = cf.load([q for q in map(json.loads, open(os.path.join(R, 'program2/start_family.txt'))) if q['j'] == (0 if n == 0 else 99)][0])
logp = [json.loads(l[6:]) for l in open(os.path.join(R, 'logs/family_program2.txt')) if l.startswith('PIECE ')][o['j']]
ctx.prec = 320
assert logp['ok'] is True and logp['j'] == o['j'] and max(float(v) for v in logp['P']) < .5
C0, Z0_ = cb.C0, cb.Z0_
# ---- the one-shot proof of version 1, with its last shot and its polynomials recorded
rec = {}
sh, mf = cb.shoot, cb.manifold
def shoot(al, c, be, Send, K, target, **k):
    rec['shot'] = (al, c, sh(al, c, be, Send, K, target, **k))
    return rec['shot'][2]
def manifold(fr, be, d):
    rec['man'] = (fr, *mf(fr, be, d))
    return rec['man'][1:]
cb.shoot, cb.manifold = shoot, manifold
good = cb.proof(n)
al, c, (st1, P, inf) = rec['shot']
fr1, Y1, g1 = rec['man']
cb.manifold = mf
print('ENDS one-shot proof n=%d passed: %s' % (n, bool(good)), flush=True)
be = 1 - n
t = (-1 if n == 0 else 1) * cf.TAU + (arb('0.01') if ctl else 0)
# ---- 1. parameters
At = sum([v * t ** k for k, v in o['A'].items() if k], o['A'][0])
p1 = cb.scal(cb.sub(al, cb.const(At)), 1 / o['aa'])
cc = cb.const(0)
for i in range(cf.D // 2, -1, -1):
    cc = cb.add(cb.mul(cc, p1), cb.const(sum([v * t ** k for (i_, k), v in o['C'].items() if i_ == i and k], o['C'].get((i, 0), Z0_))))
p2 = cb.scal(cb.sub(c, cc), 1 / o['cc'])
ok1 = bool(p1.t < 1 and p2.t < 1)
print('ENDS parameters in the square of piece %d: |p1|<=%.4g |p2|<=%.4g  %s' % (o['j'], float(p1.t), float(p2.t), ok1), flush=True)
# ---- the block N2 of the piece, for the al of the square and this n
rE, rB, E0, S0 = cf.REta, cf.RB, cf.E0, cf.SIG0
box = [E0, S0, rE, rB]
val, dal, dnn = cf.block(o['Y'], o['g'], o['al0'], cf.node(o['j']), cb.sub(al, cb.const(o['al0'])).t, arb(1) / 50)
zero_ok = all(q.get(C0, Z0_).contains(0) for q in val[:3])
for q in val[:3]: q.pop(C0, None)
Pp, Rr, sd, mu, w, Zp, UZ = val
m1, m2, m3 = (0, 0, 1, 0), (0, 0, 0, 1), (0, 1, 0, 0)
th1, th2 = (cb.supp(Pp, box, (m1,)) / (Pp[m1].lower() * rE)).upper(), (cb.supp(Rr, box, (m2,)) / (Rr[m2].lower() * rB)).upper()
iso = bool(zero_ok and Pp[m1] > 0 and Rr[m2] > 0 and th1 < 1 and th2 < 1 and -sd[m3].upper() * S0 - cb.supp(sd, box, (m3,)) > 0
           and all(q[C0].lower() - cb.supp(q, box, (C0,)) > 0 for q in (mu, w, Zp, UZ)))
amax, bmax, mumax = Pp[m1].upper(), Rr[m2].upper(), (mu[C0].upper() + cb.supp(mu, box, (C0,))).upper()
print('ENDS block of the piece: isolating %s theta %.3f %.3f amax %.3f bmax %.3f mumax %.3f' % (iso, float(th1), float(th2), float(amax), float(bmax), float(mumax)), flush=True)
# ---- 2. from x2 to x1
UN = 2 ** 20
x1 = sum(int(float(h * UN)) for h in inf['hs'])
assert sum(inf['hs'], arb(0)) == arb(x1) / UN
s, P2, _ = cb.centre(al, c, be, 0.5, cb.KC)
pos = 0
for h in o['hs']:
    s, _, _ = cb.step(s, P2, cb.KST, cb.TAR, 0.25, h)
    pos += int(float(h * UN))
assert pos == logp['hsum'] and pos < x1
dn_ = cb.const(t / 40)                            # n - n_j
stay, nodes, worst, tight = True, 0, [0.0] * 4, 0.0
while True:
    y, b, sg, e = cf.end_coords(s, (*P2[:3], None), al, dn_, (o['Y'], o['g']), o['al0'])
    A, B = (y.t / rE).upper(), (b.t / rB).upper()
    inside = bool(A < 1 and B < 1 and sg.t < S0 and e.t < E0 and cb.rng(e) > 0)
    worst = [max(u, float(v)) for u, v in zip(worst, (A, B, sg.t / S0, e.t / E0))]
    nodes += 1
    if not inside:
        stay = False
        break
    if pos == x1: break
    h = min(1024, x1 - pos)
    hh = arb(h) / UN
    emin = cb.rng(e).lower() * (-mumax * hh).exp()
    q1, q2 = (A + th1) * (amax * hh).exp() / (1 + th1), (B + th2) * (bmax * hh / emin).exp() / (1 + th2)
    tight = max(tight, float(q1), float(q2))
    if not (q1 < 1 and q2 < 1):
        stay = False
        break
    s, _, _ = cb.step(s, P2, 18, 0, 1.0, hh)
    pos += h
print('ENDS from x2=%.3f to x=%.3f (x1=%.3f): nodes %d, stays %s; largest |eta^|/r %.3f |B^|/r\' %.3f |sigma|/s0 %.3f eps/e0 %.3f; largest quotient in the step test %.3f'
      % (.5 * math.exp(logp['hsum'] / UN), .5 * math.exp(pos / UN), .5 * math.exp(x1 / UN), nodes, stay, *worst, tight), flush=True)
# ---- 3. N1 inside N2, polynomials in (eps, sigma1, eta1^, B1^)
_, _, sg1, e1 = cb.end_coords(st1, P, al, fr1, be, Y1, g1)
r1 = arb(5) / 10 ** (9 if n == 0 else 8)
bx = [(e1.t * arb('1.001')).upper(), (sg1.t * arb('1.3')).upper(), r1, r1 / 4]     # the block of collapse_ball.proof
def prune(p):
    q, r = {}, Z0_
    for k, v in p.items():
        z = cb.supp({k: v}, bx)
        if k != C0 and (z < arb(10) ** -16 or sum(k) > 16): r = r + z
        else: q[k] = v
    q[C0] = q.get(C0, Z0_) + arb(0, r.upper())
    return q
alb = cb.rng(al)
dm = 1 / (fr1.mp - fr1.mm)
eta = cb.padd(Y1, cb.var(2))
dU = cb.psc(cb.padd(eta, cb.var(1), -1), dm)
dw = cb.padd(eta, dU, -fr1.mp)
B1 = cb.padd(g1, cb.var(3))
sg2, eta2 = prune(cb.padd(dw, dU, cf.FR.mm)), cb.padd(dw, dU, cf.FR.mp)
ps = [cb.cst(1)]
for _ in range(cf.DB): ps.append(prune(cb.pmul(ps[-1], sg2)))
def ev(f):
    s = {}
    for k, v in f.items():
        co = v[0] + (alb - o['al0']) * v[1] + dn_.c[0] * v[2]
        s = cb.padd(s, {(m[0] + k[0], *m[1:]): u * co for m, u in ps[k[1]].items()})
    return s
b_eta, b_B, b_s = cb.supp(cb.padd(eta2, ev(o['Y']), -1), bx), cb.supp(cb.padd(B1, ev(o['g']), -1), bx), cb.supp(sg2, bx)
ok3 = bool(b_eta < rE and b_B < rB and b_s < S0 and bx[0] < E0)
print('ENDS block of the one-shot proof inside the block of the piece: |eta^|/r<=%.3g |B^|/r\'<=%.3g |sigma|/s0<=%.3g eps/e0<=%.3g  %s'
      % (float(b_eta / rE), float(b_B / rB), float(b_s / S0), float(bx[0] / E0), ok3))
print('RESULT ends n=%d%s ok=%s' % (n, ' control' if ctl else '', bool(good and ok1 and iso and stay and pos == x1 and ok3)))
