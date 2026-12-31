# Random sequences of landscapes (active spots, collars, treated spots) with the changed rule: a spot of order > L_(k+1)/M waits.
# At every step: the properties of Lemma 3.1 and Lemma 5.1 and the inequalities of Section 7.1.  M is small here (3 to 60); the proof needs M near 10^24.
# FLOATING POINT; illustration only, no part of a proof.   usage: python spots.py NUMBER
import bisect, math, random, resource, sys
be = .95; L = lambda k: (1+be)**k
class Run:
    def __init__(s, N, K, M, rule, rng):
        s.N, s.K, s.M, s.rule, s.rng = N, K, M, rule, rng; s.meta = []; s.spots = []; s.hist = {0: []}; s.cnt = {}; s.al = math.log(257/256)/math.log(2+400*K*M)
    def c(s, name, good): z = s.cnt.setdefault(name, [0, 0]); z[0] += 1; z[1] += not good
    def find(s, x):                              # maximal metaspin (a, b, scale, intervals) that contains x
        i = bisect.bisect_right([m[0] for m in s.meta], x)-1; return s.meta[i] if i >= 0 and s.meta[i][1] >= x else None
    def collar(s, x, k, d):                      # outer ends of the four collars on the side d = +1 or -1 of the end x
        out = []
        for _ in range(4):
            h = 0.
            while h < L(k+1):
                n = x+d
                if n < 0 or n >= s.N: break
                m = s.find(n)
                if m: x = m[1] if d > 0 else m[0]; h += .5*L(m[2]); continue
                nx = [m[0] for m in s.meta if m[0] > n] if d > 0 else [m[1] for m in s.meta if m[1] < n]
                room = (((min(nx) if d > 0 else max(nx))-n)*d) if nx else (s.N-n if d > 0 else n+1); take = min(room, max(1, math.ceil(L(k+1)-h-1e-12))); x += d*take; h += take
            out.append(x)
        return out
    def J(s, a, b, k): l, r = s.collar(a, k, -1), s.collar(b, k, 1); return [(a, b)] + list(zip(l, r))
    def fits(s, t): return all(m[1] < t[0] or m[0] > t[1] or (t[0] <= m[0] and m[1] <= t[1]) for m in s.meta)
    def step(s, k, rate):
        rng, K, M = s.rng, s.K, s.M; iv = []; g = []
        for _ in range(rng.choice([0, 1, 1, 2, 3]) if rng.random() < rate else 0):
            a = rng.randrange(s.N)
            if s.spots and rng.random() < .5: t = rng.choice(s.spots); a = max(0, min(s.N-1, rng.choice(t[:2]) + rng.randint(-int(60*L(k)), int(60*L(k)))))
            b = min(s.N-1, a+rng.randrange(max(1, int(8*L(k)))))
            for m in s.meta:
                if m[0] <= b and m[1] >= a: a, b = min(a, m[0]), max(b, m[1])
            iv.append((a, b))
        for a, b in sorted(iv):
            if g and a <= g[-1][1]: g[-1] = (g[-1][0], max(b, g[-1][1]))
            else: g.append((a, b))
        new = [(a, b, max(math.ceil(L(k)), b-a+1)) for a, b in g if not any(t[0] <= a and b <= t[1] for t in s.spots)]; half = []
        for t in sorted(s.spots+new):
            if half and t[0] <= half[-1][1]: half[-1] = (half[-1][0], max(half[-1][1], t[1]), half[-1][2]+t[2])
            else: half.append(t)
        s.hist[k+.5] = list(half); cur = [(t, s.J(t[0], t[1], k), False, [t[2]]) for t in half]; again = True
        for t in half: s.c('no metaspin is cut by a spot', s.fits(t))
        while again:
            again = False; cur.sort(key=lambda z: z[0][0]); o = []
            for z in cur:
                if o and z[1][4][0] <= o[-1][1][4][1]:
                    p = o[-1]; gap = z[0][0]-p[0][1]-1; s.c('gap between fused spots <= 100 K L_k', gap <= 100*K*L(k)); t = (p[0][0], z[0][1], p[0][2]+z[0][2]+gap); o[-1] = (t, s.J(t[0], t[1], k), True, p[3]+z[3]); again = True
                else: o.append(z)
            cur = o
        for t, J, f, u in cur:
            if f: s.c('fusion: w^alpha <= sum of u^alpha', t[2]**s.al <= sum(x**s.al for x in u)*(1+1e-12))
            if J[4] == (0, s.N-1): return False
        nxt = []; newm = []
        for t, J, f, u in cur:
            lp = t[1]-t[0]+1; l4 = J[4][1]-J[4][0]+1; wait = t[2] > L(k+1)/M if s.rule == 'new' else lp > L(k+1)
            if f or wait: nxt.append(t)
            elif l4 > K*L(k): nxt.append((*J[4], t[2]+l4-lp))
            else:
                s.treat(t, k)
                if rng.random() < .6: newm.append((*J[4], k, J))
                else: nxt.append((*J[4], max(math.ceil(L(k)), l4)))
        for m in newm: s.meta = [o for o in s.meta if o[1] < m[0] or o[0] > m[1]] + [m]
        s.meta.sort(); s.spots = sorted(nxt); s.hist[k+1] = list(s.spots)
        for t in s.spots: s.c('order >= max(L_k/(2M), length)', t[2] >= max(L(k+1)/(2*M if s.rule == 'new' else 2), t[1]-t[0]+1)-1e-9); s.c('no metaspin is cut by a spot', s.fits(t))
        return True
    def treat(s, t, k):                          # Lemma 5.1 at a treatable spot
        a, b, o = t; H = s.hist; ins = lambda z: a <= z[0] and z[1] <= b; s.c('order of a treated spot <= L_(k+1)/M', o <= L(k+1)/s.M+1e-9); j0 = k
        while j0 > 0 and any(map(ins, H[j0])) and any(map(ins, H[j0-.5])): j0 -= 1
        s.c('(i) L_(j0) <= order', L(j0) <= o+1e-9); s.c('(i) no spot of scale j0 inside', not any(map(ins, H[j0])))
        for d, y in ((1, b), (-1, a)):
            has = lambda j: any(ins(z) and (z[1] if d > 0 else z[0]) == y for z in H[j+.5]); j1 = k
            while j1 > 0 and has(j1-1): j1 -= 1
            if j1: s.c('(ii) L_(j1-1) <= order', L(j1-1) <= o+1e-9)
            for m in s.meta:
                e = m[0]-y-1 if d > 0 else y-m[1]-1
                if e >= 0: s.c('(ii) metaspin outside: small or far', m[2] < j1 or e >= 4*L(m[2]+1)-1e-9); s.c('teeth: small or 100 times farther', m[2] < j1 or e >= 400*L(m[2]+1))
ok = True
def total(rule, n, rng):
    tot = {}
    for _ in range(n):
        r = Run(rng.choice([20000, 200000, 2000000]), rng.choice([20, 40, 100]), rng.choice([3, 8, 20, 60]), rule, rng); k = 0; q = rng.choice([.3, .6, .9])
        while k < 26 and r.step(k, q): k += 1
        for name, z in r.cnt.items(): w = tot.setdefault(name, [0, 0]); w[0] += z[0]; w[1] += z[1]
    return tot
def control(name, passes, text):
    global ok; ok &= not passes; print('CONTROL ' + name + ': ' + text + (': ACCEPTED' if passes else ': refused'), flush=True)
n = int(sys.argv[1]) if len(sys.argv) > 1 else 3000; rng = random.Random(20261231); T = total('new', n, rng); teeth = T.pop('teeth: small or 100 times farther')
for name in sorted(T): good = T[name][1] == 0 and T[name][0] > 100; ok &= good; print(('ok    ' if good else 'FAIL  ') + '%-40s tests %7d violations %d' % (name, *T[name]))
control('metaspin small or 100 times farther than claimed', teeth[1] == 0, '%d of %d violated' % (teeth[1], teeth[0])); z = total('old', max(200, n//6), rng)['order of a treated spot <= L_(k+1)/M']
control('rule of the preprint (length <= L_(k+1)) gives a small order', z[1] == 0, '%d of %d violated' % (z[1], z[0]))
def powers(K, M, al, n=20000):                   # Section 7.1 with orders u >= max(1, R/(2M))
    v = [0]*4
    for _ in range(n):
        R = math.exp(rng.uniform(0, 25)); lo = max(1., R/(2*M)); u = [lo*math.exp(rng.choice([0, rng.uniform(0, 8)])) for _ in range(rng.randint(2, 6))]; w = sum(u)+(len(u)-1)*100*K*R; N = rng.uniform((K-2)*R, 50*K*R); x = u[0]
        v[0] += w**al > sum(y**al for y in u)*(1+1e-12); v[1] += (x+N)**al-x**al > N**al/256*(1+1e-9); v[2] += .5*lo**al < R**al/4*(1-1e-12); v[3] += R**(-al/2)*x**al < (2*M)**(-al/2)*x**(al/2)*(1-1e-9)
    return v
for K, M in ((100, 1), (100, 50), (100, 10**7), (100, 10**24), (400, 10**24)): v = powers(K, M, math.log(257/256)/math.log(2+400*K*M)); ok &= max(v) == 0; print(('ok    ' if max(v) == 0 else 'FAIL  ') + 'powers of the orders, K=%d M=%.0e: violations of the four inequalities %s' % (K, M, v))
v = powers(100, 10**24, math.log(257/256)/math.log(2+200*100)); control('exponent alpha of the preprint with M = 10^24', max(v) == 0, 'violations %s of 20000' % v)
print('peak MB %.0f' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (2**20 if sys.platform == 'darwin' else 2**10))); print('RESULT ok' if ok else 'RESULT FAILED'); sys.exit(0 if ok else 1)
