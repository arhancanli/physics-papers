"""Single steps of the expansion (floating point): determinant bound, numbers of trees, first-order formula against exact diagonalisation.
usage: python -B lemmas.py"""
import numpy as np, itertools, math
from common import Tests
T = Tests()
rng = np.random.default_rng(5)
def trial(sign=1, tau=1.0, a=0.5, nu=0.875, d=8, slices=4):
    n = rng.integers(2, 7); X = rng.normal(size=(d, d))+1j*rng.normal(size=(d, d)); q, _ = np.linalg.qr(X)
    E = np.concatenate([1+rng.exponential(.5, d//2), -1-rng.exponential(.5, d//2)]); T = slices*tau
    t, s = rng.uniform(0, T, n), rng.uniform(0, T, n); z = np.exp(a*tau)*np.exp(2j*np.pi*rng.uniform(size=slices-1))
    vec = lambda k, c: (lambda v: v/np.linalg.norm(v, axis=1)[:, None])(rng.normal(size=(k, d))+c*1j*rng.normal(size=(k, d)))
    u, v = vec(n, 1), vec(n, 1); 
    if rng.uniform() < .5: v = u[rng.permutation(n)]
    if rng.uniform() < .5: s = np.clip(t+rng.normal(size=n)*.05, 0, T)
    r = rng.normal(size=(2*n, 3)); r /= np.linalg.norm(r, axis=1)[:, None]
    if rng.uniform() < .5: r[:] = r[0]
    M = np.zeros((n, n), complex)
    for i in range(n):
        for j in range(n):
            x = t[i]-s[j]; f = np.where(E > 0, np.exp(-x*np.where(E > 0, E, 0)), 0) if x > 0 else -sign*np.where(E < 0, np.exp(-x*np.where(E < 0, E, 0)), 0)
            w = 1 if x > 0 else np.prod([z[k-1] for k in range(1, slices) if t[i] < k*tau <= s[j]])
            M[i, j] = np.exp(nu*x)*w*(r[i]@r[n+j])*((u[i].conj()@q)*f*(q.conj().T@v[j])).sum()
    return abs(np.linalg.det(M))/np.exp(n*a*tau)
good = max(trial(1) for _ in range(40000))
T.test('determinant bound, 40000 random cases with replicas and complex weights', good <= 1, f'largest quotient {good:.4f}')
def sharp(chrono, n):   # u = v = (e_+ + e_-)/sqrt 2, energies +-1, times close together: entries near +-1/2
    t, s = np.sort(rng.uniform(0, 1e-3, n)), np.sort(rng.uniform(0, 1e-3, n)); x = t[:, None]-s[None, :]
    sg = np.where(x > 0, 1, -1) if chrono else rng.choice([-1, 1], size=(n, n))
    return abs(np.linalg.det(.5*sg*np.exp(-abs(x))))
a = {n: max(sharp(True, n) for _ in range(20000)) for n in (4, 8, 12)}; b = {n: max(sharp(False, n) for _ in range(20000)) for n in (8, 12)}
T.test('determinants close to equal times', max(a.values()) <= 1, {n: round(float(x), 4) for n, x in a.items()}); T.control('signs that do not come from a time order', min(b.values()) > 1, {n: round(float(x), 1) for n, x in b.items()})
def trees(m, l):   # number of (tree, choice of fields) with m vertices of four fields and l of two fields, by enumeration of the degrees
    ff = math.factorial; tot = 0
    for d in itertools.product(*([range(1, 5)]*m+[range(1, 3)]*l)):
        if sum(d) == 2*(m+l-1): q = ff(m+l-2); q //= math.prod(ff(x-1) for x in d); tot += q*math.prod(ff(4)//ff(4-x) for x in d[:m])*math.prod(ff(2)//ff(2-x) for x in d[m:])
    return tot
ok = all(trees(m, l) == math.factorial(m+l-2)*4**m*2**l*math.comb(3*m+l, m+l-2) for m in range(1, 6) for l in range(0, 4) if m+l >= 2)
T.test('number of trees (m+l-2)! 4^m 2^l binom(3m+l, m+l-2)', ok); T.test('and at most 27^m (m-2)! for l = 0, 64^m 8^l m! l! in general', all(4**m*math.comb(3*m, m-2) <= 27**m for m in range(2, 60)) and all(math.factorial(m+l-2)*4**m*2**l*math.comb(3*m+l, m+l-2) <= 64**m*8**l*math.factorial(m)*math.factorial(l) for m in range(0, 25) for l in range(0, 25) if m+l >= 2))
q = np.exp(2j*np.pi*np.arange(4000)/4000); T.test('|1 - e^w| >= |w|/2 for |w| <= 1/2', all(abs(1-np.exp(r*q)).min() >= r/2 for r in np.linspace(.001, .5, 200))); T.control('the same for |w| up to 2 pi', abs(1-np.exp(2*np.pi*q)).min() < .1)
sx, sz = np.array([[0, 1], [1, 0.]]), np.diag([1., -1.]); om = 0.6
for n, seen in ((4, .728278), (5, .717083), (6, .712100)):
    k = 2*np.pi*np.arange(n)/n; D = np.zeros((2*n, 2*n), complex)
    for x in range(n):
        for y in range(n):
            f = np.exp(1j*k*(x-y))/n; D[2*x:2*x+2, 2*y:2*y+2] = (f*(1+.5*(1-np.cos(k)))).sum()*sz+(f*np.sin(k)).sum()*sx
    E, q = np.linalg.eigh(D); p0 = np.zeros(2*n); p0[::2] = 1/np.sqrt(n); fn = lambda g: (q*g)@q.conj().T
    G = fn(np.where(E > 0, 1/(om+E-1), -1/(om-E+1))); S = fn(np.sign(E)); tot = part = 0
    for x in range(n):
        M = np.zeros((2*n, 2*n)); M[2*x:2*x+2, 2*x:2*x+2] = sx; R = np.zeros((2*n, 2*n)); R[2*x, 2*x] = R[2*x+1, 2*x+1] = 1
        tot += (-p0@M@G@M@p0+.5*p0@R@S@R@p0).real; part += (-p0@M@fn(np.where(E > 0, 1/(om+E-1), 0))@M@p0+.5*p0@R@S@R@p0).real
    T.test(f'ring n={n}: first-order formula against full spectra', abs(tot-seen) < 3e-6, f'{tot:+.6f}'); T.control('without the forbidden pairs', abs(part-seen) > .1, f'{part:+.6f}')
# small Fock spaces with four electron states and one oscillator, tadpoles not zero: exact diagonalisation against the second-order formula
rng=np.random.default_rng(5); nf=4; nb=7; c=[]
for j in range(nf):
    m=np.eye(1)
    for i in range(nf): m=np.kron(m, np.diag([1.,-1]) if i<j else (np.array([[0,1.],[0,0]]) if i==j else np.eye(2)))
    c.append(m)
I=np.eye(2**nf)
def second(M): return sum(M[i,j]*(c[i].T@c[j]-c[j]@c[i].T)/2 for i in range(nf) for j in range(nf))
a=np.diag(np.sqrt(np.arange(1,nb)),1); B=np.eye(nb); worst=0; wrong=9.
for trial in range(4):
    e=np.array([1.0,1.7,-1.1,-1.9])+0.1*rng.random(4); D=np.diag(e); om=0.8+rng.random(); v=0.7
    M=.3*(rng.normal(size=(4,4))+1j*rng.normal(size=(4,4))); R=.3*(rng.normal(size=(4,4))+1j*rng.normal(size=(4,4)))
    J=second(M); r=second(R); H0=np.kron(second(D),B)+om*np.kron(I,a.T@a)
    V1=np.kron(J,a)+np.kron(J.conj().T,a.T); V2=v*np.kron(r.conj().T@r+r@r.conj().T,B)/2
    Q=np.rint(np.diag(second(np.eye(4))).real).astype(int); idx=[np.flatnonzero(np.repeat(Q,nb)==q) for q in (0,1)]
    def gap(g):
        H=H0+g*V1+g*g*V2; x=[np.linalg.eigvalsh(H[np.ix_(i,i)])[0] for i in idx]; return x[1]-x[0]
    d=lambda g:(gap(g)-gap(0))/g**2
    num=(4*d(0.01)-d(0.02))/3
    Pp=np.diag((e>0)*1.); Pm=np.diag((e<0)*1.); S=(Pp-Pm); Md=M.conj().T; t=-np.trace(S@Md)/2; e0=e[0]
    tr=-abs(Md[1,0])**2/(om+e[1]-e0)-(abs(Md[0,0]+t)**2-abs(t)**2)/om
    bl=sum(abs(Md[0,m])**2/(om+e0-e[m]) for m in (2,3)); ctl=tr-bl; tr+=bl
    co=0
    for X in (R,R.conj().T):
        tx=-np.trace(S@X)/2; Xd=X.conj().T
        co+=v/2*(abs(X[0,0]+tx)**2-abs(tx)**2-abs(X[0,0])**2+(Xd@Pp@X)[0,0].real-(X@Pm@Xd)[0,0].real)
    worst=max(worst,abs(num-tr-co)); wrong=min(wrong,abs(num-ctl-co))
T.test('random Fock spaces: difference of the charges', worst < 2e-6, worst); T.control('sign of the forbidden pairs reversed', wrong > .01, round(float(wrong), 3)); T.end()
