# The free sea on a ring (floating point). Tests of Lemma 8 (one-body and many-body, nothing of the proof is used for the left-hand sides) and of the finite-size bound eps_L.
import numpy as np, itertools, math
ok = True
def need(n, c):
    global ok
    if not c: ok = False; print('FAIL', n)
def one_body(N, a, phi, m=1.0):
    h = np.zeros((N, N), complex)
    for n in range(N): h[n, n] = m*(-1)**n; h[n, (n+1) % N] -= np.exp(1j*phi/N)/(2*a); h[(n+1) % N, n] -= np.exp(-1j*phi/N)/(2*a)
    w, v = np.linalg.eigh(h); return h, w, v
def sea(N, a, phi):
    h, w, v = one_body(N, a, phi); P = v[:, :N//2] @ v[:, :N//2].conj().T; L = N*a; z = np.arange(N); z = np.minimum(z, N-z)*a
    i, j = np.meshgrid(range(N), range(N), indexing='ij'); d = (i-j) % N; r2 = abs(P)**2; off = d != 0
    rho = np.mean(np.diag(P).real*(-1)**np.arange(N))+0.5*0; q = np.diag(P).real-(np.arange(N) % 2); rho = np.mean(q*(-1)**np.arange(N))
    G = z[d]/2-z[d]**2/(2*L); var = np.sum(G*r2)                                   # sum over k != 0 of S(k)
    k = 2*np.pi*(np.arange(N//2))/L+phi/L; dth = lambda p: np.cos(p)/(1+(np.sin(p)/a)**2)
    off0 = 0 if (N//2) % 2 else np.pi                                               # which momenta belong to phi does not matter for the sup over phi
    p = (2*np.pi*np.arange(N//2)+phi)/N+np.pi/2; s0 = np.sum(dth(p)**2)/(4*L)
    Ef = N/2+np.sum(w[:N//2]); S = np.array([np.sum((1-np.cos(2*np.pi*kk*d/N))*r2) for kk in range(1, N)]); kh = 2/a*np.abs(np.sin(np.pi*np.arange(1, N)/N)); S = S/(L*kh**2)
    return dict(Ef=Ef, V=var+rho**2*L/4, s0=s0, rho=rho, S=S, P=P, w=w, v=v, z=z[d], d=d)
if __name__ == '__main__':
    print('finite size: largest deviation from L times the density over 7 values of phi, divided by 10 L^2 exp(-m*(L-a))'); worst = 0
    for a in (1.0374, .6, .3, .12):
        ms = math.asinh(a)/a; Nb = 2*int(200/a/2); R = sea(Nb, a, .7) if Nb < 900 else sea(900, a, .7); Lb = (Nb if Nb < 900 else 900)*a; d1, d2 = R['Ef']/Lb, (R['V']+R['s0'])/Lb; line = []
        for L in (6, 10, 14, 20, 26):
            N = 2*int(L/a/2); N = min(N, 220); L = N*a; e = 10*L*L*math.exp(-ms*(L-a)); D = [sea(N, a, f) for f in np.linspace(0, np.pi, 7)]
            x = max(abs(s['Ef']-d1*L) for s in D)/e; y = max(abs(s['V']+s['s0']-d2*L) for s in D)/e; t = max(abs(s['s0']*1-R['s0']) for s in D)/e; noise = 1e-11*N/e
            line.append('L %.1f: %.1e %.1e %.1e%s' % (L, x, y, t, ' (rounding)' if noise > .01 else '')); worst = max(worst, 0 if noise > .01 else max(x, y, t))
        print(' a %.4f' % a, '; '.join(line))
    print(' largest ratio %.3f' % worst); need('eps_L', worst < 1)
    print('Lemma 8 on long rings'); 
    for a in (1.0374, .5, .2, .08):
        N = 2*int(40/a/2); N = min(N, 600); L = N*a; s = sea(N, a, 1.1); P = s['P']; Pp = np.eye(N)-P
        X = -s['z']/2*(Pp-P); X[s['d'] == 0] = 0; o = np.linalg.norm(Pp@X@P)**2/L; k = 2*np.pi*np.arange(1, N)/L; k = np.minimum(k, 2*np.pi/a-k); kh = 2/a*np.sin(k*a/2)
        b = (k/kh)**2*np.minimum(1/16, .1812/k); r = np.max(s['S']/b); sz = np.diag((-1.0)**np.arange(N)); st = np.linalg.norm(Pp@sz@P)**2*(a*s['rho']/2)**2/L
        e = np.exp(-2j*np.pi*5*np.arange(N)/N); A = Pp@np.diag(e)@P; B = Pp@np.diag(e*(-1.0)**np.arange(N))@P; cross = abs(np.vdot(A, B)); cS = (np.sum(s['S']**2)+s['s0']**2)/L
        print(' a %.4f L %.1f: |P\'XP|^2/L %.5f (1/16 = .0625)  mean part %.5f (.0031)  sum S^2/L %.5f (.0091+.067/L)  S(k)/bound <= %.3f  overlap of k and k+pi/a %.0e' % (a, L, o, st, cS, r, cross))
        need('lemma 3', o < 1/16 and st < .0031 and cS < .0091+.067/L and r <= 1+1e-9 and cross < 1e-9)
    def many(N, a, phi):                                                                # full many-body vectors on a small ring
        L = N*a; conf = [c for c in itertools.combinations(range(N), N//2)]; ix = {c: i for i, c in enumerate(conf)}; n = len(conf)
        def second(h):
            H = np.zeros((n, n), complex)
            for c, i in ix.items():
                s = set(c); H[i, i] += sum(h[x, x] for x in c)
                for y in c:
                    for x in range(N):
                        if x not in s and h[x, y] != 0:
                            rest = [u for u in c if u != y]; sg = (-1)**(c.index(y)+sum(u < x for u in rest)); H[ix[tuple(sorted(rest+[x]))], i] += sg*h[x, y]
            return H
        def ground(f):
            w, v = np.linalg.eigh(second(one_body(N, a, f)[0])); return v[:, 0], w
        O, w = ground(phi); e = 2e-3; fix = lambda u: u*np.exp(-1j*np.angle(np.vdot(O, u))); Op, Om = fix(ground(phi+e)[0]), fix(ground(phi-e)[0])
        O1 = (Op-Om)/(2*e); O2 = (Op+Om-2*O)/e**2; q = np.array([[(x in c)-(x % 2) for x in range(N)] for c in conf], float); E = np.cumsum(q, 1); F = E-E.mean(1)[:, None]; W = a*(F**2).sum(1)
        Psi = -L*O2+W*O; Psi = Psi-np.vdot(O, Psi)*O; P = sea(N, a, phi)['P']; NP = second(np.eye(N)-P); ev = NP@Psi   # NP = number of pairs: 1, 2, ... on Psi
        nn = [Psi]; [nn.append(NP@nn[-1]) for _ in range(2)]; two = (nn[2]-nn[1])/2; one = 2*nn[1]-nn[2]
        return L, np.linalg.norm(O1)**2*L, np.linalg.norm(one)**2/L, np.linalg.norm(two)**2/L, np.linalg.norm(Psi-one-two)
    print('Lemma 8 on the many-body sea of small rings: |Psi_1|^2/L, |Psi_2|^2/L against the bounds with the sums of the same ring')
    for N, a, f in ((8, 1., .4), (10, 1., 1.3), (10, .7, 2.0), (10, .5, 1.3)):
        L, s0, p1, p2, rest = many(N, a, f); s = sea(N, a, f); SS = (np.sum(s['S']**2)+s0**2)/L; w = 1/(1+2*a*a); b1 = (.25+math.sqrt(a/32*(1-math.sqrt(2)*a*math.sqrt(w))**2*w))**2
        print(' N %d a %.1f phi %.1f: %.5f <= %.5f   %.5f <= 4 x %.5f   L|Omega1|^2 %.4f  rest %.0e' % (N, a, f, p1, b1, p2, SS, s0, rest)); need('many-body', p1 <= b1 and p2 <= 4*SS and rest < 1e-4)
    print('ALL OK' if ok else 'FAILED')
