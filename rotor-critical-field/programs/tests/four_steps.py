# Fourth set (version 2), floating point: the steps of the proof of Theorem 2.1 and the trial field of Theorem 2.3, each with a control that must fail.  below 150 MB, about 10 seconds
import math, numpy as np
rng = np.random.default_rng(5); I = {2: .642885, 3: .455345}
def laplacian(L, d, A):
    V = L**d; idx = np.arange(V).reshape((L,)*d); D = np.zeros((V, V), complex)
    for mu in range(d):
        x = idx.ravel(); y = np.roll(idx, -1, axis=mu).ravel(); u = np.exp(1j*A[mu].ravel()); np.add.at(D, (x, x), 1); np.add.at(D, (y, y), 1); np.add.at(D, (x, y), -u); np.add.at(D, (y, x), -u.conj())
    return D
def uniform(L, d, k): b = 2*np.pi*k/L**2; g = np.indices((L,)*d); A = np.zeros((d,)+(L,)*d); A[1] = b*g[0]; A[0] = np.where(g[0] == L-1, -b*L*g[1], 0); return A
def eps(L, d): p = 2-2*np.cos(2*np.pi*np.arange(L)/L); return sum(np.meshgrid(*[p]*d, indexing='ij')).ravel()
tr = lambda M: np.sqrt(np.clip(np.linalg.eigvalsh(M), 0, None)).sum()
def switching():   # Tr[P^(1/2) - (P-X)^(1/2)] against the bound with R_L(t)
    out, ctl = [], []
    for L, d in ((4, 3), (6, 3), (10, 2), (16, 2)):
        V = L**d; gam = .1/L**2; e = eps(L, d)+gam; mean = np.mean(e**-.5); K = lambda y: np.mean(e**-.5*(y-e*np.log1p(y/e)))
        for kind in range(6):
            A = uniform(L, d, 1+kind % 2)+(rng.normal(size=(d,)+(L,)*d)*(.1 if kind < 5 else 2) if kind > 2 else 0); D = laplacian(L, d, A); w = np.ones(V) if kind == 0 else rng.random(V)**(1+kind)+.02
            q = np.sqrt(w); W = w/np.linalg.eigvalsh(q[:, None]*np.linalg.inv(D+1e-12*np.eye(V))*q[None]).max()
            for s in (.5, .9, .99): P = D+gam*np.eye(V); out.append((tr(P)-tr(P-s*np.diag(W)))/(.5*s*sum(mean*y+s/(1-s)*K(y) for y in W)))
    for L, d in ((6, 3), (16, 2)):                                             # A = 0, W constant and equal to the lowest value of P: here the second term is needed
        for gam in (.03, .2):
            e = eps(L, d)+gam; mean = np.mean(e**-.5)
            for s in (.5, .9, .99, .999): l = np.mean(e**.5-np.sqrt(e-s*gam)); out.append(l/(.5*s*(mean*gam+s/(1-s)*np.mean(e**-.5*(gam-e*np.log1p(gam/e)))))); ctl.append(l/(.5*s*mean*gam))
    print('SWITCHING cases %d largest left/right %.3f control without the second term %.3f' % (len(out), max(out), max(ctl)))
def mu(B, th): a = np.array([B/4+j*np.pi/2 for j in range(4)]); return 4*(1-np.cos(a)+th*np.sin(a)).min(0)
def plaquettes():
    m = c = 9.
    for L in (4, 6, 9):
        for it in range(60):
            A = uniform(L, 2, rng.integers(-2, 3))+rng.normal(size=(2, L, L))*rng.choice([.05, .4, 2]); D = laplacian(L, 2, A); B = A[0]+np.roll(A[1], -1, 0)-np.roll(A[0], -1, 1)-A[1]; th = rng.choice([.3, .7, .95, .999])
            low = lambda f: np.linalg.eigvalsh(D-np.diag(sum(np.roll(np.roll(f*mu(B, th)/4, i, 0), j, 1) for i in (0, 1) for j in (0, 1)).ravel())).min(); m = min(m, low(1)); c = min(c, low(1.3) if mu(B, th).sum() > 0 else 9)
    print('PLAQUETTES cases 180 smallest eigenvalue %.1e control with 1.3 mu %.3f' % (m, c))
def condition(raised=1.):   # hypothesis of Lemma 10.2 with the true functions R(t) (momentum mesh)
    worst, ok, n = 9., True, 0; ss = 1-np.geomspace(.9, 1e-6, 3000)
    for d in (3, 2):
        N = 60 if d == 3 else 500; p = 2-2*np.cos((np.arange(N)+.5)*np.pi/N); e = sum(np.meshgrid(*[p]*d, indexing='ij')).ravel()
        for u in (.01, 1, 4):
            for lam in (3, 10, 80, 300):
                r = u/2; q = math.sqrt(r); nb = 1-I[d]*q; th = 1-1/(2*lam**2)
                if d == 3: al = math.pi*th*ss**2*q/(32*(1-ss)*lam**2); f = ss*th*nb-12*lam**2*al*np.exp(-1-1/al+1/108)
                else: f = ss*th*nb-math.pi**4*th**2*ss**4*r/(1024*lam**2*(1-ss)**2)
                s, c = ss[f.argmax()], raised*f.max(); n += 1
                for B in np.geomspace(1e-4, 1, 13)*c/lam**2: y = th*B; psi = s*(y*nb-q*s/(1-s)*np.mean(e**-.5*(y-e*np.log1p(y/e)))); worst = min(worst, (psi+lam**2*B*B-c*B)/(c*B))
                Bs = np.concatenate([np.linspace(1/lam**2, 40, 200001), -np.linspace(1e-6, 40, 200001)]); m = mu(Bs, th); ok &= bool((np.where(m < 0, c*m/th, 0)+lam**2*Bs**2-c*Bs >= -1e-12).all())
    print(('CONDITION parameter sets %d smallest relative reserve %.1e all other B %s' if raised == 1 else 'CONDITION_CONTROL sets %d, c larger by 0.2 per cent: %.1e, must be negative; other B %s') % (n, worst, ok))
def trial():
    L = 240; q = 2-2*np.cos(2*np.pi*np.fft.fftfreq(L)); E = q[:, None]+q[None]; out = []
    for lam in (3, 10, 20):
        m2 = 1/lam**2; phi = 2*np.pi*np.fft.ifft2(1/(E+m2)).real; a = np.stack([phi-np.roll(phi, 1, 1), np.roll(phi, 1, 0)-phi]); B = m2*phi; g = phi[0, 0]/2/np.pi; z = math.pi/2*(1-m2*g)
        curl = 4*phi-sum(np.roll(phi, s, x) for s in (1, -1) for x in (0, 1)); err = abs(B+curl-2*np.pi*(np.arange(L*L).reshape(L, L) == 0)).max(); out.append(((1-np.cos(a)).sum()/math.pi+lam**2/2*(B**2).sum()/math.pi, 2*math.pi*g-4/math.pi*(z*z/2-1+math.cos(z)), err))
    print('TRIAL direct sum %s closed form %s error of the field equation %.0e' % (' '.join('%.3f' % x[0] for x in out), ' '.join('%.3f' % x[1] for x in out), max(x[2] for x in out)))
def one_matrix():   # Proposition 2.4: other matrices K with the same W cost at least as much
    L = 8; D = laplacian(L, 2, uniform(L, 2, 1)); l = np.linalg.eigvalsh(D)[0]; W = np.diag(rng.uniform(0, l, L*L)); sq = lambda X: (lambda e, v: (v*np.sqrt(np.maximum(e, 0)))@v.conj().T)(*np.linalg.eigh(X)); a, b = sq(D), sq(D-W); base = np.trace(a-b).real; mn = 9
    for i in range(60): X = rng.normal(size=(64, 64))+1j*rng.normal(size=(64, 64)); e, v = np.linalg.eigh(1j*(X-X.conj().T)*rng.choice([1e-4, 1e-3, 1e-2])); mn = min(mn, np.linalg.svd(a-(v*np.exp(-1j*e))@v.conj().T@b, compute_uv=False).sum()/base)
    print('ONE_MATRIX unitaries 60 smallest cost/standard cost %.3f' % mn)
switching(); plaquettes(); condition(); condition(1.002); trial(); one_matrix(); print('RESULT four_steps done')
