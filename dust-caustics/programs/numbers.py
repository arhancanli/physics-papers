# Floating-point numbers and figures of the paper (numpy, double precision). Nothing here is part of a proof.
# usage: python3 numbers.py main   (about a minute)      python3 numbers.py linB   (about a minute)      last line: RESULT numbers ... OK
import sys, time, numpy as np
def nsh(eps, tau):
    D = (1+eps)**2+tau**2
    return np.array([2*eps*tau/D, -1+eps*(1+eps)/D, 0]), np.array([-2*tau/D, -(1+eps)/D, 0])
ROT = np.array([[0, 2, 0], [-.5, 0, 0], [0, 0, 0]]); I3 = np.eye(3)
def growth(eps, tau, Kx, Kz, cs=None, w=None):          # largest growth rate of the full linear problem; w: other dust velocity
    # cs: isothermal gas with this sound speed; its density perturbation is kept in the pressure and in the continuity equation, drag and driving force use the mean density
    f = 1/tau; u, w0 = nsh(eps, tau); w = w0 if w is None else w; K = np.array([Kx, 0, Kz]); ku, kw = K@u, K@w; n = 8 if cs else 7; A = np.zeros((n, n), complex)
    s0 = 1j*ku if cs is None else 0                      # a common Doppler shift does not change growth rates
    A[0, 0] = -1j*kw+s0; A[0, 1:4] = -1j*K; A[1:4, 1:4] = ROT-(1j*kw+f-s0)*I3; A[1:4, 4:7] = f*I3
    A[4:7, 0] = eps*f*(w-u); A[4:7, 1:4] = eps*f*I3; A[4:7, 4:7] = ROT-(1j*ku+eps*f-s0)*I3
    if cs: A[4:7, 7] = -1j*K*cs**2; A[7, 7] = -1j*ku; A[7, 4:7] = -1j*K
    else: A[4:7] = (I3-np.outer(K, K)/(K@K))@A[4:7]
    return max(np.linalg.eigvals(A).real)
class Wave:                                             # plane waves in dust labels: trigonometric collocation, implicit midpoint rule, regular through J=0
    def __init__(s, eps, tau, Kx, Kz, N):
        s.eps, s.tau, s.N = eps, tau, N; f = s.f = 1/tau; s.k = np.hypot(Kx, Kz); s.nx, s.nz = Kx/s.k, Kz/s.k; (ux, uy, _), (wx, wy, _) = nsh(eps, tau)
        s.b = np.array([0, s.nx*wx, s.nz*wx, wy, s.nz*ux, uy]); s.c0 = s.nx*ux; s.z = 2*np.pi*np.arange(N)/N; h = np.arange(1, N); col = np.r_[0, .5*(-1.)**h/np.tan(h*np.pi/N)]
        s.D = s.k*np.array([[col[(i-j) % N] for j in range(N)] for i in range(N)]); s.ca = -eps*np.full((N, N), 1/N); I = np.eye(N); O = 0*I; nx, nz = s.nx, s.nz
        s.L = np.block([[O, I, O, O, O, O], [O, -f*I+f*s.ca, O, 2*nx*I, O, O], [O, O, -f*I, 2*nz*I, f*I, O], [O, -nx/2*I, -nz/2*I, -f*I, O, f*I]])
        g0 = s.c0-s.b[1]; e = eps*f; qm = 2*nz*(s.b[5]+1); qy = -(nx*s.c0+nz*s.b[4])/2; i = 1j*s.k; s.g0, s.qm, s.qy = g0, qm, qy
        A = np.array([[0, 1, 0, 0, 0, 0], [0, -f, 0, 2*nx, 0, 0], [0, 0, -f, 2*nz, f, 0], [0, -nx/2, -nz/2, -f, 0, f], [i*qm, 0, e, 0, -i*g0-e, 2*nz], [i*qy, 0, 0, e, -nz/2, -i*g0-e]])
        w, V = np.linalg.eig(A); q = np.argmax(w.real); s.mu = w[q]; s.v = V[:, q]/(i*V[0, q])      # x_a = cos z for r=1
    def linear(s, r): return s.fix(r*np.outer(s.v, np.exp(1j*s.z)).real.ravel())
    def fix(s, y):                                      # total momentum set to its equilibrium value (Lemma 3.1)
        x, vn, vm, vy, um, uy = y.reshape(6, s.N).copy(); J = 1+s.D@x; um -= (J*um).mean()+s.eps*vm.mean(); uy -= (J*uy).mean()+s.eps*vy.mean(); return np.concatenate([x, vn, vm, vy, um, uy])
    def Jmin(s, y, m=1000):
        h = np.fft.rfft(y[:s.N])/s.N; j = np.arange(len(h)); w = np.full(len(h), 2.); w[0] = 1; w[-1] = 0; z = 2*np.pi*np.arange(m)/m; return 1+(np.exp(1j*np.outer(z, j))@(1j*s.k*j*h*w)).real.min()
    def run(s, y, dt, tmax):                            # until min J<0; returns time of the caustic and the history (t, min J)
        N = s.N; n4, n6 = 4*N, 6*N; D, ca, e, nx, nz = s.D, s.ca, s.eps*s.f, s.nx, s.nz; Ai = np.linalg.inv(np.eye(n4)/dt-s.L[:, :n4]/2); K = Ai@(-s.L[:, n4:]/2); Kx, Kn, Km, Ky = [K[i*N:(i+1)*N] for i in range(4)]
        DK = D@Kx; cK = ca@Kn; gK = cK-Kn; di = np.arange(N); v = lambda z: z[:, None]; yt = np.zeros(n6); t = 0; H = [(0, s.Jmin(y))]
        while t < tmax-1e-9:
            yn = y+dt*yt
            for _ in range(10):
                m = (y+yn)/2; d = (yn-y)/dt; x, vn, vm, vy, um, uy = m.reshape(6, N); umt, uyt = d.reshape(6, N)[4:]; J = 1+D@x; c = s.c0-s.eps*vn.mean(); g = c-s.b[1]-vn; Um, Uy, Vm, Vy = um+s.b[4], uy+s.b[5], vm+s.b[2], vy+s.b[3]
                Fm, Fy = 2*nz*(Uy+1), -(nx*c+nz*Um)/2; dm, dy = D@um, D@uy; G = np.r_[J*(umt-Fm)+g*dm-e*(Vm-Um), J*(uyt-Fy)+g*dy-e*(Vy-Uy)]; R = d[:n4]-s.L@m
                S = np.vstack([-(v(umt-Fm)*DK+v(dm)*gK-e*Km)/2, -(v(uyt-Fy)*DK+v(dy)*gK+v(J)*nx/2*cK-e*Ky)/2]); gD = v(g)*D/2; S[:N, :N] += gD; S[N:, N:] += gD
                S[di, di] += e/2+J/dt; S[N+di, N+di] += e/2+J/dt; S[di, N+di] -= J*nz; S[N+di, di] += J*nz/4; a = Ai@R; ax, an, am, ay = a.reshape(4, N); Da = D@ax; ga = ca@an-an
                C = np.r_[(umt-Fm)*Da+dm*ga-e*am, (uyt-Fy)*Da+dy*ga+J*nx/2*(ca@an)-e*ay]/2; du = np.linalg.solve(S, G-C); yn = yn-np.r_[a-K@du, du]
                if abs(du).max() < 1e-12: break
            yt = (yn-y)/dt; y = yn; t += dt; H.append((t, s.Jmin(y)))
            if H[-1][1] < 0: break
        h = np.array(H); s.y = y; T = np.nan
        if h[-1, 1] < 0: q = h[-4:]; T = t+min([z.real for z in np.roots(np.polyfit(q[:, 0]-t, q[:, 1], 3)) if abs(z.imag) < 1e-9], key=abs)
        return T, h
    def caustic(s, y, dt, tmax=60): a, h = s.run(y, dt, tmax); b, h = s.run(y, dt/2, tmax); return (4*b-a)/3, h
def series(w, P, N):                                    # coefficients v_{p,j}, j>=0, by products on a grid of N points in zeta
    f, e, nx, nz, k = w.f, w.eps*w.f, w.nx, w.nz, w.k; s, nu = w.mu.real, w.mu.imag; js = np.arange(N//2+1); H = np.zeros((P+1, 6, N//2+1), complex); H[1, :, 1] = w.v/2; c = np.zeros(P+1)
    G = lambda h: np.fft.irfft(h*N, N); xa, gg, Hm, Hy, um, uy = [np.zeros((P+1, N)) for _ in range(6)]
    def put(p):
        h = H[p]; T = p*s+1j*js*nu; o = np.zeros(N//2+1); o[0] = c[p]; xa[p] = G(1j*k*js*h[0]); gg[p] = c[p]-G(h[1]); Hm[p] = G(T*h[4]-2*nz*h[5]); Hy[p] = G(T*h[5]+nz/2*h[4]+nx/2*o); um[p] = G(1j*k*js*h[4]); uy[p] = G(1j*k*js*h[5])
    put(1)
    for p in range(2, P+1):
        n1 = np.fft.rfft(-(xa[1:p]*Hm[p-1:0:-1]+gg[1:p]*um[p-1:0:-1]).sum(0))/N; n2 = np.fft.rfft(-(xa[1:p]*Hy[p-1:0:-1]+gg[1:p]*uy[p-1:0:-1]).sum(0))/N
        for j in range(p % 2, min(p, N//2-1)+1, 2):
            m = p*s+1j*j*nu; i = 1j*j*k; cc = -w.eps if j == 0 else 0
            A = np.array([[m, -1, 0, 0, 0, 0], [0, m+f-f*cc, 0, -2*nx, 0, 0], [0, 0, m+f, -2*nz, -f, 0], [0, nx/2, nz/2, m+f, 0, -f], [-i*w.qm, 0, -e, 0, m+i*w.g0+e, -2*nz], [-i*w.qy, nx/2*cc, 0, -e, nz/2, m+i*w.g0+e]])
            H[p, :, j] = np.linalg.solve(A, [0, 0, 0, 0, n1[j], n2[j]])
        c[p] = -w.eps*H[p, 1, 0].real; put(p)
    return H, c
def profile(w, H, r, z, comp=0, da=1):                  # sum of the series at size r and phases z; default: x_a
    j = np.arange(H.shape[2]); h = (r**np.arange(len(H)))@H[:, comp, :]*np.where(j, 2, 1)*(1j*w.k*j)**da; q = np.nonzero(abs(h) > 1e-18)[0]; return (np.exp(1j*np.outer(z, q))@h[q]).real
def rstar(w, H):
    z = 2*np.pi*np.arange(4000)/4000; a, b = .3, 1.3
    for _ in range(45): m = (a+b)/2; a, b = (m, b) if 1+profile(w, H, m, z).min() > 0 else (a, m)
    return a
def identities(w, H, c):                                # the three identities of Section 6, with central differences; "exact" = order 60, truncated = order 7
    k, nx, nz, f, eps = w.k, w.nx, w.nz, w.f, w.eps; js = np.arange(H.shape[2]); ps = np.arange(61); s, nu = w.mu.real, w.mu.imag; wt = np.where(js, 2, 1); C = H[:61]
    def F(P, a, t, da=0, dt=0):
        r = np.exp(s*ps*t)*(ps <= P); v = np.einsum('p,pcj,pj->c', r, C, (ps[:, None]*s+1j*js*nu)**dt*(1j*k*js)**da*np.exp(1j*js*(k*a+nu*t))*wt).real; cc = (r*(ps*s)**dt*c[:61]).sum() if da == 0 else 0.
        return (v+w.b, cc+w.c0) if da == dt == 0 else (v, cc)
    U = lambda y: y[0][4:]; V = lambda y: y[0][2:4]; Fo = lambda y: np.array([2*nz*(y[0][5]+1), -(nx*y[1]+nz*y[0][4])/2]); g_ = lambda y: y[1]-y[0][1]; S = lambda P, a, t: U(F(P, a, t, 0, 1))-Fo(F(P, a, t)); kap = lambda P, a, t: S(P, a, t)/g_(F(P, a, t))
    h = 1e-4; worst = np.zeros(4); rng = np.random.default_rng(1); dt_ = lambda q, a, t: (q(a, t+h)-q(a, t-h))/(2*h); da_ = lambda q, a, t: (q(a+h/k, t)-q(a-h/k, t))/(2*h/k)
    for _ in range(40):
        a = rng.uniform(0, 2*np.pi/k); t = np.log(rng.uniform(.6, 1.03))/s; y, ya, yt = F(60, a, t), F(60, a, t, 1), F(60, a, t, 0, 1); b, ba, bt = F(7, a, t), F(7, a, t, 1), F(7, a, t, 0, 1); J, Jb = 1+ya[0][0], 1+ba[0][0]; g, gb = g_(y), g_(b)
        worst[0] = max(worst[0], abs(J*U(yt)+g*U(ya)-J*Fo(y)-eps*f*(V(y)-U(y))).max()); Res = Jb*U(bt)+gb*U(ba)-Jb*Fo(b)-eps*f*(V(b)-U(b)); kp = kap(7, a, t); ex = y[0][0]-b[0][0]; ec = y[1]-b[1]
        E = lambda a, t: U(F(60, a, t))-U(F(7, a, t))+kap(7, a, t)*(F(60, a, t)[0][0]-F(7, a, t)[0][0]); K7 = lambda a, t: kap(7, a, t); DE = J*dt_(E, a, t)+g*da_(E, a, t); eU = U(y)-U(b)
        rhs = J*(np.array([2*nz*eU[1], -nz*eU[0]/2-nx*ec/2])+kp*ec+dt_(K7, a, t)*ex)+g*da_(K7, a, t)*ex+eps*f*(V(y)-V(b)-(V(b)-U(b))/gb*(g-gb)+kp*ex-E(a, t))-g/gb*Res; worst[1] = max(worst[1], abs(DE-rhs).max()/abs(DE).max())
        Q = lambda a, t: V(F(60, a, t, 1))+f*(1+F(60, a, t, 1)[0][0])*(U(F(60, a, t))-w.b[4:])/g_(F(60, a, t)); G = ya[0][1]; gt = yt[1]-yt[0][1]; W = V(ya); Uh = U(y)-w.b[4:]
        Qt = np.array([2*nz*W[1], -(nx*G+nz*W[0])/2])-f*W+f/g*(J*Fo(y)+eps*f*(V(y)-U(y)))+f*Uh*(G/g-J*gt/g**2); q = dt_(Q, a, t); worst[2] = max(worst[2], abs(Qt-q).max()/abs(q).max())
        Xi = lambda a, t: U(F(60, a, t, 0, 1)); R = lambda a, t: (1+F(60, a, t, 1)[0][0])*Fo(F(60, a, t))+eps*f*(V(F(60, a, t))-U(F(60, a, t))); DX = J*dt_(Xi, a, t)+g*da_(Xi, a, t); worst[3] = max(worst[3], abs(DX-(dt_(R, a, t)-G*Xi(a, t)-gt*(R(a, t)-J*Xi(a, t))/g)).max()/abs(DX).max())
    return worst
def main():
    A, B = (3, .1, 30, 30), (.2, .1, 6, 6); ok = True; p = lambda *a: print(*a, flush=True)
    for n, q in (('linA', A), ('linB', B)): p('LINEAR %s incompressible %.7f isothermal cs=20 %.7f' % (n, growth(*q), growth(*q, cs=20.)))
    ok &= '%.7f %.7f' % (growth(*A, cs=20.), growth(*B, cs=20.)) == '0.4190204 0.0154764'   # the published digits
    for e, t in ((3, .1), (.2, .1), (1, 1)):            # Theorem 1: slope of the growth rate at small K_x for very large K_z
        th = e**2*t**2/((1+e)*(1+t**2)*((1+e)**2+t**2)); num = [growth(e, t, K, 1e6)/K for K in (2e-3, 1e-3)]; p('SLOPE eps=%g tau=%g formula %.6e numerical %.6e' % (e, t, th, 2*num[1]-num[0])); ok &= abs(2*num[1]-num[0]-th) < 1e-3*th
    w = Wave(*A, 64); H, c = series(w, 150, 340); rs = [rstar(w, H[:P+1]) for P in (60, 100, 150)]; r = rs[-1]; s = w.mu.real; p('SERIES linA sigma=%.9f nu=%.9f r*: P=60 %.6f P=100 %.6f P=150 %.6f' % (s, w.mu.imag, *rs)); ok &= 1.0490 < r < 1.0492
    for r0, dt in ((.1, .02), (.6, .004)):
        y = np.array([profile(w, H, r0, w.z, q, 0) for q in range(6)]).ravel(); T, h = w.caustic(y, dt); p('FROM-WAVE start r=%g caustic at r=%.6f' % (r0, r0*np.exp(s*T))); ok &= abs(r0*np.exp(s*T)-r) < 1e-4
    w2 = Wave(*A, 48)
    for d in (.01, .003): T, h = w2.caustic(w2.linear(d), .02); p('FROM-LINEAR amplitude d=%g T*=%.4f ln(r*/d)/sigma=%.4f difference %.4f' % (d, T, np.log(r/d)/s, T-np.log(r/d)/s))
    rng = np.random.default_rng(5); T_ = []
    for q in range(3): y = np.concatenate([.02/w.k*sum(rng.normal()*np.cos(j*w.z+rng.uniform(0, 6.3))/j**2 for j in (1, 2, 3)) for a in range(6)]); T_.append(w.caustic(w.fix(y), .02, 40)[0])
    p('RANDOM plane-wave data of size 0.02: caustics at t=', ' '.join('%.2f' % t for t in T_)); ok &= not np.isnan(T_).any()
    p('HARMONICS growth rates of k,2k,3k,4k: %s' % ' '.join('%.3f' % growth(3, .1, 30*j, 30*j) for j in (1, 2, 3, 4)))
    f, nx, nz = w.f, w.nx, w.nz; M = np.array([[0, 1, 0, 0], [0, -f, 0, 2*nx], [0, 0, -f, 2*nz], [0, -nx/2, -nz/2, -f]], complex); ev, Q = np.linalg.eig(M); co = np.linalg.solve(Q, w.v[:4]); g = max(abs((Q@(co*np.exp(ev*t)))[0]/w.v[0]) for t in np.linspace(0, 20, 8001))
    p('FROZEN gas fixed at the equilibrium: largest displacement gradient %.4f r, caustic only for r>%.4f; velocity gradient over f: %.3f r' % (g, 1/g, abs(w.mu)/f))
    z = 2*np.pi*np.arange(400000)/400000; J = 1+profile(w, H, r, z); i = J.argmin(); p('SHEET mass fraction denser than A times the mean at the caustic:', ' '.join('A=%g:%.3f' % (a, (J < 1/a).mean()) for a in (2, 10, 100, 1000)), 'min J=%.1e  J_t=%.4f so max rho/mean ~ %.2f/(T*-t)' % (J[i], profile(w, H, r, z[i:i+1], 1)[0], -1/profile(w, H, r, z[i:i+1], 1)[0]))
    p('TIME ln(1.0492/0.001)/sigma=%.4f = %.3f orbits' % (np.log(1049.2)/s, np.log(1049.2)/s/2/np.pi)); p('GAP smallest g over g0 for r<=r*: %.3f' % (min((w.g0+c@q**np.arange(151)-profile(w, H, q, z[::400], 1, 0)).min() for q in np.linspace(.05, r, 40))/w.g0))
    zc = z[i]                                           # figures; z=0 is the phase of the density maximum
    for q in (.3, .7, .95, 1.04):                       # rho/eps against the phase k.x
        a = np.linspace(-np.pi, np.pi, 4001); X = a+w.k*(profile(w, H, q, zc+a, 0, 0)-profile(w, H, q, np.array([zc]), 0, 0)); Y = 1/(1+profile(w, H, q, zc+a)); X = X-X[Y.argmax()]; pts = [(X[0], Y[0])]
        for x, y in zip(X, Y):
            if abs(x-pts[-1][0]) > .25 or (abs(np.log(y/pts[-1][1])) > .12 and abs(x-pts[-1][0]) > .004): pts.append((x, y))
        if q == 1.04: pts = sorted(pts+[(X[Y.argmax()], Y.max())])
        p('PROFILE r=%g' % q, ' '.join('(%.3f,%.3f)' % t for t in pts), 'max %.1f' % Y.max())
    for q in (.3, .7, r): a = np.linspace(-np.pi, np.pi, 41); p('JACOBIAN r=%.3f' % q, ' '.join('(%.3f,%.3f)' % (x, abs(y)) for x, y in zip(a, 1+profile(w, H, q, zc+a))))
    t0 = np.log(r/.02)/s; q = np.r_[np.linspace(0, .9, 19), .93, .95, .965, .975, .983, .989, .993, .996, .998]*t0; p('CURVE T*=%.4f' % t0, ' '.join('(%.3f,%.4f)' % (t, 1/(1+profile(w, H, .02*np.exp(s*t), z[::50]).min())-1) for t in q))
    x = [growth(3, .1, K*n1, K*n3, w=nsh(3, .1)[1]+np.array([0, 0, .02])) for K in (1e2, 1e4, 1e6, 1e8, 1e10) for d in [nsh(3, .1)[1]-nsh(3, .1)[0]+np.array([0, 0, .02])] for n1, n3 in [(-d[2]/np.hypot(d[0], d[2]), d[0]/np.hypot(d[0], d[2]))]]
    p('ILLPOSED growth for |k|=1e2,1e4,1e6,1e8,1e10: %s exponent %.3f' % (' '.join('%.2f' % v for v in x), np.log(x[4]/x[3])/np.log(100)))
    h = 30; n = 2**-.5; root = max(np.roots([1, 10, 1, 10*n*n, 2j*n**3*h]), key=lambda v: v.real); p('LIMIT root of the quartic, tau=0.1, h=30, 45 degrees: %.5f' % root.real)
    for e in (10, 100, 1000): q = Wave(e, .1, h*e*n, h*e*n, 64); K, _ = series(q, 100, 220); p('LIMIT eps=%d sigma=%.4f r*=%.5f' % (e, q.mu.real, rstar(q, K)))
    d = identities(w, H, c); p('IDENTITIES gas equations %.1e; relative defects of the identities for DE %.1e, for Q_t %.1e, for D Xi %.1e' % tuple(d)); ok &= max(d[1:]) < 1e-5 and d[0] < 1e-8
    return ok
def linB():
    out = {}
    for N in (192, 256): w = Wave(.2, .1, 6, 6, N); T, h = w.run(w.linear(.2), .1, 190); out[N] = h; hh = abs(np.fft.rfft(w.y.reshape(6, N), axis=1)); print('LINB N=%d no caustic up to t=%.0f, spectral tail %.0e:' % (N, h[-1, 0], (hh[:, -6:].max(1)/hh.max(1)).max()), ' '.join('(%.0f,%.3f)' % (t, 1/j) for t, j in h[::50]), ' t=184: %.3f' % (1/h[1840, 1]), flush=True)
    w = Wave(.2, .1, 6, 6, 64); T, h = w.run(w.linear(.2), .1, 260); print('LINB-COARSE N=64 false caustic at t=%.0f' % T)
    m = min(len(h) for h in out.values()); d = max(abs(1/out[192][i, 1]-1/out[256][i, 1]) for i in range(min(m, 1841))); print('LINB largest difference between N=192 and N=256 up to t=184: %.1e' % d); return d < .05 and out[256][-1, 1] > 0
if __name__ == '__main__':
    t0 = time.time(); what = sys.argv[1]; good = {'main': main, 'linB': linB}[what](); print('RESULT numbers', what, 'OK' if good else 'FAIL', file=sys.stdout); print('time %.0f s' % (time.time()-t0), file=sys.stderr); sys.exit(not good)
