"""Second program, part 2 (floating point only, no part of the proof): approximate spiral u0 for r<RS and its derivative u1 in omega, both in element coefficients.
usage: s3_solve.py SER.npz SP1.npz OUT.npz [MU=112] [MN=16]"""
import sys, numpy as np, resource, time
from scipy.linalg import lapack
from fem2 import *
ser = np.load(sys.argv[1]); st = np.load(sys.argv[2]); MU = int(sys.argv[4]) if len(sys.argv) > 4 else 112; MN = int(sys.argv[5]) if len(sys.argv) > 5 else 16
om = float(ser["omega"]); RS = 60.; NS = int(ser["N"]); J = int(ser["J"]); nodes = np.r_[1, 1.25, 1.5, 1.75, np.arange(2, 10, .5), np.arange(10, RS+.5, 1.)]
nc = len(nodes)-1; nb = 10; nt = nb+2; ng = 26; DD = 44; NTH = 512
ag = gauge(nodes, ser["a"][:, 0]); x, w = np.polynomial.legendre.leggauss(ng); T0, T1, T2 = tables(x, nb); TS = test(x, nt)
m = np.arange(-MU, MU+1); nm = len(m); km = 1/(1-1j*om*m); eta = np.diff(nodes)/2; phi = np.r_[0, np.cumsum(eta*(ag[1:]+ag[:-1]))]
# disc
sg, wg = np.polynomial.legendre.leggauss(60); sg = (sg+1)/2; wg = wg/4; nj = np.maximum((DD-np.abs(m))//2+1, 0); NJ = nj.max()
Zv = np.zeros((nm, NJ, len(sg))); Zl = Zv*0; Ze = np.zeros((nm, NJ, 2))
for i, mm in enumerate(m):
    if nj[i]: Zv[i, :nj[i]], Zl[i, :nj[i]], _ = zern(mm, nj[i], sg); a_, _, c_ = zern(mm, nj[i], np.ones(1)); Ze[i, :nj[i], 0] = a_[:, 0]; Ze[i, :nj[i], 1] = c_[:, 0]
def boundary(l=0):                                        # coefficient of e^l of U and U_r at r=RS (modes in psi)
    U = sum(ser["Q"][j, l]*RS**-j for j in range(J+1)); i = 1j*np.arange(-NS, NS+1)
    Ur = sum(-j*ser["Q"][j, l]*RS**(-j-1) for j in range(J+1)) + sum(ser["a"][p, l-t]*RS**-p*i*sum(ser["Q"][j, t]*RS**-j for j in range(J+1)) for t in range(l+1) for p in range(J+1))
    return U[NS-MU:NS+MU+1], Ur[NS-MU:NS+MU+1]
# coefficients: d (nm,NJ) disc, y (nc+1,2,nm) values and TRUE radial derivatives in gauge coordinates (d/dr at fixed psi), b (nc,nb,nm)
class X:
    def __init__(s, d, y, b, s_=0.): s.d, s.y, s.b, s.s = d, y, b, s_
    def add(s, o, t=1.): return X(s.d+t*o.d, s.y+t*o.y, s.b+t*o.b, s.s+t*o.s)
def link(d): v = np.einsum("mjk,mj->km", Ze, d); return np.array([v[0], v[1]])          # a(1)=0
def cell(c, j):
    e = eta[j]; C = np.concatenate([c.y[j]*np.array([[1], [e]]), c.b[j], c.y[j+1]*np.array([[1], [e]])]); return T0@C, T1@C/e, T2@C/e**2
def coefs(j):
    r = (nodes[j]+nodes[j+1])/2+eta[j]*x; a = (ag[j]+ag[j+1])/2+(ag[j+1]-ag[j])/2*x; ap = (ag[j+1]-ag[j])/(2*eta[j]); im = 1j*m[None]
    r = r[:, None]; a = a[:, None]; return r, 2*im*a+1/r, im*ap+(im*a)**2+im*a/r+(im/r)**2+om*im
def th(c): k = np.zeros((len(c), NTH), complex); k[:, m % NTH] = c; return np.fft.ifft(k, axis=1)*NTH
def ht(f): return (np.fft.fft(f, axis=1)/NTH)[:, m % NTH]
def lin_lap(c):                                           # linear part and values, list over disc and cells
    out = [((np.einsum("mjs,mj->sm", Zl, c.d)+1j*om*m*np.einsum("mjs,mj->sm", Zv, c.d)), np.einsum("mjs,mj->sm", Zv, c.d))]
    for j in range(nc):
        z, z1, z2 = cell(c, j); r, c1, c0 = coefs(j); out.append((z2+c1*z1+c0*z, z))
    return out
def proj(l):                                              # test: disc functions j<nj-1, cells nt polynomials (norm L2 of r dr on the disc, of dr on cells)
    d = np.einsum("mjs,s,sm->mj", Zv, wg, l[0])
    for i in range(nm): d[i, max(nj[i]-1, 0):] = 0
    return [d]+[np.sqrt(eta[j])*(TS*w)@l[j+1] for j in range(nc)]
def F(c, g0): 
    o = []
    for i, (l, z) in enumerate(lin_lap(c)):
        u, v = th(z).real, th(z*km).real; h = l+ht(fall(u, v)[0])
        if i == 0: h = h-c.s*np.einsum("mjs,mj->sm", Zv, g0)
        o.append(h)
    return o
def pots(c): return [fall(th(z).real, th(z*km).real)[1:] for _, z in lin_lap(c)]
def DFz(c, pq, g0):
    o = []
    for i, (l, z) in enumerate(lin_lap(c)):
        h = l+ht(pq[i][0]*th(z)+pq[i][1]*th(z*km)); o.append(h-c.s*np.einsum("mjs,mj->sm", Zv, g0) if i == 0 else h)
    return o
sig = 5.42
class Pre:                                                # block elimination: |m|<=MN coupled, the others with the constant potential -sig; value 0 at RS, one derivative condition
    def __init__(s, pq, g0, dvec):
        lo = np.abs(m) <= MN; s.lo = np.flatnonzero(lo); s.hi = np.flatnonzero(~lo); Ls = len(s.lo); s.L = Ls; s.f = []; ml = m[s.lo]; idx = (ml[:, None]-ml[None, :])
        fo = lambda f: np.fft.fft(f, axis=1)/NTH
        p, q = fo(pq[0][0]), fo(pq[0][1]); off = np.r_[0, np.cumsum(nj[s.lo])]; s.off = off; n0 = off[-1]; A = np.zeros((n0-Ls, n0+1), complex); ro = np.r_[0, np.cumsum(nj[s.lo]-1)]; s.ro = ro
        for a, i in enumerate(s.lo):
            tw = Zv[i, :nj[i]-1]*wg
            for c, k in enumerate(s.lo):
                pot = p[:, idx[a, c] % NTH]+q[:, idx[a, c] % NTH]*km[k]; A[ro[a]:ro[a+1], off[c]:off[c+1]] = (tw*pot)@Zv[k, :nj[k]].T
            A[ro[a]:ro[a+1], off[a]:off[a+1]] += tw@(Zl[i, :nj[i]]+1j*om*m[i]*Zv[i, :nj[i]]).T; A[ro[a]:ro[a+1], n0] = -g0[i, :nj[i]-1]
        E = np.zeros((2*Ls, n0+1), complex)
        for a, i in enumerate(s.lo): E[a, off[a]:off[a+1]] = Ze[i, :nj[i], 0]; E[Ls+a, off[a]:off[a+1]] = Ze[i, :nj[i], 1]
        # unknowns (disc dofs | y0, s): rows A, y0-E d=0
        A1 = np.r_[A[:, :n0], -E[:, :n0]]; A2 = np.zeros((A1.shape[0], 2*Ls+1), complex); A2[:n0-Ls, -1] = A[:, n0]; A2[n0-Ls:, :2*Ls] = np.eye(2*Ls); C = s.elim(A1, A2)
        for j in range(nc):
            p, q = fo(pq[j+1][0]), fo(pq[j+1][1]); r, c1, c0 = coefs(j); e = eta[j]; sc = np.r_[1, e, np.ones(nb), 1, e]; t = np.sqrt(e)*TS*w
            G = np.zeros((nt, Ls, nb+4, Ls), complex)
            for a in range(Ls):
                for c in range(Ls): G[:, a, :, c] = (t*(p[:, idx[a, c] % NTH]+q[:, idx[a, c] % NTH]*km[s.lo[c]]))@T0
                i = s.lo[a]; G[:, a, :, a] += t@(T2/e**2+c1[:, i:i+1]*T1/e+c0[:, i:i+1]*T0)
            G = (G*sc[None, None, :, None]).reshape(nt*Ls, (nb+4)*Ls)
            A1 = np.zeros(((nt+1)*Ls, (nb+2)*Ls), complex); A2 = np.zeros(((nt+1)*Ls, 2*Ls+1), complex)
            A1[:Ls, :2*Ls] = 1e3*C[:, :2*Ls]; A2[:Ls, -1] = 1e3*C[:, -1]; A1[Ls:] = G[:, :(nb+2)*Ls]; A2[Ls:, :2*Ls] = G[:, (nb+2)*Ls:]; C = s.elim(A1, A2)
        last = np.zeros((2*Ls+1, 2*Ls+1), complex); last[:Ls] = C; last[Ls:2*Ls, :Ls] = np.eye(Ls); last[-1, Ls:2*Ls] = np.conj(dvec[s.lo]); s.last = np.linalg.inv(last)
        # high modes, batched
        H = len(s.hi); s.fh = []; nz = nj[s.hi] > 0; C = np.zeros((H, 1, 2), complex); s.dh = [None]*H
        for a, i in enumerate(s.hi):
            if nj[i] == 0: C[a, 0] = [1, 0]; continue    # value 0 at r=1
            n = nj[i]; tw = Zv[i, :n-1]*wg; M = tw@(Zl[i, :n]+(1j*om*m[i]-sig)*Zv[i, :n]).T; A = np.r_[M, -Ze[i, :n].T]; B = np.zeros((n+1, 2), complex); B[n-1:] = np.eye(2)
            q_, r_ = np.linalg.qr(A, mode="complete"); QB = q_.conj().T@B; s.dh[a] = (q_, r_[:n], QB[:n]); C[a, 0] = QB[n]
        for j in range(nc):
            r, c1, c0 = coefs(j); e = eta[j]; sc = np.r_[1, e, np.ones(nb), 1, e]; t = np.sqrt(e)*TS*w
            G = (np.einsum("ng,gb->nb", t, T2/e**2)[None]+np.einsum("ng,ga,gb->anb", t, c1[:, s.hi], T1/e)+np.einsum("ng,ga,gb->anb", t, c0[:, s.hi]-sig, T0))*sc
            A = np.zeros((H, nt+1, nb+2), complex); A[:, :1, :2] = C; A[:, 1:] = G[:, :, :nb+2]; B = np.zeros((H, nt+1, 2), complex); B[:, 1:] = G[:, :, nb+2:]
            q_, r_ = np.linalg.qr(A, mode="complete"); QB = np.conj(np.swapaxes(q_, 1, 2))@B; C = QB[:, -1:]; s.fh.append((q_.astype(np.complex64), r_[:, :-1].astype(np.complex64), QB[:, :-1].astype(np.complex64)))
        s.Ch = C
    def elim(s, A1, A2):
        lu, pv, info = lapack.zgetrf(A1); assert info == 0; n = A1.shape[1]; B = A2.copy()
        for i, k in enumerate(pv): 
            if k != i: B[[i, k]] = B[[k, i]]
        top = lapack.ztrtrs(lu[:n], B[:n], lower=1, unitdiag=1)[0]; C = B[n:]-lu[n:]@top; q_, r_ = np.linalg.qr(C.conj().T); nn = np.linalg.inv(r_.conj().T); s.f.append((lu.astype(np.complex64), pv, top.astype(np.complex64), nn)); return q_.conj().T
    def solve(s, g, bcd=0.):
        Ls = s.L; nm_ = nm; d = np.zeros((nm, NJ), complex); y = np.zeros((nc+1, 2, nm), complex); b = np.zeros((nc, nb, nm), complex); st_ = []
        rhs = np.concatenate([g[0][i, :nj[i]-1] for i in s.lo]+[np.zeros(2*Ls)]); c = None
        for k, (lu, pv, top, nn) in enumerate(s.f):
            v = rhs.astype(complex); n = lu.shape[1]
            for i, p in enumerate(pv):
                if p != i: v[i], v[p] = v[p], v[i]
            t = lapack.ctrtrs(lu[:n], v[:n].astype(np.complex64), lower=1, unitdiag=1)[0].ravel(); c = nn@(v[n:]-lu[n:]@t); st_.append(t)
            if k < nc: rhs = np.r_[1e3*c, g[k+1][:, s.lo].ravel()]
        z = s.last@np.r_[c, np.zeros(Ls), bcd]; ss = z[-1]; Y = z
        for k in range(nc, -1, -1):
            lu, pv, top, nn = s.f[k]; n = lu.shape[1]; v = lapack.ctrtrs(lu[:n], (st_[k]-top@Y).astype(np.complex64), lower=0)[0].ravel()
            if k > 0: y[k][:, s.lo] = Y[:2*Ls].reshape(2, Ls); b[k-1][:, s.lo] = v[2*Ls:].reshape(nb, Ls); Y = np.r_[v[:2*Ls], ss]
            else:
                y[0][:, s.lo] = Y[:2*Ls].reshape(2, Ls)
                for a, i in enumerate(s.lo): d[i, :nj[i]] = v[s.off[a]:s.off[a+1]]
        H = len(s.hi); c = np.zeros((H, 1), complex); t0 = [None]*H; ts = []
        for a, i in enumerate(s.hi):
            if nj[i]: q_, r_, QB = s.dh[a]; n = nj[i]; v = q_.conj().T@np.r_[g[0][i, :n-1], 0, 0]; t0[a] = v[:n]; c[a, 0] = v[n]
        for j in range(nc):
            q_, r_, QB = s.fh[j]; v = np.einsum("ank,an->ak", np.conj(q_), np.concatenate([c, g[j+1][:, s.hi].T], 1)); ts.append(v[:, :-1]); c = v[:, -1:]
        yh = np.zeros((H, 2), complex); yh[:, 1] = c[:, 0]/s.Ch[:, 0, 1]
        for j in range(nc-1, -1, -1):
            q_, r_, QB = s.fh[j]; y[j+1][:, s.hi] = yh.T; v = np.linalg.solve(r_, (ts[j]-np.einsum("abc,ac->ab", QB, yh))[..., None])[..., 0]; b[j][:, s.hi] = v[:, 2:].T; yh = v[:, :2]
        y[0][:, s.hi] = yh.T
        for a, i in enumerate(s.hi):
            if nj[i]: q_, r_, QB = s.dh[a]; d[i, :nj[i]] = np.linalg.solve(r_, t0[a]-QB@yh[a])
        y[0] = link(d); return X(d, y, b, ss)                 # y0 belongs to the disc data exactly
ip = lambda a, b: sum(np.vdot(u, v) for u, v in zip(a, b))
def gmres(op, pre, g, tol, nmax):
    be = np.sqrt(ip(g, g).real); Vs = [[u/be for u in g]]; Zs = []; H = np.zeros((nmax+1, nmax), complex)
    for k in range(nmax):
        z = pre(Vs[k]); Zs.append(z); v = op(z)
        for i in range(k+1): H[i, k] = ip(Vs[i], v); v = [a-H[i, k]*c for a, c in zip(v, Vs[i])]
        H[k+1, k] = np.sqrt(ip(v, v).real); Vs.append([a/H[k+1, k] for a in v]); e = np.zeros(k+2, complex); e[0] = be
        yy, res, *_ = np.linalg.lstsq(H[:k+2, :k+1], e, rcond=None); rn = np.linalg.norm(H[:k+2, :k+1]@yy-e)/be
        if rn < tol: break
    s = Zs[0].add(Zs[0], yy[0]-1)
    for i in range(1, len(yy)): s = s.add(Zs[i], yy[i])
    return s, rn, k+1
def sym(c):                                               # real functions
    f = lambda a, ax: .5*(a+np.conj(np.flip(a, ax))); return X(f(c.d, 0), f(c.y, 2), f(c.b, 2), float(np.real(c.s)))
mem = lambda: resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform == "darwin" else 2**10)
if __name__ == "__main__":
    t0 = time.time()
    # start: spline of the given polar data for r<15, series beyond; rotation fitted at r=15
    from scipy.interpolate import CubicSpline
    Us = st["U"]; hr = float(st["h"]); rr = (np.arange(len(Us))+.5)*hr; cs = np.fft.fft(Us, axis=1)/Us.shape[1]; K0 = Us.shape[1]//2-1; mk = np.arange(-K0, K0+1); cs = cs[:, mk % Us.shape[1]]
    ks, bs = float(st["k"]), float(st["be"]); cs = cs*np.exp(1j*mk*(ks*(np.sqrt(rr**2+2.25)-1.5)+bs*.5*np.log(1+rr**2/2.25))[:, None])       # the start data are stored in sheared coordinates
    par = (-1.)**np.abs(mk); rr2 = np.r_[-rr[:6][::-1], rr]; cs2 = np.r_[(cs[:6]*par)[::-1], cs]; spl = CubicSpline(rr2, cs2, axis=0)
    pf = lambda r: np.interp(r, nodes, phi) if np.ndim(r) == 0 else np.array([pf(z) for z in r])
    def phig(r): j = np.clip(np.searchsorted(nodes, r)-1, 0, nc-1); t = r-nodes[j]; return phi[j]+ag[j]*t+(ag[j+1]-ag[j])/(4*eta[j])*t**2
    Sg = lambda r: sum(ser["Q"][j, 0]*r**-j for j in range(9))[NS-K0:NS+K0+1]; v = spl(15.); ref = Sg(15.)*np.exp(1j*mk*phig(15.)); al = np.linspace(0, 2*np.pi, 4001)
    al = al[np.argmin([np.abs(v*np.exp(1j*mk*q)-ref).sum() for q in al])]
    for _ in range(20): al -= np.real(np.vdot(1j*mk*v*np.exp(1j*mk*al), v*np.exp(1j*mk*al)-ref))/np.sum(np.abs(mk*v)**2)
    print("start: rotation %.6f mismatch at r=15 %.2e" % (al, np.abs(v*np.exp(1j*mk*al)-ref).sum()))
    def uinit(r, d=0):
        if r < 15: e = np.exp(1j*mk*(al-phig(r))); j = np.clip(np.searchsorted(nodes, r)-1, 0, nc-1); a = ag[j]+(ag[j+1]-ag[j])*(r-nodes[j])/(2*eta[j]); return e*spl(r) if d == 0 else e*(spl(r, 1)-1j*mk*a*spl(r))
        return Sg(r) if d == 0 else (Sg(r+1e-3)-Sg(r-1e-3))/2e-3
    c = X(np.zeros((nm, NJ), complex), np.zeros((nc+1, 2, nm), complex), np.zeros((nc, nb, nm), complex)); sl = slice(MU-K0, MU+K0+1)
    for i, mm in enumerate(m):
        if abs(mm) <= K0 and nj[i]:
            n = min(nj[i], 8); val = np.array([spl(np.sqrt(q))[mm+K0]*np.exp(1j*mm*al) for q in sg]); c.d[i, :n] = (Zv[i, :n]*wg)@val
    for j in range(nc+1): c.y[j, 0, sl] = uinit(nodes[j]); c.y[j, 1, sl] = uinit(nodes[j], 1)
    c.y[0] = link(c.d)
    for j in range(nc):
        r = (nodes[j]+nodes[j+1])/2+eta[j]*x; vv = np.array([uinit(q) for q in r]); z, _, _ = cell(c, j); c.b[j][:, sl] = np.linalg.lstsq(T0[:, 2:nb+2], vv-z[:, sl], rcond=None)[0]
    def setbc(c, l=0): v, d = boundary(l); c.y[-1, 0] = v; return d-1j*m*ag[-1]*v
    dt = setbc(c); dvec = 1j*m*boundary(0)[0]*np.where(np.abs(m) <= MN, 1, 0); dvec = dvec/np.linalg.norm(dvec)
    g0 = np.zeros((nm, NJ), complex); g0[MU, 0] = 1
    pq = pots(c); pre = Pre(pq, g0, dvec); print("preconditioner %.0f s %.0f MB" % (time.time()-t0, mem()), flush=True)
    # choice of g0: pairing of Zernike functions up to degree 6 with the adjoint null vector
    g0b = g0*0; zr = [np.zeros((nm, NJ), complex)]+[np.zeros((nt, nm), complex) for _ in range(nc)]
    for i, mm in enumerate(m):
        for k in range(4):
            if abs(mm)+2*k <= 6: zr[0][:] = 0; zr[0][i, k] = 1; s = pre.solve(zr).s; g0b[i, k] = np.conj(s)
    g0 = g0b/np.linalg.norm(g0b); g0 = .5*(g0+np.conj(g0[::-1])); g0 /= np.linalg.norm(g0); print("g0: best over constant %.2f; |m|<=3 weights" % (np.linalg.norm(g0b)/abs(g0b[MU, 0])), np.abs(g0[MU:MU+4, 0]).round(3), flush=True)
    for it in range(9):
        c.y[0] = link(c.d); g = F(c, g0); G = proj(g); n1 = np.sqrt(sum((np.abs(h)**2*(w*eta[j-1])[:, None]).sum() if j else (np.abs(h)**2*wg[:, None]).sum() for j, h in enumerate(g))); n2 = np.sqrt(ip(G, G).real)
        dm = np.vdot(dvec, dt-c.y[-1, 1]); print("step %d |F| %.3e projected %.3e  s=%.4e  derivative mismatch at RS %.2e (%.0f s, %.0f MB)" % (it, n1, n2, np.real(c.s), np.abs(dt-c.y[-1, 1]).max(), time.time()-t0, mem()), flush=True)
        if (n2 < 4e-13 and it > 2) or it == 5: break
        pq = pots(c)
        if it in (1, 2): pre = Pre(pq, g0, dvec)
        z0 = pre.solve([h*0 for h in G], dm); R = proj(DFz(z0, pq, g0)); rhs = [-a-b_ for a, b_ in zip(G, R)]
        dz, rn, kk = gmres(lambda z: proj(DFz(z, pq, g0)), pre.solve, rhs, 1e-5, 14); c = sym(c.add(z0).add(dz)); print("   gmres %d reduction %.1e" % (kk, rn), flush=True)
    c.y[-1, 1] = dt; c.y[0] = link(c.d); g = F(c, g0); print("with the exact slope at RS: last cell |F| %.2e, others max %.2e" % (np.sqrt((np.abs(g[-1])**2*(w*eta[-1])[:, None]).sum()), max(np.sqrt((np.abs(h)**2*(w*eta[j])[:, None]).sum()) for j, h in enumerate(g[1:-1]))))
    # derivative in omega
    pq = pots(c); u1 = X(c.d*0, c.y*0, c.b*0); dt1 = setbc(u1, 1); dk = 1j*m*km**2; o = []
    for i, (l, z) in enumerate(lin_lap(c)): o.append(1j*m*z+ht(pq[i][1]*th(dk*z).real))
    for it in range(4):
        R = proj([a+b_ for a, b_ in zip(o, DFz(u1, pq, g0))]); print("u1: residual %.2e  s1=%.6f" % (np.sqrt(ip(R, R).real), np.real(u1.s)), flush=True)
        z0 = pre.solve([h*0 for h in R], np.vdot(dvec, dt1-u1.y[-1, 1])); R = [-a-b_ for a, b_ in zip(R, proj(DFz(z0, pq, g0)))]
        dz, rn, kk = gmres(lambda z: proj(DFz(z, pq, g0)), pre.solve, R, 1e-4, 12); u1 = sym(u1.add(z0).add(dz))
    u1.y[-1, 1] = dt1; u1.y[0] = link(u1.d)
    np.savez(sys.argv[3], nodes=nodes, ag=ag, m=m, d=c.d, y=c.y, b=c.b, s=c.s, d1=u1.d, y1=u1.y, b1=u1.b, s1=u1.s, g0=g0, nj=nj, omega=om)
    print("RESULT solve: omega %.13f s=%.3e s1=%.6f  zero of s at %.13f  (%.0f s, %.0f MB)" % (om, c.s, u1.s, om-c.s/u1.s, time.time()-t0, mem()))
