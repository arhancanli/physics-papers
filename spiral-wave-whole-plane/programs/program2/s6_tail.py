"""Second program, part 5: tail inverse for r>RA, all bounds with rounding errors (balls.py). Bordered Bloch matrix (invertible on the closed strip -KA<=Re mu<=0, also at mu=0).
Lz=[D^2+D/r+d^2/r^2+omega d+f_u(U)+f_v(U)K]z, D=d_r+a(r)d, d=d_psi. For |m|<=M: Bh(mu)=Bh+2k mu d+mu^2, Bh n=0, e Bh=0, e(2k n')=1 (exact for the matrix Bh defined below). m_s=1/(1-mu^2).
R g = w-n(eta+alpha e.n+mu m_s e.g), [[Bh(mu),b],[h*,0]](w,alpha)=(g,0), b=2k n'+mu n, eta=e(2k d+mu)w; then Bh(mu)R=1-m_s b e. Phi=d_psi U, phi'=m_s*(e.g), phi=-int_r^oo phi'.
Error symbol sum_j r^-j T_j(mu). sup on the lines Re mu=-KA, 0: between two nodes at distance delta the norm is at most the larger of the two values plus (delta^2/8) sup|T''|;
T'' by Cauchy on discs of radius rho where the bordered matrix is invertible: (delta^2/4) S/(rho-delta/2)^2, S a bound on the disc.
usage: s6_tail.py SER.npz OUT.npz M [omega | few]   (omega: control, must FAIL; few: only every 64th stretch of each line, for tests, never PASS)"""
import sys, time, numpy as np
from fem2 import AF, BF, EF
from weight import KA
from balls import *
def setup(serfile, M, ctl=""):
    G = {}; ser = np.load(serfile); om = float(ser["omega"])*(1.02 if ctl == "omega" else 1); N, J = int(ser["N"]), int(ser["J"]); LP = 60; Mo = M+LP; mq = np.arange(-N, N+1); nn = 2*J+3
    a = np.r_[ser["a"][:, 0], np.zeros(nn+3-J)]; da = np.r_[ser["ra"], np.zeros(nn+3-J)]+2*U*np.abs(a); k = a[0]; dk = da[0]
    Q = [Seq(ser["Q"][j, 0], ser["r0"][j]*UP+4*U*np.abs(ser["Q"][j, 0]).sum()).sym() for j in range(J+1)]; r1, r2 = ser["r1"], ser["r2"]
    Q1 = [Seq(1j*mq*Q[j].x, r1[j]*UP+16*U*np.abs(mq*Q[j].x).sum()).sym() for j in range(J+1)]; Q2 = [Seq(-mq**2*Q[j].x, r2[j]*UP+16*U*np.abs(mq**2*Q[j].x).sum()).sym() for j in range(J+1)]
    kap = lambda m: (lambda z: .5*(z+z[::-1].conj()))(1/(1-1j*om*m)); V = [q.sc(kap(mq)) for q in Q]
    one = Seq([1.]); w = [q+v.sc(-1/AF) for q, v in zip(Q, V)]; w[0] = w[0]+one.sc(-BF/AF); d1 = [q.sc(-2.) for q in Q]; d1[0] = d1[0]+one
    cau = lambda x, y, j: total([x[i]*y[j-i] for i in range(max(0, j-J), min(j, J)+1)]); p, q = [], []
    for j in range(2*J+1):                                # f_u(U)=((1-2u)w+u(1-u))/eps, f_v(U)=-u(1-u)/(a eps): exact polynomials in 1/r of degree 2J
        t = cau(Q, Q, j).sc(-1.); t = t+Q[j] if j <= J else t; p.append((cau(d1, w, j)+t).sc(1/EF).sym()); q.append(t.sc(-1/(AF*EF)).sym())
    z0 = Seq([0.]); p += [z0]*(nn-len(p)); q += [z0]*(nn-len(q))
    a2 = np.convolve(a, a)[:nn]; da2 = (2*np.convolve(np.abs(a), da)+g(len(a))*np.convolve(np.abs(a), np.abs(a)))[:nn]*UP
    c = []                                                # neutral part: coefficient of r^-j of 2 D Phi+Phi/r, D Phi=d_psi U_r; U_r=sum_j r^-j(-(j-1)Q_{j-1}+sum a_i Q'_{j-i})
    for j in range(nn):
        l = [Q2[j-i].sc(2*a[i])+Seq([0.], 2*da[i]*Q2[j-i].n1()) for i in range(max(0, j-J), min(j, J)+1)] if j <= 2*J else [z0]
        if 1 <= j <= J+1: l.append(Q1[j-1].sc(-2.*(j-1)+1))
        c.append(total(l))
    m = np.arange(-M, M+1); mo = np.arange(-Mo, Mo+1); io = np.abs(mo) <= M; km = kap(m)
    def toep(j):                                          # matrix (out |o|<=Mo, in |m|<=M) of f_u,j + f_v,j K; modes |o|>Mo of the output go into lt[j]
        x, y = p[j].pad(1201), q[j].pad(1201); c0 = len(x)//2; i = mo[:, None]-m[None]+c0; return Mat(x[i]+y[i]*km[None], p[j].r+q[j].r+16*U*(p[j].n1()+q[j].n1()))
    lt = [float(sum(np.abs(s.x[np.abs(np.arange(len(s.x))-len(s.x)//2) > LP]).sum()+s.r for s in (p[j], q[j])))*UP for j in range(4)]
    l2 = lambda s, sel=None: (float(np.linalg.norm(s.x if sel is None else s.x[sel]))+s.r)*UP
    big = lambda s: np.abs(np.arange(len(s.x))-len(s.x)//2) > Mo; ltc = [(l2(c[j], big(c[j])), l2(Q1[j], big(Q1[j])) if j <= J else 0.) for j in range(4)]
    P = [toep(j) for j in range(4)]; dm = 1j*m; B0 = P[0].rows(io); dg = -(k*k)*m**2+1j*om*m; B0 = Mat(B0.a+np.diag(dg), B0.r+(2*k*dk+dk*dk+8*U*k*k)*M*M*UP+8*U*np.abs(B0.a+np.diag(dg)).max()+8*U*om*M)
    Us, sv, Vh = np.linalg.svd(B0.a); nh = Vh[-1].conj(); eh = Us[:, -1].conj(); q1 = Q1[0].x[np.abs(mq) <= M]; n = nh*np.vdot(nh, q1); n = .5*(n+n[::-1].conj()); e = eh/(eh@(2j*k*m*n)); e = .5*(e+e[::-1].conj())
    # exact definitions: n is this vector of doubles; e_exact=e/(e(2k n')); Bh=(1-P_e)B0(1-P_n) with the orthogonal projections on e*, n and the matrix of doubles B0.a
    nv = Mat(n[:, None]); bv = nv.dl(2*k*dm); ev = Mat(e[None]); s_ = ev@bv; d_ = abs(s_.a[0, 0]-1)+s_.r; ev = Mat(e[None], ev.f()*d_/(1-d_)*UP); uh = Mat((n/np.linalg.norm(n))[:, None], g(len(n))); eh = Mat((e/np.linalg.norm(e))[None], g(len(e))+0*d_)
    A0 = Mat(B0.a); H = Mat(eh.a.conj().T, eh.r); Bh = A0-H@(eh@A0); Bh = Bh-(Bh@uh)@Mat(uh.a.conj().T, uh.r); X = B0-Bh
    col = lambda s, sel: Mat((s.pad(2*Mo+1) if len(s.x) < 2*Mo+1 else s.x[len(s.x)//2-Mo:len(s.x)//2+Mo+1])[sel][:, None], s.r); full = np.ones(len(mo), bool)
    A_, B_ = [None], [None]
    for j in (1, 2, 3):                                   # C_j(mu)=A_j+mu B_j (B_j diagonal)
        dj = -(j-2)*a[j-1]*dm-a2[j]*m**2-(m**2 if j == 2 else 0); dd = (abs(j-2)*da[j-1]*M+da2[j]*M*M)*UP+16*U*(abs(j-2)*abs(a[j-1])*M+(abs(a2[j])+1)*M*M); T = P[j].a.copy(); T[io] += np.diag(dj); A_.append(Mat(T, (P[j].r+dd+4*U*np.abs(T).max())*UP)); B_.append((2*a[j]*dm+(1 if j == 1 else 0), 2*da[j]*M))
    G.update(locals()); return type("Data", (), G)
def inv(Me, extra):                                       # first L columns [w; al] of the inverse of the bordered matrix, with radii: residual with a-priori error, Neumann series
    Mi = np.linalg.inv(Me); n = len(Mi); L = n-1; res = lambda B, I: (fro(I-Me@B)+g(n)*fro(np.abs(Me)@np.abs(B))+extra*fro(B)+4*U*n)*UP     # extra: spectral radius of the matrix Me
    e_, e1 = res(Mi, np.eye(n)), res(Mi[:, :L], np.eye(n)[:, :L])
    if not e_ < 1e-3: raise np.linalg.LinAlgError("inverse not verified")
    return Mi, fro(Mi[:L])*e1/(1-e_)*UP, fro(Mi[L:])*e1/(1-e_)*UP     # exact inverse X=Mi(1-E)^-1; X_1-Mi_1=X E_1 (E_1: residual of the first L columns)
names = ["T0lo", "T0hi", "T1lo", "T1hi", "T2lo", "T2hi", "T3", "R", "DR", "dR", "d2R", "muR"]; rho = .08
def node(D, mu, want=False):
    L_, M, k, dm, m, io = len(D.m), D.M, D.k, D.dm, D.m, D.io; dg = 2*k*mu*dm+mu*mu; bmu = D.bv+mu*D.nv; Me = np.zeros((L_+1, L_+1), complex); Me[:L_, :L_] = D.Bh.a+np.diag(dg); Me[:L_, L_] = bmu.a[:, 0]; Me[L_, :L_] = D.uh.a[:, 0].conj()
    Mi, ri, ra = inv(Me, D.Bh.r+bmu.r+16*U*(np.abs(dg).max()+np.abs(D.Bh.a).max()+abs(mu)**2)); w, al = Mat(Mi[:L_, :L_], ri), Mat(Mi[L_:, :L_], ra); ms = 1/(1-mu*mu); en = D.ev@D.nv
    et = D.ev@w.dl(2*k*dm+mu); R = w-D.nv@(et+en@al+(mu*ms)*D.ev); T = []; am0 = abs(mu)
    lo0 = D.X@R+(ms*(D.col(D.c[0], io)+mu*D.col(D.Q1[0], io)-bmu))@D.ev; lo0.r += 2*D.dk*am0*M*(R.f()+R.r); hi0 = D.P[0].rows(~io)@R+(ms*(D.col(D.c[0], ~io)+mu*D.col(D.Q1[0], ~io)))@D.ev; T = [lo0, hi0]
    for j in (1, 2, 3):
        t = D.A_[j]@R; s = R.dl(D.B_[j][0]); s.r += D.B_[j][1]*(R.f()+R.r); a = t.a.copy(); a[io] += mu*s.a; r = (t.r+am0*s.r+16*U*fro(mu*s.a)+2*U*fro(a))*UP
        t = Mat(a, r)+(ms*(D.col(D.c[j], D.full)+mu*D.col(D.Q1[j], D.full)))@D.ev; T += [t.rows(io), t.rows(~io)] if j < 3 else [t]
    nR = R.norm(); v = [t.norm() for t in T]+[nR, R.dl(mu+k*dm).norm(), R.dl(dm).norm(), R.dl(-m**2+0j).norm(), am0*nR*UP]
    if want: return Me, w, al, R, T
    # disc |mu'-mu|<=rho: the bordered matrix changes by a matrix with zero last row, so its inverse on (g,0) is multiplied by (1+N)^-1, |N|<=th
    en_ = D.ev.norm(); nw, ndw, nd2w = w.norm(), w.dl(dm).norm(), w.dl(-m**2+0j).norm(); th = (rho*(w.dl(2*k*dm+2*mu)+D.nv@al).norm()+rho**2*nw)*UP; f = 1/(1-th)*UP if th < 1 else np.inf
    am = am0+rho; z = abs(1-mu*mu); msb = UP/z/(1-(2*am0*rho+rho**2)/z); etb = et.norm()*f+rho*en_*nw*f; cc = (etb+al.norm()*f*en.norm()+am*msb*en_)*UP; nn_ = D.nv.norm()
    rb = [nw*f+nn_*cc, ndw*f+D.nv.dl(dm).norm()*cc, nd2w*f+D.nv.dl(-m**2+0j).norm()*cc]; S = []
    for j in range(4):                                    # |A w(mu')| <= |A w(mu)| f
        for part, isio in ((io, True), (~io, False)):
            A = (D.X if isio else D.P[0].rows(part)) if j == 0 else D.A_[j].rows(part); s = (A@w).norm()*f+(A@D.nv).norm()*cc
            if j and isio: b_ = D.B_[j]; s += am*((w.dl(b_[0]).norm()+b_[1]*nw)*f+(D.nv.dl(b_[0]).norm()+b_[1]*nn_)*cc)
            v0, v1 = D.col(D.c[j], part), D.col(D.Q1[j], part)
            if j == 0 and isio: v0, v1 = v0-D.bv, v1-D.nv; s += 2*D.dk*am*M*rb[0]
            S.append((s+msb*en_*(v0.norm()+am*v1.norm()))*UP)
    return np.array(v), np.array(S[:6]+[S[6]+S[7], rb[0], (am*rb[0]+k*rb[1])*UP, rb[1], rb[2], am*rb[0]*UP]), th
def main():
    t0 = time.time(); M = int(sys.argv[3]); ctl = sys.argv[4] if len(sys.argv) > 4 else ""; D = setup(sys.argv[1], M, ctl); J, nn, k = D.J, D.nn, D.k; X0 = D.X.norm(); en_ = D.ev.norm()
    print("singular values %.1e %.3f; |e|<=%.4f radius %.1e; correction of the Bloch matrix %.1e radius %.1e; coefficients of f_u,f_v beyond 60: %s; radii of f_u,j: %s" % (D.sv[-1], D.sv[-2], en_, D.ev.r, X0, D.X.r, " ".join("%.0e" % z for z in D.lt), " ".join("%.0e" % (D.p[j].r+D.q[j].r) for j in range(4))), flush=True)
    XI = 48.; seg = [(0, 3, .01), (3, 24, .015), (24, XI, .03)]; best = np.zeros(12); thm = 0.; big = np.zeros(12); cnt = 0
    for line in (-KA, 0.):
        bl = np.zeros(12); arg = np.zeros(12); prev = None
        for x0, x1, de in seg:
            xs = np.linspace(x0, x1, int(round((x1-x0)/de))+1)
            for i, xi in enumerate(xs):
                if ctl == "few" and i % 64 > 1: prev = None; continue
                v, S, th = node(D, line+1j*xi); add = 1.0001*de**2/4*S/(rho-de/2)**2; thm = max(thm, th); cnt += 1; big = np.maximum(big, add)
                if prev is not None: t_ = np.maximum(v, prev[0])+np.maximum(add, prev[1]); arg = np.where(t_ > bl, xi, arg); bl = np.maximum(bl, t_)
                prev = (v, add)
        best = np.maximum(best, bl*UP); print("line Re=%.2f: theta<=%.3f" % (line, thm), " ".join("%s=%.4f(%.1f)" % z for z in zip(names, bl, arg)), " %.0f s" % (time.time()-t0), flush=True)
    print("largest chord terms", " ".join("%s=%.1e" % z for z in zip(names, big)), " nodes %d" % cnt)
    # |Im mu| >= XI: diagonal dominance with l1 norms of the coefficients
    n1 = [(D.p[j].n1()+D.q[j].n1())*UP for j in range(nn)]; l2 = D.l2; y = XI-k*M; g_ = 1/(y*y-KA**2-n1[0]-X0); amu = XI+KA; msx = 1/(XI**2-1); r = g_*(1+msx*(D.bv.norm()+amu*D.nv.norm())*en_)*UP; aa, a2 = np.abs(D.a)+D.da, np.abs(D.a2)+D.da2
    cn = [(l2(D.c[j]), l2(D.Q1[j]) if j <= J else 0.) for j in range(nn)]; far = [(n1[0]+X0+2*D.dk*amu*M)*r+msx*en_*(cn[0][0]+D.bv.norm()+amu*(cn[0][1]+D.nv.norm()))]
    for j in (1, 2, 3): far.append((n1[j]+2*aa[j]*amu*M+abs(j-2)*aa[j-1]*M+a2[j]*M*M+(amu if j == 1 else 0)+(M*M if j == 2 else 0))*r+msx*en_*(cn[j][0]+amu*cn[j][1]))
    b = dict(zip(names, best)); okfar = r < b["R"] and (amu+k*M)*r < b["DR"] and M*r < b["dR"] and M*M*r < b["d2R"] and amu*r < b["muR"]
    low0 = (X0+2*D.dk*amu*M)*r+msx*en_*((D.col(D.c[0], D.io)-D.bv).norm()+amu*(D.col(D.Q1[0], D.io)-D.nv).norm()); hi = [n1[j]*r+msx*en_*(cn[j][0]+amu*cn[j][1]) for j in range(3)]     # output |o|<=M of T_0; output |o|>M of T_0, T_1, T_2
    okfar = okfar and low0 < b["T0lo"] and hi[0] < b["T0hi"] and far[1] < b["T1lo"] and hi[1] < b["T1hi"] and far[2] < b["T2lo"] and hi[2] < b["T2hi"] and far[3] < b["T3"]     # each supremum over the whole line is the one found for |Im mu|<=XI
    print("beyond |xi|=%g:" % XI, " ".join("%.4f" % z for z in far), " |R| %.1e |mu R| %.3f; T0lo %.1e, high output %s; all below the bounds of the lines: %s" % (r, amu*r, low0, " ".join("%.4f" % z for z in hi), okfar))
    # orders j>=4 of the operator and of the neutral part at r>=60, output modes beyond Mo for j<=3; |mu m_s|<=1.01 on the lines
    rest = sum(60.**-j*(n1[j]*b["R"]+2*aa[j]*M*b["muR"]+abs(j-2)*aa[j-1]*b["dR"]+a2[j]*b["d2R"]+1.01*en_*sum(cn[j])) for j in range(4, nn))+sum(60.**-j*(D.lt[j]*b["R"]+1.01*en_*sum(D.ltc[j])) for j in range(4)); rest *= UP
    # ranges for r>=120 (z=1/r<=1/120): grid of NT angles and 9 values of z; maxima lie within half a mesh: second derivative in psi, first in z, from the coefficients
    NT = 1024; zz = np.linspace(0, 1/120., 9); tab = np.exp(2j*np.pi*np.arange(NT)/NT); half = 1/1920.*1.0001
    def rg(s):
        s = list(s); l = np.arange(1201)-600; E = tab[(np.arange(NT)[:, None]*l[None]) % NT]; C = np.array([x.pad(1201) for x in s]).T; lo, hi = 9e9, -9e9; nr = [x.n1() for x in s]; d2 = [(np.abs(l**2*C[:, j]).sum()) for j in range(len(s))]
        z = 1/120.; mar = .5*(np.pi/NT)**2*sum(d2[j]*z**j for j in range(len(s)))+half*sum(j*nr[j]*z**(j-1) for j in range(1, len(s)))+sum((s[j].r+g(1300)*nr[j])*z**j for j in range(len(s))); F = (E@(C@np.array([[x**j for x in zz] for j in range(len(s))]))).real; return F.min()-mar*1.001, F.max()+mar*1.001
    fu, fv, ru, rv = rg(D.p[:2*J+1]), rg(D.q[:2*J+1]), rg(D.Q), rg(D.V)
    ok = ctl == "" and X0 < 1e-3 and thm < 1 and rho**2 > (KA/2)**2+.0151**2 and okfar
    np.savez(sys.argv[2], best=best, names=names, far=far, e=D.e, er=D.ev.r, en=en_, n=D.n, X0=X0, rest60=rest, ok=ok, M=M, rng=[fu[0], fu[1], max(-fv[0], fv[1])], ur=[min(ru[0], rv[0]), max(ru[1], rv[1])], theta=thm)
    x = 1/60.; q = np.hypot(b["T0lo"]+b["T1lo"]*x+b["T2lo"]*x*x, b["T0hi"]+b["T1hi"]*x+b["T2hi"]*x*x)+b["T3"]*x**3+rest
    print("RESULT tail%s: M=%d q_T(r>=60)<=%.4f |R|<=%.4f |DR|<=%.4f |e|<=%.4f rest %.1e; r>=120: f_u in [%.3f,%.3f], |f_v|<=%.3f; %.0f s: %s" % (" control "+ctl if ctl else "", M, q, b["R"], b["DR"], en_, rest, fu[0], fu[1], max(-fv[0], fv[1]), time.time()-t0, "PASS" if ok else "FAIL"))
if __name__ == "__main__": main()
