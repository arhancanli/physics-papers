"""Second program, part 3: weighted residual of the approximate spiral, ball arithmetic. ubar(omega_c+e) = u0+e u1 (r<RS), exact series for r>=RS, joined exactly by the two cubic functions of the last cell.
F(ubar)-(s0+e s1)g0 = R0+e R1+O(e^2); bounds of |W R0|, |W R1| (L2 of r dr times the mean over the circle) and of the e^2-remainder, |e|<=DE.
usage: s4_residual.py SER.npz SOL.npz OUT.npz [control: om|eps|bc]"""
import sys, time, numpy as np, resource
from flint import arb, acb, arb_mat, ctx
from weight import W, KA
ctx.prec = 100; t0 = time.time(); ctl = sys.argv[4] if len(sys.argv) > 4 else ""
ser, sol = [(lambda f: {k: f[k] for k in f.files if k != 'Qs'})(np.load(q)) for q in sys.argv[1:3]]; om = arb(str(ser["omega"])); DE = float(ser["DE"]); a_, b_, ep = arb(4)/5, arb(1)/20, arb(3)/100
if ctl == "eps": ep = ep*(1+arb(10)**-7)
if ctl == "om": om = om+arb(10)**-7
MU = int(sol["m"][-1]); nodes, ag, nj = sol["nodes"], sol["ag"], sol["nj"]; nc = len(nodes)-1; nb = sol["b"].shape[1]; NTH = 720; assert NTH > 6*MU; RS = float(nodes[-1])
up = lambda x: float(arb(x).upper())*(1+1e-15); ms = list(range(0, MU+1)); A = lambda z: acb(float(z.real), float(z.imag))
co = [arb(2*k).__truediv__(NTH) for k in range(NTH)]; co = [z.cos_pi() for z in co]; si = [co[(k-NTH//4) % NTH] for k in range(NTH)]     # cos, sin of 2 pi k/NTH (NTH divisible by 4)
# real synthesis matrix: columns theta, rows (Re c_0, Re c_m, Im c_m)
SY = arb_mat([[arb(1)]*NTH]+[[2*co[m*k % NTH] for k in range(NTH)] for m in ms[1:]]+[[-2*si[m*k % NTH] for k in range(NTH)] for m in ms[1:]])
def synth(rows): return arb_mat([[r[0].real]+[z.real for z in r[1:]]+[z.imag for z in r[1:]] for r in rows])*SY       # rows of acb coefficients m=0..MU -> values
kap = [1/(1-acb(0, 1)*om*m) for m in ms]; kap1 = [acb(0, 1)*m*kap[m]**2 for m in ms]; iev = 1/ep; ia = 1/a_
def gauss(n): return [arb.legendre_p_root(n, k, weight=True) for k in range(n)]
RG = (9., -9.)
def norms(lin0, c0, lin1, c1, wq):                        # sum_i wq_i mean |F|^2 for orders 0 and 1 in e; c0,c1 coefficient rows, lin = linear part without f
    v0 = [[z*kap[m] for m, z in enumerate(r)] for r in c0]; v1 = [[z*kap[m]+y*kap1[m] for m, (z, y) in enumerate(zip(r, q))] for r, q in zip(c1, c0)]
    lin1 = [[z+acb(0, 1)*m*y for m, (z, y) in enumerate(zip(r, q))] for r, q in zip(lin1, c0)]
    n0 = n1 = arb(0); B = 14; global RG
    for i0 in range(0, len(c0), B):
        X = [synth(z[i0:i0+B]) for z in (lin0, c0, v0, lin1, c1, v1)]
        for i in range(X[0].nrows()):
            s0 = s1 = arb(0); uv_ = [float(X[q][i, k].mid()) for q in (1, 2) for k in range(0, NTH, 4)]; RG = (min(RG[0], min(uv_)), max(RG[1], max(uv_)))
            for k in range(NTH):
                u, v = X[1][i, k], X[2][i, k]; w = u-(v+b_)*ia; t = u*(1-u); f0 = X[0][i, k]+t*w*iev; g = X[3][i, k]+(((1-2*u)*w+t)*X[4][i, k]-t*ia*X[5][i, k])*iev; s0 += f0*f0; s1 += g*g
            n0 += wq[i0+i]*s0/NTH; n1 += wq[i0+i]*s1/NTH
    return n0, n1
mem = lambda: resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform == "darwin" else 2**10)
# ---------- disc
R0, R1, B2 = [], [], []
def zrow(m, n, s):                                        # orthonormal Zernike radial functions (polynomials in s) at arb s: P, P', P''
    y = 2*s-1; P = [arb(1), -arb(m)/2+arb(m+2)/2*y]; P1 = [arb(0), arb(m+2)/2]; P2 = [arb(0), arb(0)]
    for q in range(1, n):
        c = 2*q+m; d = arb(2*(q+1)*(q+m+1)); X = (c+1)*(c+2)/d; Y = arb(-m*m*(c+1))/(d*c); Z = arb(2*q*(q+m)*(c+2))/(d*c)
        P.append((X*y+Y)*P[q]-Z*P[q-1]); P1.append((X*y+Y)*P1[q]+X*P[q]-Z*P1[q-1]); P2.append((X*y+Y)*P2[q]+2*X*P1[q]-Z*P2[q-1])
    f = [(arb(2*(m+2*q+1))).sqrt() for q in range(n)]; return [f[q]*P[q] for q in range(n)], [2*f[q]*P1[q] for q in range(n)], [4*f[q]*P2[q] for q in range(n)]
nm = {m: int(nj[MU+m]) for m in ms}; DD = max(m+2*(nm[m]-1) for m in ms if nm[m]); nq = 3*DD//2+2; rows = [[], [], [], []]; wq = []
D0, D1, G0 = sol["d"], sol["d1"], sol["g0"]; s0, s1 = arb(float(sol["s"])), arb(float(sol["s1"]))
for x, w in gauss(nq):
    s = (1+x)/2; r = s.sqrt(); wq.append(w/4); l0, c0, l1, c1 = [], [], [], []
    for m in ms:
        if nm[m] == 0: z = acb(0); [q.append(z) for q in (l0, c0, l1, c1)]; continue
        P, P1, P2 = zrow(m, nm[m], s); rm = r**m; L = [4*s*P2[q]+4*(m+1)*P1[q] for q in range(nm[m])]
        for l, c, d, sg in ((l0, c0, D0, s0), (l1, c1, D1, s1)):
            dd = [A(d[MU+m, q]) for q in range(nm[m])]; val = sum((P[q]*dd[q] for q in range(nm[m])), acb(0))*rm; lap = sum((L[q]*dd[q] for q in range(nm[m])), acb(0))*rm; gg = sum((P[q]*A(G0[MU+m, q]) for q in range(nm[m]) if G0[MU+m, q] != 0), acb(0))*rm
            c.append(val); l.append(lap+acb(0, 1)*om*m*val-sg*gg)
    for q, z in zip(rows, (l0, c0, l1, c1)): q.append(z)
n0, n1 = norms(*rows, wq); R0.append(up(n0.sqrt())); R1.append(up(n1.sqrt())); print("disc: %d nodes |R0| %.2e |R1| %.2e  %.0f s" % (nq, R0[0], R1[0], time.time()-t0), flush=True)
def second(c0, c1, S0, S1):                               # bound of the e^2 part at one radius (L2 of the circle): u,v in [-.05,1.05] gives |f_uu|/2<=85, |f_uv|<=46, |f_v|<=10.9
    kd = [m/(1+(1.366*m)**2)*1.001 for m in ms]; kk_ = [1/np.hypot(1, 1.366*m)*1.001 for m in ms]; l2 = lambda f: np.sqrt(sum((2 if m else 1)*f(m)**2 for m in ms))      # |K'|, |K|; |K''|/2<=|K'|/1.366
    vv1 = [c1[m]*kk_[m]+c0[m]*kd[m] for m in ms]; SV1 = sum((2 if m else 1)*vv1[m] for m in ms)
    return 1.01*(85*S1*l2(lambda m: c1[m])+46*S1*l2(lambda m: vv1[m])+10.9*l2(lambda m: c1[m]*kd[m]+c0[m]*kd[m]/1.366)+l2(lambda m: m*c1[m])+200*S1**2*(S1+SV1)*DE)
zs = lambda d: [sum(abs(d[MU+m, q])*np.sqrt(2*(m+2*q+1.)) for q in range(nm[m])) for m in ms]; sm_ = lambda c: sum((2 if m else 1)*c[m] for m in ms)
z0_, z1_ = zs(D0), zs(D1); B2.append(second(z0_, z1_, sm_(z0_), sm_(z1_))*np.sqrt(.5))       # disc: |R_{m,j}| <= sqrt(2(n+1)), area int r dr = 1/2
def edge(d):                                              # value and radial derivative at r=1
    v, e = [], []
    for m in ms:
        if nm[m] == 0: v.append(acb(0)); e.append(acb(0)); continue
        P, P1, _ = zrow(m, nm[m], arb(1)); dd = [A(d[MU+m, q]) for q in range(nm[m])]; z = sum((P[q]*dd[q] for q in range(nm[m])), acb(0)); v.append(z); e.append(m*z+2*sum((P1[q]*dd[q] for q in range(nm[m])), acb(0)))
    return v, e
# ---------- boundary data at RS from the series: polynomials in e
J, N, TD = int(ser["J"]), int(ser["N"]), ser["Q"].shape[1]; Ri = 1/arb(RS); pw = [Ri**j for j in range(J+2)]; al = [[arb(str(z)) for z in r] for r in ser["as_"]]; QS = np.load(sys.argv[1])["Qs"]; am = arb(float(ag[-1]))
def qs(j, t, m): z = QS[j, t, N+m]; return acb(arb(str(z[0])), arb(str(z[1])))
Ub = [[sum((qs(j, t, m)*pw[j] for j in range(J+1)), acb(0)) for m in range(N+1)] for t in range(TD)]; aR = [sum(al[p][t]*pw[p] for p in range(J+1)) for t in range(TD)]
Ur = [[sum((qs(j, t, m)*(-j)*pw[j+1] for j in range(1, J+1)), acb(0))+acb(0, 1)*m*(sum((aR[t-q]*Ub[q][m] for q in range(t+1)), acb(0))-am*Ub[t][m]) for m in range(N+1)] for t in range(TD)]     # derivative at fixed gauge angle of the last cell
del QS
rU = sum(ser["r0"][j]*RS**-j for j in range(J+1)); rA = sum(ser["ra"][j]*RS**-j for j in range(J+1)); rUr = sum(ser["r0"][j]*j*RS**(-j-1) for j in range(J+1))+sum(ser["r1"][j]*RS**-j for j in range(J+1))*2+rA*sum(ser["n1"][j]*RS**-j for j in range(J+1))+2*DE**TD*1e12
print("boundary data radii: %.1e %.1e" % (rU, rUr))
# ---------- cells: polynomials in x; r^2 F has degree <= 2+3(nb+3)
def leg(n, x): 
    P = [arb(1), x]
    for q in range(1, n): P.append(((2*q+1)*x*P[q]-q*P[q-1])/(q+1))
    return P
def trial(x):                                             # nb+4 trial functions, first and second derivatives at arb x
    P = leg(nb+5, x); v = [(2-3*x+x**3)/4, (1-x-x**2+x**3)/4]; d = [(-3+3*x*x)/4, (-1-2*x+3*x*x)/4]; e = [6*x/4, (-2+6*x)/4]
    for i in range(nb):
        n = i+2; s = (arb(2*n+1)/2).sqrt(); v.append(s*(P[n+2]/((2*n+1)*(2*n+3))-P[n]/((2*n+1)*(2*n+3))-P[n]/((2*n+1)*(2*n-1))+P[n-2]/((2*n+1)*(2*n-1)))); d.append(s*(P[n+1]-P[n-1])/(2*n+1)); e.append(s*P[n])
    return v+[(2+3*x-x**3)/4, (-1-x+x**2+x**3)/4], d+[(3-3*x*x)/4, (-1+2*x+3*x*x)/4], e+[-6*x/4, (2+6*x)/4]
ngc = 3*(nb+3)+3; Gq = gauss(ngc); TR = [trial(x) for x, _ in Gq]; TV = [arb_mat([[TR[i][d][b] for b in range(nb+4)] for i in range(ngc)]) for d in range(3)]
Y = {0: sol["y"], 1: sol["y1"]}; Bb = {0: sol["b"], 1: sol["b1"]}; ed = {0: edge(D0), 1: edge(D1)}; sup0 = [1, .3]+[1/((2*n+1)*(2*n-1.))*4*np.sqrt((2*n+1)/2) for n in range(2, nb+2)]+[1, .3]; tot = {}
if ctl == "bc": Ub[0][1] = Ub[0][1]*(1+arb(10)**-8)
for j in range(nc):
    rl, rr = arb(float(nodes[j])), arb(float(nodes[j+1])); eta = (rr-rl)/2; al_, ar_ = arb(float(ag[j])), arb(float(ag[j+1])); ap = (ar_-al_)/(rr-rl); dat = []
    for o in (0, 1):
        L0, L1 = (ed[o] if j == 0 else ([A(Y[o][j, 0, MU+m]) for m in ms], [A(Y[o][j, 1, MU+m]) for m in ms]))
        H0, H1 = ((Ub[o][:MU+1], Ur[o][:MU+1]) if j == nc-1 else ([A(Y[o][j+1, 0, MU+m]) for m in ms], [A(Y[o][j+1, 1, MU+m]) for m in ms]))
        C = [L0, [z*eta for z in L1]]+[[A(Bb[o][j, b, MU+m]) for m in ms] for b in range(nb)]+[H0, [z*eta for z in H1]]
        Cr, Ci = arb_mat([[z.real for z in r] for r in C]), arb_mat([[z.imag for z in r] for r in C]); V = []
        for d in range(3): R_, I_ = TV[d]*Cr, TV[d]*Ci; V.append([[acb(R_[i, m], I_[i, m])/eta**d for m in ms] for i in range(ngc)])
        dat.append(V); 
        if o == 0: C0_ = C
        if o == 0: S0 = sum((2 if m else 1)*sum(up(abs(C[b][m]))*sup0[b] for b in range(nb+4)) for m in ms)
        else: S1 = sum((2 if m else 1)*sum(up(abs(C[b][m]))*sup0[b] for b in range(nb+4)) for m in ms); c1 = [sum(up(abs(C[b][m]))*sup0[b] for b in range(nb+4)) for m in ms]; l2 = lambda f: np.sqrt(sum((2 if m else 1)*f(m)**2 for m in ms))
    lin, wq = [[], []], []
    for i, (x, w) in enumerate(Gq):
        r = (rl+rr)/2+eta*x; a = (al_+ar_)/2+(ar_-al_)/2*x; ir = 1/r; wq.append(w*eta*r**5)            # |r^2 F|^2 r
        cf = [(2*acb(0, 1)*m*a+ir, acb(0, 1)*m*(ap+a*ir+om)-(m*a)**2-(m*ir)**2) for m in ms]
        for o in (0, 1): lin[o].append([dat[o][2][i][m]+cf[m][0]*dat[o][1][i][m]+cf[m][1]*dat[o][0][i][m] for m in ms])
    n0, n1 = norms(lin[0], dat[0][0], lin[1], dat[1][0], wq); wt = W(float(nodes[j+1])); R0.append(up((n0/rl**4).sqrt())*wt); R1.append(up((n1/rl**4).sqrt())*wt)
    c0 = [min(sum(up(abs(C0_[b][m]))*sup0[b] for b in range(nb+4)), 2.) for m in ms]; f2 = second(c0, c1, S0, S1); area = np.sqrt((float(rr)**2-float(rl)**2)/2)*wt; B2.append(1.01*f2*area)
    if j == nc-1:                                         # tail modes, orders >=2 in e and radii of the boundary data
        nu = float(ser["nu"]); h = float(rr-rl); hi = lambda c, p, m0: sum(2*max(m, 1)**p*up(abs(c[m])) for m in range(m0, N+1))
        def pert(v, w): return 1.0*(v[0]*6/h**2+v[1]*2*.48*1.5/h+v[2]*.25+w[0]*6*h/2/h**2*4/3+w[1]*.48*2+w[2]*.25*h/2*.3)*1.2+(v[1]+w[1])*1.4+35*(v[0]+w[0])
        t_ = [([hi(Ub[o], p, MU+1) for p in range(3)], [hi(Ur[o], p, MU+1) for p in range(3)]) for o in (0, 1)]+[([hi(Ub[o], p, 0) for p in range(3)], [hi(Ur[o], p, 0) for p in range(3)]) for o in range(2, TD)]
        rad = pert([rU*max(m**p*nu**-m for m in range(400)) for p in range(3)], [rUr*max(m**p*nu**-m for m in range(400)) for p in range(3)])*area
        e_ = [pert(*q)*area for q in t_]; R0[-1] += e_[0]+rad; R1[-1] += e_[1]; B2[-1] += 1.01*sum(e_[o]*DE**(o-2) for o in range(2, TD)); print("last cell: tail modes %.1e, radii %.1e, e^1 %.1e, e^2 %.1e" % (e_[0], rad, e_[1], e_[2]))
    if j % 8 == 0 or j == nc-1: print("cell %d r=%.1f |R0| %.2e |R1| %.2e e^2-part %.1e  %.0f s %.0f MB" % (j, nodes[j], R0[-1], R1[-1], B2[-1], time.time()-t0, mem()), flush=True)
# ---------- series part
rem = ser["rem"]; gr = np.r_[np.arange(RS, 400, .5), np.geomspace(400, 1e6, 4000)]; Wg = np.array([W(r)*np.sqrt(r) for r in gr[:np.searchsorted(gr, 2000)]]); g2 = gr[:len(Wg)]; tail = 0.
for i, c in enumerate(rem):
    j = J+1+i; f = (Wg[1:]*g2[:-1]**-j)**2*np.diff(g2); last = (Wg[-1]*g2[-1]**-j)**2*g2[-1]/(2*j-26.); tail += c*np.sqrt(f.sum()+last)
nrm = lambda v: float(np.sqrt(np.sum(np.array(v)**2))); r0, r1, b2 = np.hypot(nrm(R0), tail), nrm(R1), nrm(B2); full = r0+DE*r1+DE**2*b2
print("u,v on the grid in [%.4f, %.4f]" % RG); assert RG[0] > -.03 and RG[1] < 1.03
np.savez(sys.argv[3], R0=R0, R1=R1, B2=B2, tail=tail, r0=r0, r1=r1, b2=b2, DE=DE, s0=sol["s"], s1=sol["s1"], omega=str(ser["omega"]))
print("RESULT residual%s: |R0| %.3e (series part %.1e, largest cell %d)  |R1| %.3e  e^2 factor %.2e; whole interval |e|<=%.0e: %.3e  s0=%.3e s1=%.5f (%.0f s, %.0f MB)" % (" control "+ctl if ctl else "", r0, tail, int(np.argmax(R0)), r1, b2, DE, full, float(sol["s"]), float(sol["s1"]), time.time()-t0, mem()))
