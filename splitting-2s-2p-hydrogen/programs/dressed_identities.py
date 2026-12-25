# Two photon modes instead of the field (floating point): the algebra of Section 3. Weyl form E_c + K_P, pull-through formula, the three identities (A), (B), (C) in the proof of Lemma 3.3,
# the formula for the derivative, and the formula for a_k e_u. Occupation numbers below 16; defects are measured on the low part.
# Option --control: the coupling vectors get a component along k. The identities use k.v_k = 0, so the program must then FAIL.
import numpy as np, sys
from numpy.linalg import eigh, norm, solve
control = "--control" in sys.argv
K = np.array([[0.30, 0.10, 0.20], [-0.20, 0.25, 0.10]]); n0 = 16
def perp(k, r): e = np.cross(k, r); return e/norm(e)
EPS = np.array([perp(K[0], [1, 2, 0.5]), perp(K[1], [0.3, -1, 2])])
if control: EPS = EPS+0.3*K/norm(K, axis=1)[:, None]
EV = np.array([0.22, 0.17])[:, None]*EPS              # e v_k
w = norm(K, axis=1); a1 = np.diag(np.sqrt(np.arange(1, n0)), 1); I = np.eye(n0); a = [np.kron(a1, I), np.kron(I, a1)]; N = [x.T@x for x in a]; Id = np.eye(n0*n0)
Hf = w[0]*N[0]+w[1]*N[1]
def Pi(P): return [P[j]*Id-sum(K[m, j]*N[m] for m in (0, 1))-sum(EV[m, j]*(a[m]+a[m].T) for m in (0, 1)) for j in range(3)]
def H(P): return 0.5*sum(X@X for X in Pi(P))+Hf
def gs(P): e, U = eigh(H(P)); v = U[:, 0]; return e[0], v*np.sign(v[0])
P = np.array([0.05, -0.07, 0.09]); E, Om = gs(P); h = 1e-4; I3 = np.eye(3)
dE = np.array([(gs(P+h*I3[j])[0]-gs(P-h*I3[j])[0])/(2*h) for j in range(3)])
u = np.array([0.6, 0.0, 0.8]); dO = (gs(P+h*u)[1]-gs(P-h*u)[1])/(2*h)
dot = lambda c, X: sum(c[j]*X[j] for j in range(3)); PI = Pi(P); lo = lambda v: norm(v.reshape(n0, n0)[:9, :9])
ee = lambda q: dot(q, PI)@Om-(q@dE)*Om
res = {"Feynman-Hellmann": max(abs(Om@PI[j]@Om-dE[j]) for j in range(3)), "e_u = -(H-E) d_u Omega": lo(ee(u)+(H(P)-E*Id)@dO)}
for m in (0, 1):
    k = K[m]; L = H(P-k)+w[m]*Id-E*Id; ck = w[m]+k@k/2-k@dE; R = lambda v: solve(L, v)
    res["pull-through, mode %d" % m] = lo(L@(a[m]@Om)-dot(EV[m], PI)@Om)
    res["(A), mode %d" % m] = lo(R(ee(u))+dO+R((dot(k, PI)-(k@k/2+w[m])*Id)@dO))
    res["(B), mode %d" % m] = lo(L@Om-ck*Om+ee(k))
    res["(C), mode %d" % m] = lo(dot(EV[m], PI)@Om-(EV[m]@dE)*Om-ee(EV[m]))
    res["derivative, mode %d" % m] = lo(a[m]@dO-(-R((dot(u, PI)-(u@k+u@dE)*Id)@R(dot(EV[m], PI)@Om))+(EV[m]@u)*R(Om)+R(dot(EV[m], PI)@dO)))
    res["a_k e_u, mode %d" % m] = lo(a[m]@ee(u)-((dot(u, PI)-(u@k+u@dE)*Id)@(a[m]@Om)-(EV[m]@u)*Om))
D = w+0.5*(K**2).sum(1)-K@P; f = (EV@P)/D; c = (K*f[:, None]**2).sum(0)+2*(EV*f[:, None]).sum(0); x = K*f[:, None]+EV
Ec = 0.5*(P-c)@(P-c)+(w*f*f).sum()+0.5*(x*x).sum(); Pf = [sum(K[m, j]*N[m] for m in (0, 1)) for j in range(3)]
Xm = [sum(x[m, j]*a[m] for m in (0, 1)) for j in range(3)]
KP = Hf+sum(0.5*Pf[j]@Pf[j]-(P-c)[j]*Pf[j]+Xm[j].T@Pf[j]+Pf[j]@Xm[j]+0.5*(Xm[j]@Xm[j]+Xm[j].T@Xm[j].T+2*Xm[j].T@Xm[j]) for j in range(3))+sum((c@x[m])*(a[m]+a[m].T) for m in (0, 1))
res["ground energy = E_c + inf K_P"] = abs(E-Ec-eigh(KP)[0][0])
res["second form of E_c"] = abs(Ec-(0.5*P@P+0.5*(EV**2).sum()-((EV@P)**2/D).sum()+0.5*c@c))
for k, v in res.items(): print("%-34s defect %.1e" % (k, v))
print("RESULT ok" if max(res.values()) < 1e-6 else "RESULT fail")
