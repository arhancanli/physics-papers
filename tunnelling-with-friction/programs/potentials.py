# The two potentials used in the checks (mass M = 1).
# 'test'  : V(q) = 3 q^2 (1 - q exp((1-q^2)/4)); it satisfies all hypotheses of the paper (q_0 = 1).
# 'cubic' : V(q) = q^2 (1-q)/2; the usual example in physics; it is unbounded below and does NOT satisfy them.
import numpy as np
class Test:
    name='test'
    def V(s,q): return 3*q*q-3*q**3*np.exp((1-q*q)/4)
    def V1(s,q): return 6*q-np.exp((1-q*q)/4)*(9*q*q-1.5*q**4)
    def V2(s,q): return 6-np.exp((1-q*q)/4)*(18*q-10.5*q**3+0.75*q**5)
class Cubic:
    name='cubic'
    def V(s,q): return 0.5*q*q*(1-q)
    def V1(s,q): return q-1.5*q*q
    def V2(s,q): return 1-3*q
def facts(p):
    """S_0, q_b, V_b, m, G, v_1 and the constant of Theorem 2.5, (2.13) (test potential: over the whole line; cubic: on [q_b,4/3] only)."""
    g=np.linspace(0,1,400001); v=p.V(g); S0=2*np.sum(0.5*(np.sqrt(2*np.clip(v[1:],0,None))+np.sqrt(2*np.clip(v[:-1],0,None))))*(g[1]-g[0])
    qb=g[v.argmax()]; top=8.0 if p.name=='test' else 4/3
    r=np.linspace(qb,top,400001); G=(-r*p.V1(r)).max(); m=(-p.V(r)).max(); v1=p.V(np.linspace(qb/2,qb,4001)).min(); rho=(G+2*m)/(2*v1)
    return dict(S0=S0,qb=qb,Vb=v.max(),m=m,G=G,v1=v1,c=qb*qb/(4*np.pi)*np.log(1+2/rho))
