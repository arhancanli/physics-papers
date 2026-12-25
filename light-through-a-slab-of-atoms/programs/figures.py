# Data of Figures 1 and 2 (floating point). Dots of Figure 1: layers joined one after the other (method of c_layers.py); lines: formula (3.4) with the lattice index and with the Lorentz-Lorenz index.
import importlib.util, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import c_layers as R
from guard import guard, mem
guard(); n = 1.5; k = 0.1; r0 = 0.05; ai = 4*np.pi/(n*n-1)+4*np.pi/3; L = R.Layer(k, 0., r0); Q = L.bloch(ai); r1, t1 = L.cell(ai); I = np.eye(len(L.g)); r, t = r1, t1; T = {1: abs(t[0, 0])**2}
for M in range(2, 1101): K = np.linalg.solve(I-(L.P[:, None]*r)@(L.P[:, None]*r1), L.P[:, None]*t); r, t = r+t@(L.P[:, None]*r1)@K, t1@K; T[M] = abs(t[0, 0])**2
def fmt(x, y): return ' '.join('(%g,%.4f)' % (a, b) for a, b in zip(x, y))
print('FIG1 k = 0.1, n = 1.5, r0 = 0.05, n_a = %.5f; largest difference of |T|^2 between dots and formula %.1e' % (Q/k, max(abs(T[M]-abs(R.FP(Q, k, M)[0])**2) for M in T)))
r_n = (n-1)/(n+1); LL = lambda M: abs((1-r_n**2)/(1-r_n**2*np.exp(2j*n*k*M)))**2; EX = lambda M: np.abs(R.FP(Q, k, M)[0])**2
for nm, a, b in (('A', 1, 81), ('B', 1000, 1080)):
    m = np.arange(a, b+1, 2); x = np.linspace(a, b, 121); print('DATA dots'+nm, fmt(m, [T[i] for i in m])); print('DATA exact'+nm, fmt(x, EX(x))); print('DATA LL'+nm, fmt(x, LL(x)))
sp = importlib.util.spec_from_file_location('P', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'c_pulse.py')); P = importlib.util.module_from_spec(sp); sp.loader.exec_module(P)
s = slice(None, None, 20); w = (P.u > -600) & (P.u < 7300); x = P.u[w][s]
for nm, v in (('in', P.envin), ('out', P.env), ('main', P.main)): print('DATA pulse_'+nm, fmt(x, np.abs(v[w][s])))
x = np.concatenate([[-.5, -.25], np.linspace(0, 3, 31)]); f = np.where(x > 0, x*x*np.exp(-x), 0.)
print('DATA front_f', fmt(x, f)); print('DATA front_F', fmt(x, [0. if a <= 0 else P.F(a, P.fh*P.T) for a in x])); print('RESULT ok, mem %.0f MB' % mem())
