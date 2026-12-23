#!/usr/bin/env python3
"""Compares the 38 numbers of one plaquette that programs A and B use (floating point with pads) with the enclosures of unit_enclosures.py."""
import sys, os, io, contextlib
R = os.path.dirname(os.path.abspath(__file__)) + '/'
sys.path.insert(0, R); import unit_enclosures as un
sys.argv = ['x']; N = un.build(); lo = lambda k: float(N[k].lower()); up = lambda k: float(N[k].upper()); bad = 0
def pre(f, cut, sub=()):
    s = open(R + f).read().split(cut)[0]
    for a, b in sub: assert a in s; s = s.replace(a, b)
    ns = {'__name__': 'x'}
    with contextlib.redirect_stdout(io.StringIO()): exec(compile(s, f, 'exec'), ns)
    return ns
iv = lambda x: (float(x.lower()), float(x.upper()))
def contains(name, x, k, scale=1):
    global bad; a, b = iv(x); ok = a <= lo(k) and up(k) <= b; bad += not ok; print('  %-22s [%.7f, %.7f]  certified [%.7f, %.7f]  %s' % (name, a, b, lo(k), up(k), 'ok' if ok else 'BAD'))
def side(name, x, k, s):
    global bad; ok = (float(x) >= up(k)) if s > 0 else (float(x) <= lo(k)); bad += not ok; print('  %-22s %s %.7f   certified %.7f  margin %.1e  %s' % (name, '<=' if s > 0 else '>=', float(x), up(k) if s > 0 else lo(k), abs(float(x) - (up(k) if s > 0 else lo(k))), 'ok' if ok else 'BAD'))
fl = lambda x: float(x.mid())
A = pre('certificate_a.py', '# ------------------------------------------------------------------ 3.')
print('program A'); Jh = A['Jh']
for n, x, k in (('J', Jh, 'J'), ('Delta', A['Dl'], 'Delta'), ('c0/J', A['cc'], 'c0/J'), ('e/J', A['ee'] / Jh, 'e/J'), ('g/J', A['gJ'] / Jh, 'g/J')): contains(n, x, k)
for n, x, k, s in (('Gamma', fl(A['Go']), 'Gamma', -1), ('Gamma_e', fl(A['Ge']), 'Gamma_e', -1), ('khat', A['kl'].lower(), 'khat', -1), ('c_D', A['cD'].lower(), 'c_D', -1), ('r0', A['r0'].upper(), 'r0', 1), ('c_P', A['cP'], 'c_P', 1), ('t_P', A['tPP'], 't_P', 1), ('t_M', A['tME'], 't_M', 1), ('t_C', A['tCu'], 't_C', 1), ('GPhiP', A['PhG'], 'GPhiP', 1),
   ('int rho beta1', A['IRb'], 'int rho*beta1', 1), ('int rho int alpha', A['IRalp'], 'int rho*int_alpha', 1), ('int rho alpha(l-s)/2', A['IRal'], 'int rho*alpha*(ell-s)/2', 1), ('int rho alpha', A['IRa'], 'int rho*alpha', 1)): side(n, x, k, s)
cut = '# ---------------- 5. averages'; B = pre('certificate_b.py', cut); print('program B'); Jb = B['Jb']
for n, x, k in (('J', Jb, 'J'), ('Delta', B['DJ'] / Jb, 'Delta'), ('c0/J', B['c0J'] / Jb, 'c0/J'), ('e/J', B['eJ'] / Jb, 'e/J'), ('g/J', B['gJ'] / Jb, 'g/J')): contains(n, x, k)
for n, x, k, s in (('Gamma', B['Gam'], 'Gamma', -1), ('Gamma_e', B['Gae'], 'Gamma_e', -1), ('khat', B['kL'], 'khat', -1), ('c_D', B['cDl'], 'c_D', -1), ('r0', B['r0U'], 'r0', 1), ('c_P', B['cPu'], 'c_P', 1), ('t_P', B['tPu'], 't_P', 1), ('t_M', B['tMu'], 't_M', 1), ('t_C', B['tCu'], 't_C', 1), ('GPhiP', B['PGu'], 'GPhiP', 1),
   ('int rho beta1', B['Irb'], 'int rho*beta1', 1), ('int rho int alpha', B['IrA'], 'int rho*int_alpha', 1), ('int rho alpha(l-s)/2', B['Iral'], 'int rho*alpha*(ell-s)/2', 1), ('int rho alpha', B['Ira'], 'int rho*alpha', 1)): side(n, x, k, s)
print('RESULT compare: %s' % ('every pad is valid' if bad == 0 else '%d BAD' % bad)); sys.exit(0 if bad == 0 else 1)
