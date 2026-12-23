# Lemma 3.1 and the first step of a path, on the 16-dimensional Fock space of two orbitals and two species: the kernel of A has dimension 3, the gap is
# min(1-c, 2c^2), and C_c^2/g(c) A - B^+B >= 0 for B = a(w1)h(w2) + a(w2)h(w1).  usage: lemma.py [control]  (control: gap 1-c for every c)
import sys, numpy as np
Z, s, I = np.diag([1., -1]), np.array([[0, 1.], [0, 0]]), np.eye(2)
def mode(j):
    o = np.eye(1)
    for i in range(4): o = np.kron(o, Z if i < j else s if i == j else I)
    return o
a, h = [mode(0), mode(1)], [mode(2), mode(3)]; wrong = 'control' in sys.argv; bad = 0; worst = 0
for c in np.arange(1, 100)/100:
    g = 1-c if wrong else min(1-c, 2*c*c); C = 4*np.sqrt(1-c*c) + 2*np.sqrt(2-2*c); w = [np.array([1, 0]), np.array([c, np.sqrt(1-c*c)])]; A = 0
    al = [v[0]*a[0]+v[1]*a[1] for v in w]; et = [v[0]*h[0]+v[1]*h[1] for v in w]
    for x, y in zip(al, et): N = x.T@x + y.T@y - np.eye(16); A = A + N@N
    e = np.linalg.eigvalsh(A); bad += abs(e[:3]).max() > 1e-12 or abs(e[3]-g) > 1e-12
    B = al[0]@et[1] + al[1]@et[0]; K = np.linalg.eigvalsh(C*C/g*A - B.T@B)[0]; bad += K < -1e-10
if wrong: print(f'REFUSED: {bad} of 99 values of c' if bad else 'accepted'); sys.exit(1)
print(f'RESULT lemma: 99 values of c, violations {bad}'); sys.exit(int(bad > 0))
