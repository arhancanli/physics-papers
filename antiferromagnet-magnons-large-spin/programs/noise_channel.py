"""Two boson modes with added classical noise n_1, n_2: the output entropy is at least G(n_1)+G(n_2) (24 input states, floating point).
The noise is written as an attenuator followed by an amplifier, with their Kraus operators, in a space with 22 levels for each mode."""
from math import *
import numpy as np
G = lambda x: (1+x)*log1p(x)-x*log(x) if x > 0 else 0.
def kraus(g, D):
    K = []
    for j in range(D):
        A = np.zeros((D, D))
        for m in range(j, D): A[m-j, m] = exp(.5*(lgamma(m+1)-lgamma(j+1)-lgamma(m-j+1)))*g**(-(m-j)/2)*(1-1/g)**(j/2)
        K.append(A)
    B = []
    for j in range(D):
        A = np.zeros((D, D))
        for m in range(D-j): A[m+j, m] = exp(.5*(lgamma(m+j+1)-lgamma(j+1)-lgamma(m+1)))*(1-1/g)**(j/2)*g**(-(m+1)/2)
        B.append(A)
    return K, B
rng = np.random.default_rng(5); D = 22; worst, tr = 9., 1.
for n1, n2 in ((.3, .1), (.4, 0.), (.05, .05)):
    ks = [kraus(1+n1, D), kraus(1+n2, D)]
    for trial in range(8):
        d = [1, 2, 3, 4][trial % 4]; psi = np.zeros((D, D)); psi[:d, :d] = rng.normal(size=(d, d))
        if trial == 6:
            psi[:] = 0
            for j in range(8): psi[j, j] = (-.4)**j                     # two-mode squeezed vacuum
        psi /= np.linalg.norm(psi); rho = np.einsum('ab,cd->abcd', psi, psi)
        for mode in (0, 1):
            for ops in ks[mode]:
                new = np.zeros_like(rho)
                for A in ops:
                    if np.abs(A).max() < 1e-12: continue
                    new += np.einsum('ia,abcd,jc->ibjd' if mode == 0 else 'ib,abcd,jd->aicj', A, rho, A, optimize=True)
                rho = new
        w = np.linalg.eigvalsh(rho.reshape(D*D, D*D)); w = w[w > 1e-15]; tr = min(tr, w.sum()); worst = min(worst, -(w*np.log(w)).sum()-G(n1)-G(n2))
print('least (output entropy - G(n_1) - G(n_2)) = %.2e, least trace %.8f' % (worst, tr))
print('RESULT ok' if worst > -1e-6 and tr > 1-1e-6 else 'RESULT FAIL')
