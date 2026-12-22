"""Check 1: parity rule, number of ground states, complete spectrum with spin on the smallest clusters.

Part A  Lemma 3.2 and Lemma 3.3 against a direct reordering of all Majorana operators, tori up to 6 x 6.
Part B  all 4096 levels of H + mu S^z for six sites, in the space of the spins and orbitals, against
        three flavours of fermions with the parity rule.  mu is generic, so this also checks that a fermion has spin 1.
Wrong variants (one-flavour parity rule, spinless fermions) must fail.
"""
import itertools
import os
import sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from models import Lattice, gauge_product, perm_sign, pf_sign, spin_matrix

ok = True


def verdict(text, good):
    global ok
    ok &= bool(good)
    print(("  ok      " if good else "  FAILED  ") + text, flush=True)


def matching_parity(lat, A, kind):
    """p(u): vacuum value of the product of i s_b c_{b+} c_{b-} over a perfect matching, s_b = sgn A(b+, b-)."""
    N, order, z = lat.N, [], 1
    for (j, k, a, kd) in lat.bonds:
        if kd == "o" or (kd == "h" and a == 1):
            order += [j, k]
            z *= 1j * np.sign(A[j, k])
    z *= perm_sign(order) * (1j) ** (-(N // 2)) * (-1) ** (N // 2) * pf_sign(A)
    return int(round(z.real))


def part_a():
    print("A  parity rule and count of physical vortex-free vacua")
    bad = wrong = cases = 0
    for L1, L2 in itertools.product(range(1, 7), repeat=2):
        lat = Lattice("star", L1, L2)
        sgn = (-1) ** (lat.N // 2)
        for x in (0.5, 1.0, 1.7, 2.5):
            for chi in (1, -1):
                phys = {1: 0, 3: 0}
                for f in itertools.product((0, 1), repeat=2):
                    u = lat.star_field(chi, f)
                    A = lat.matrix(u, 1.0, x)
                    p = matching_parity(lat, A, "star")
                    d1, d3 = gauge_product(lat, u, A, 1), gauge_product(lat, u, A, 3)
                    phys[1] += d1 == 1
                    phys[3] += d3 == 1
                    bad += (d1 == 1) != (p == 1) or (d3 == 1) != (p == sgn)              # product of the chi_t is 1 here
                    wrong += (d3 == 1) != (p == 1)
                    cases += 1
                odd = L1 * L2 % 2
                want3 = 3 if x < 3 ** .5 else 4
                want1 = (1 if odd else 3) if x < 3 ** .5 else (0 if odd else 4)
                bad += phys[3] != want3 or phys[1] != want1
    verdict("star lattice: %d gauge fields; three flavours: 3 vacua per chirality on every torus for x < sqrt 3, 4 for x > sqrt 3" % cases, bad == 0)
    verdict("control: the one-flavour rule fails for three flavours (%d of %d cases)" % (wrong, cases), wrong > 0)
    bad = wrong = cases = 0
    for L1, L2 in itertools.product(range(2, 7), repeat=2):
        lat = Lattice("honey", L1, L2)
        for J in (1, -1):
            n1 = n3 = 0
            for f in itertools.product((0, 1), repeat=2):
                u = lat.honey_field(J, f)
                A = lat.matrix(u, J, 0, 0.2)
                d1, d3 = gauge_product(lat, u, A, 1), gauge_product(lat, u, A, 3)
                bad += d3 != d1 * (-1) ** (L1 * L2)
                wrong += d3 != d1
                n1 += d1 == 1
                n3 += d3 == 1
                cases += 1
            odd = L1 * L2 % 2
            bad += n3 != (1 if odd and J == -1 else 3) or n1 != (1 if odd and J == 1 else 3)
    verdict("honeycomb: %d gauge fields; three flavours: 3 vacua, except 1 for J = -1 and L1 L2 odd" % cases, bad == 0)
    verdict("control: the one-flavour rule fails for three flavours (%d of %d cases)" % (wrong, cases), wrong > 0)


def fermion_levels(lat, J, Jo, kappa, mu, rule=3, spins=(1, 0, -1)):
    out = []
    for u in lat.gauge_classes():
        A = lat.matrix(u, J, Jo, kappa)
        e = np.linalg.eigvalsh(1j * A)
        e = e[lat.N // 2:]
        modes = np.concatenate([e + mu * m for m in spins])
        levels, count = np.array([-1.5 * e.sum()]), np.array([0])
        for w in modes:
            levels, count = np.concatenate([levels, levels + w]), np.concatenate([count, count + 1])
        parity = gauge_product(lat, u, A, rule)
        if parity == 0:
            parity = 1                                                    # a zero mode: both parities have the same levels
        out.append(levels[(count % 2 == 0) == (parity == 1)])
    return np.sort(np.concatenate(out))


def part_b():
    print("B  complete spectra on six sites (4096 levels of spins and orbitals)")
    mu = 0.3713
    star, k33 = Lattice("star", 1, 1), Lattice("honey", 3, 1, shear=1)
    for name, lat, J, Jo, kappa, want in [("star 1x1, J'=1", star, 1, 1.0, 0, 6), ("star 1x1, J'=0.6", star, 1, 0.6, 0, 6),
                                          ("star 1x1, J'=-1", star, 1, -1.0, 0, 2),
                                          ("honeycomb, 3 cells, J=1, kappa=0.23", k33, 1, 0, 0.23, 3),
                                          ("honeycomb, 3 cells, J=-1, kappa=0.23", k33, -1, 0, 0.23, 1)]:
        e0 = np.linalg.eigvalsh(spin_matrix(lat, J, Jo, kappa, 0.0))
        mult = int(np.sum(e0 < e0[0] + 1e-8))
        e = np.linalg.eigvalsh(spin_matrix(lat, J, Jo, kappa, mu))
        diff = lambda **kw: float(np.max(abs(e - fermion_levels(lat, J, Jo, kappa, mu, **kw))))
        good, one, spinless = diff(), diff(rule=1), diff(spins=(0, 0, 0))
        verdict("%-38s E0 = %.6f, multiplicity %d (expected %d); levels with spin agree to %.0e" % (name, e0[0], mult, want, good),
                good < 1e-9 and mult == want)
        verdict("%-38s controls: one-flavour rule off by %.2f, spinless fermions off by %.2f" % ("", one, spinless), one > .01 and spinless > .01)


part_a()
part_b()
print("RESULT check_spectrum", "OK" if ok else "FAILED")
sys.exit(0 if ok else 1)
