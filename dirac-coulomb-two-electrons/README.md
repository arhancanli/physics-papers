# Absence of bound states at the non-relativistic ground state energy in the two-electron Dirac-Coulomb model of helium-like ions at small fine-structure constant

Arhan Canli

| file | content |
|---|---|
| `dirac-coulomb-two-electrons.pdf`, `dirac-coulomb-two-electrons.tex` | the paper (version 1, 25 December 2026) and its source |
| `programs/` | small programs that check single steps; reference logs in `programs/logs/` |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The proofs were made by AI systems; no human specialist has checked them.

## The question

The simplest relativistic equation for the two electrons of helium adds two one-electron Dirac operators and the electric repulsion of the
electrons. A free Dirac electron can have energies above +mc^2 and below -mc^2. So one electron can go up in energy while the other one goes
down, and the total energy stays the same. Every bound state of the two electrons would therefore lie inside a continuum. Is there one or not?

## What the paper proves

Units: mc^2 = 1; alpha is the fine-structure constant; the nucleus is a fixed point with charge Z; no projection onto positive energies.

1. Theorem 2.1. For every fixed Z >= 1 and delta > 0 there is alpha_0 > 0 such that for alpha < alpha_0 there is no bound state with energy in
   [delta, 2 - alpha^2 (e_1 + delta)], where -e_1 is the second level of the non-relativistic ion. The energy that the non-relativistic theory
   gives to the ground state of helium lies in this window. The couplings are the true ones (repulsion = 1/Z of the nuclear attraction).
2. Theorem 2.3. N electrons have no bound state with |E| >= N, at any coupling.
3. Theorem 2.4. If both couplings are small, in any ratio, bound states can have energies near 0 or near +2, -2 only.
4. Theorem 2.5. At fixed Z alpha < sqrt(3)/2 the lowest two-electron level disappears for every sufficiently weak electron repulsion.

## What is not shown

- alpha_0 is not computed. The value 1/137 of nature is not covered.
- Energies near the ionisation threshold (excited levels), near 0 and near -2 are open.
- "Bound state" means a square integrable solution with one of three regularity conditions, see Section 2.2. For a point nucleus we know of no
  proof that the formal operator has only one self-adjoint realisation.
- Nothing is claimed about nature: in quantum electrodynamics the states of negative energy are filled. The projected (no-pair) operators that
  are used in practice avoid the problem, and nothing here speaks against them.
- The width in Section 10 (about 2.4e-15 eV, of order alpha^10 mc^2) is an estimate. An older remark in the literature gives the order
  Z^3 alpha^5 mc^2; Section 10.2 explains why we read this as a shift of the energy and not as a rate of decay.

## How to run the programs (this does not verify the proofs)

The proofs use no computer. The programs check single steps.

| program | what it does |
|---|---|
| `exact_vector.py` | exact rational arithmetic: the two-exchange vector of Section 7 by 16 x 16 matrices and by the closed form (7.5), at five points |
| `second_method.py` | the same vector by sums over free spinors (floating point) |
| `width_estimate.py` | the numbers of Section 10.1 (floating point, an estimate) |
| `pair_shift.py` | the width factor by a second method, and the energy shift by pairs of Section 10.2 (floating point) |
| `radial_amplitude.py` | the matrix element (9.4), by two integrals |
| `amplitude_limit.py` | its limit for small couplings against the vector of Section 7 (Table 1) |
| `amplitude_series.py` | a second program for the integral J(k), and formula (9.7) for large k |
| `windows.py` | the norm of Lemma 9.2 on a grid |
| `verify_all.sh` | runs all of them and writes `programs/logs/` (about three minutes, at most 200 MB of memory) |

    shasum -a 256 -c SHA256SUMS               # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh                 # PY=/path/to/python3 selects the interpreter

Expected last line: `ALL CHECKS PASSED (checks of single steps, not a proof)`. Running the programs rewrites the logs; small differences in the
last digits and in the memory figures change the checksums of the logs.
The paper compiles with `tectonic dirac-coulomb-two-electrons.tex` or any recent LaTeX.
