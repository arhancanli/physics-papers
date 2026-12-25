# The leading logarithm of the splitting of the 2s and 2p levels of hydrogen in non-relativistic quantum electrodynamics

Arhan Canli

| file | content |
|---|---|
| `splitting-2s-2p-hydrogen.pdf`, `splitting-2s-2p-hydrogen.tex` | the paper (version 1, 25 December 2026) and its source |
| `programs/` | small programs that test formulas and single steps; reference logs in `programs/logs/` |
| `verify.sh` | runs all programs, and two controls that must fail |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Home of this folder: https://github.com/arhancanli/physics-papers/tree/main/splitting-2s-2p-hydrogen

The proofs were made by AI systems; no human specialist has checked them.

## The question

In the Schroedinger theory of the hydrogen atom the levels 2s and 2p have exactly the same energy. Lamb and Retherford measured a small
difference in 1947, now called the Lamb shift, and Bethe
computed it in the same year from the coupling of the electron to the quantised electromagnetic field. The
leading term is proportional to alpha^5 log(1/alpha). The calculation is perturbation theory in second order; what is left out is not
estimated. Can the leading term be proved from a Hamiltonian?

## What the paper proves

Model: one electron without spin, an infinitely heavy point nucleus, the Pauli-Fierz Hamiltonian with photon energies below a cutoff Lambda
that is a fixed multiple of m c^2, no dipole approximation, no infrared cutoff. alpha is the fine-structure constant, and alpha < alpha_0(Lambda).

1. Theorem 1.1. There are numbers E_2s, E_2p and unit vectors close to the atomic states without photons (distance at most
   C log(1/alpha)^(-1/2)) which are approximate eigenvectors with an error of at most C alpha^5 log(1/alpha)^(1/2) m c^2, and
   E_2s - E_2p = (alpha^5/(3 pi)) log(1/alpha) m c^2 + O(alpha^5 log(1/alpha)^(1/2)) m c^2. So 2s lies above 2p.
2. Corollary 1.2. The spectrum is a half line and contains every energy above that of the ground state (this is well known).
   The corollary says what a level means there: every
   other choice of such numbers and vectors gives the same energies up to the error above, which is smaller than the splitting.
3. Corollary 1.3. An electron that starts in the sum of 2s and 2p moves up and down with the frequency of the splitting (beats), through any
   fixed number of periods if alpha is small enough.

## What is not shown

- No spin, hence no fine structure. In nature the level 2p(3/2) lies above 2s; the model does not contain this. No relativistic terms,
  no vacuum polarisation.
- alpha_0 is not computed. It is not shown that the value 1/137 of nature is covered.
- The next term, of order alpha^5, is not determined. The theorem gives no number in MHz.
- The cutoff is fixed. The coefficient 1/(3 pi) does not depend on it, the error terms do.
- The levels are approximate eigenvectors, not resonance poles. Life times are not computed.

Closest earlier work: Arai (1990, 2011, 2012) derived 2s above 2p rigorously from an effective Hamiltonian; Bach, Froehlich and Sigal (1998)
expanded resonance energies for a cutoff that is fixed in atomic units. Section 1.7 of the paper compares.

## How to run the programs (this does not verify the proofs)

No step of the proofs rests on a computer calculation. The programs test formulas and single steps in floating point.

| program | what it does |
|---|---|
| `formulas.py` | constants: 2 alpha/(3 pi), the Coulomb kernel in momentum space, 1/(3 pi), the matrix element -3/4 |
| `dressed_identities.py` | the algebra of Section 3 with two photon modes |
| `dipole_sum.py` | second-order perturbation theory in the dipole approximation; slope against log(1/alpha) (squares in Figure 1) |
| `sturm.py` | Bethe logarithms of 2s and 2p and the width of 2p by a Laguerre series |
| `multipole_sum.py` | second-order perturbation theory with the full factor exp(ikx) (dots in Figure 1) |

    shasum -a 256 -c SHA256SUMS               # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh verify.sh                              # PY=/path/to/python3 selects the interpreter; less than a minute, about 130 MB

The script runs `dressed_identities.py` and `dipole_sum.py` a second time with a deliberate mistake: the polarisation vectors of the photons
are not orthogonal to k. These two controls must fail.
Expected last line: `ALL CHECKS PASSED (formulas and single steps, not a proof)`. Running the programs rewrites the logs; differences in the
last digits change the checksums of the logs. The paper compiles with `tectonic splitting-2s-2p-hydrogen.tex` or any recent LaTeX.
