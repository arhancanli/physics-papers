# The splitting of 2s(1/2) and 2p(1/2) in a no-pair Dirac model of hydrogen with quantised radiation field

Arhan Canli

| file | content |
|---|---|
| `splitting-2s-2p-dirac-no-pair.pdf`, `splitting-2s-2p-dirac-no-pair.tex` | the paper (version 1, 25 December 2026) and its source |
| `programs/` | programs that test formulas and single steps; reference logs in `programs/logs/`, longer runs in `programs/logs/long/` |
| `verify.sh` | runs all programs, and four controls that must fail |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Home of this folder: https://github.com/arhancanli/physics-papers/tree/main/splitting-2s-2p-dirac-no-pair

The proofs were made by AI systems; no human specialist has checked them.

## The question

Dirac's equation gives the hydrogen levels 2s(1/2) and 2p(1/2) exactly the same energy. In 1947 Lamb and Retherford found that in nature
2s(1/2) lies slightly higher, and Bethe explained the difference in the same year by the coupling of the electron to the quantised
electromagnetic field. The leading term is (alpha^5/(3 pi)) log(1/alpha) m c^2, where alpha is the fine-structure constant. The calculations
are perturbation theory; what is left out is not estimated. Can the leading term be proved from a Hamiltonian that contains Dirac's levels?

## What the paper proves

Model: one Dirac electron in the field of an infinitely heavy point nucleus, confined to its states of positive energy (the positive spectral
subspace of the Dirac operator with the Coulomb field), coupled to photons in the Coulomb gauge with energies below a cutoff Lambda that is a
fixed multiple of m c^2. Without the photons the energies are exactly those of Dirac.

1. Theorem 1.1. For alpha < alpha_0(Lambda) there are numbers E and unit vectors close to the atomic states without photons (distance at most
   C log(1/alpha)^(-1/2)) which are approximate eigenvectors with an error of at most C alpha^5 log(1/alpha)^(1/2) m c^2, and
   E(2s1/2) - E(2p1/2) = (alpha^5/(3 pi)) log(1/alpha) m c^2 + O(alpha^5 log(1/alpha)^(1/2)) m c^2,
   E(2p3/2) - E(2p1/2) = (alpha^4/32) m c^2 + O(alpha^5 log(1/alpha)^(1/2)) m c^2.
   So 2s(1/2) lies above 2p(1/2), and 2p(3/2) lies above both.
2. Corollary 1.2. Every other choice of such numbers and vectors gives the same energies up to the error above, which is smaller than the
   splitting. This says what a level means in a system whose spectrum has no gaps.
3. Corollary 1.3. An electron that starts in the sum of 2s(1/2) and 2p(1/2) moves up and down with the frequency of the splitting (beats),
   through any fixed number of periods if alpha is small enough.
4. Remark 1.4. The same holds with the projection of the free Dirac operator. There the two levels coincide without photons only up to
   O(alpha^5).

## What is not shown

- The model has no electron-positron pairs: no vacuum polarisation, no Thomson scattering. It is defined in the Coulomb gauge only, and the
  projection depends on the field of the nucleus.
- alpha_0 is not computed. It is not shown that the value 1/137 of nature is covered.
- The next term, of order alpha^5, is not determined; by a formal calculation it depends on the model. The theorem
  gives no number in MHz.
- That pairs change only the term of order alpha^5 is known from perturbation theory. It is not proved in the paper.
- The cutoff is fixed. The coefficient 1/(3 pi) does not depend on it, the error terms do.
- The levels are approximate eigenvectors, not resonance poles. Life times are not computed.

A paper on the same question for an electron without spin (Pauli-Fierz Hamiltonian):
https://github.com/arhancanli/physics-papers/tree/main/splitting-2s-2p-hydrogen

Closest earlier work: Arai (1990, 2011, 2012) derived 2s above 2p rigorously from an effective Hamiltonian; Bach, Froehlich and Sigal (1998)
expanded resonance energies for a cutoff that is fixed in atomic units; Lieb and Loss (2002), Matte and Stockmeyer (2010) and Koenenberg,
Matte and Stockmeyer (2011) studied no-pair Hamiltonians with quantised field (stability, localisation, ground states). Section 1.7 of the
paper compares.

## How to run the programs (this does not verify the proofs)

No step of the proofs rests on a computer calculation. The programs test formulas and single steps in floating point.

| program | what it does |
|---|---|
| `nopair_sum.py` | one-photon part of the splitting in the model, exact Dirac states, full factor exp(ikx), sum over states (dots in Figure 1) |
| `green_functions.py` | the same quantity by a different method without common code (squares and triangles in Figure 1); also the part of the negative-energy states, which the model leaves out |
| `compare.py` | reads the logs of these two programs, compares them and fits the slope |
| `one_photon.py` | overlaps and vertex corrections of the dressed electron at order alpha |
| `identities.py` | exact identities of the proof on small matrices |

    shasum -a 256 -c SHA256SUMS               # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh verify.sh                              # PY=/path/to/python3 selects the interpreter; about 1.5 minutes, about 180 MB

The script runs each of the four calculating programs a second time with a deliberate mistake (option `--control`), for instance a
polarisation vector that is not orthogonal to k. These controls must fail.
Expected last line: `ALL CHECKS PASSED (formulas and single steps, not a proof)`. Running the programs rewrites the logs; differences in the
last digits change the checksums of the logs. The logs in `programs/logs/long/` come from
`nopair_sum.py` and `green_functions.py` with the arguments LAM alpha1 alpha2 ..., for example
`python3 -B green_functions.py 0.3 0.0176777 0.0125` (some minutes, at most 200 MB).
The paper compiles with `tectonic splitting-2s-2p-dirac-no-pair.tex` or any recent LaTeX.
