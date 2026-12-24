# Screening of a spin 1/2 by a half-filled chain of electrons: finite local susceptibility at zero temperature for every antiferromagnetic coupling

| file | content |
|---|---|
| `kondo-screening.pdf`, `kondo-screening.tex` | the paper (version 1) and its source |
| `programs/` | three small programs for the numerical illustration (Section 18), reference logs, a comparison of the logs with the paper |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

The model: the lattice Kondo Hamiltonian. One spin 1/2 is coupled by an isotropic exchange J to one site of an infinite chain, or to the end of a half-infinite
chain, of electrons with nearest-neighbour hopping; half filling, one channel, no other interaction. For every antiferromagnetic J > 0, however small:

1. At temperature zero, in a field b that acts on the impurity spin alone, E(b) >= E(0) - C_J b^2, and the magnetisation of the spin is at most 4 C_J b.
   The impurity has no free moment and a finite local susceptibility. The same bound holds for long finite rings (length to infinity at fixed b).
2. Matrix elements of the spin between states of energy at most lambda above the ground-state energy are O(lambda).
3. The imaginary-time correlation of the spin at temperature zero is at most C/tau^2.
4. At positive temperature T times the local susceptibility tends to 0 as T -> 0.

## Limits

- The field acts on the impurity spin alone (local susceptibility). The impurity contribution chi_imp to the response in a uniform field is not treated.
- The finite susceptibility is a statement at temperature zero. A bound for the local susceptibility as T -> 0 is not proved, only that it grows more slowly than 1/T.
- The constant C_J is far too large. The exponential law of the Kondo temperature is not derived, neither as an upper nor as a two-sided bound.
- Not treated: Wilson ratio, specific heat, resistivity, uniqueness of the ground state, J < 0, other fillings, several channels, bands in two or three dimensions, real metals.
- The proof is on paper. It was checked internally; it has not been reviewed by a journal and is not verified by a proof assistant. The search for earlier work was limited.

Two ideas of Part I come from a public text by Y. Sultan Abylkairov on the Anderson impurity (Physics Commons, issue 6350, 24 December 2026), and the logarithmic
profile of Part II is the method of McBryan and Spencer (1977). The paper says what is taken and what is added.

## How to run the programs

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 logs        # seconds: reference logs against the paper
    sh verify_all.sh python3             # about a minute, below 100 MB: runs everything again; last line: ALL VERIFIED

| program | content |
|---|---|
| `blocks_one.py` | numerical renormalisation without the use of symmetries; low-energy blocks of the spin and magnetisation; controls J = 0 and J = -1 |
| `blocks_two.py` | the same quantities, written separately, with blocks of particle number and total z-spin |
| `small_chains.py` | exact diagonalisation of chains of 2 to 7 sites; test of the comparison with the frozen impurity, with a control that must fail |
| `check_paper.py` | compares the tables and numbers of the paper with the logs |

The programs use floating-point numbers without error bounds. They illustrate the theorems and are no part of the proofs.
The paper was compiled with tectonic (`tectonic kondo-screening.tex`).
