# Almost every uniform spin-1/2 ring with at least five sites has no two equal energy gaps

Paper: `no-equal-gaps-in-spin-chains.pdf` (source `no-equal-gaps-in-spin-chains.tex`), version 2, 2 January 2027.

**The question.** Proofs that an isolated quantum system comes to rest use a condition: no two pairs of energy levels have the same distance. For uniform (translation invariant) chains with couplings of short range this was a conjecture (Huang and Harrow, arXiv 1907.13392, Conjecture 2; Pilatowsky-Cameo and Choi, arXiv 2409.07516, Conjecture S1): it should hold for all couplings except a set of measure zero.

**The answer.** It is true for rings of N qubits for every N >= 5 and every range k >= 2, and for the same rings with 2^m states per site. For qubits with couplings between neighbours only it fails for all couplings on the rings N = 3 and N = 4 and on the 2 x 2 torus. The theorems of the two papers concern large systems and are untouched by these small exceptions. "Almost every" is meant for the real coefficients of the local term h: for given N and k the exceptional set is the zero set of a polynomial.

**Version 2.** Version 1 (1 January 2027) proved this for prime N, and for N = 6 and 8. Version 2 has every N >= 5. For N = 11 to 32, and for the enumeration up to N = 52, a second program written separately gives the same results. New are: a coupling of neighbouring Z's that separates the many equal levels of the free chain at second order, a proof that it does not mix them, a short proof that the property passes to products of site spaces, the exception of the 2 x 2 torus, and the statement on coming to rest for every N. For odd N >= 45 and even N >= 54 the proof uses no computer. The table of time variances of version 1 is not repeated.

**What is not shown.** No time scale. Rest is not heat: a quantity settles at its long-time mean, which is shown to be the thermal value only for most starts at infinite temperature. "Almost every" says nothing about one given chain; every chain with mirror symmetry (so the Heisenberg chain and the Ising chain in any uniform field), every chain with a real matrix h, and the free chains are exceptions. Two or more dimensions, and three states per site for all N, stay open.

**Checks.** `./verify.sh` runs the programs in some minutes (Python 3 with numpy and python-flint, a C compiler; the ring of ten qubits needs about 400 MB, the other programs for which it was measured below 230 MB). `./verify.sh long` also runs the ring of ten qubits with the second program (up to ten minutes); its output is `programs/logs/certificate2_10.log`.

| program | what it does | part of the proof |
|---|---|---|
| `certificate.py`, `certificate2.c` | small rings, N <= 10: one good point, exact, modulo a prime; refuse the cases that must fail | yes |
| `enclosure.py` | from version 1: the same for N = 3, 4 with three-site couplings and N = 5 to 8, by enclosing the levels with exact integers | yes |
| `finite_sizes.py` | N = 11 to 32: enough partner levels, integers modulo a prime | yes |
| `finite_sizes2.py` | second program for N = 11 to 32: sums of sines compared exactly, another prime, other formulas | yes |
| `lemma_j.c` | N = 13 to 44, 46, 48, 50, 52: Proposition 7, all sign choices; N = 47 and a version that must fail as controls | yes |
| `lemma_j2.c` | second program for the same enumeration, plain loops; fails at N = 9 to 12 as it must | yes |
| `perturbation_check.py` | N = 12: second-order formula against the matrix, floating point | no |

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0, see `LICENSE`. Checksums: `SHA256SUMS`.
