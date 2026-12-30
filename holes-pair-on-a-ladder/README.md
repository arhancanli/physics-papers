# Two holes bind in the two-leg t-J ladder: a computer-assisted proof for every even length L >= 12

Paper: `holes-pair-on-a-ladder.pdf` (source `holes-pair-on-a-ladder.tex`), 30 December 2026.

**The question.** Remove two electrons from an antiferromagnet. Do the two holes stay together, held by the magnetic exchange alone, although hopping is the largest energy? For the two-leg ladder numerical work has said yes since 1992.

**The result.** For the standard t-J ladder (hopping t on the legs, t_r on the rungs, exchange with full spin flips J_leg and J_rung, the usual term -n n'/4 included) the binding energy 2E(1) - E(0) - E(2) of two holes, with the lowest energies over all spin states, has these lower bounds, the same for every even length L >= 12 of the ring:

| | t_r/t | J_leg/t | J_rung/t | binding/t at least |
|---|---|---|---|---|
| (A) | 1 | 0.30 to 0.50, every value | 2 J_leg | 0.0946 at 0.30, 0.1702 at 0.35, 0.2435 at 0.40, 0.3153 at 0.45, 0.3865 at 0.50, linear between |
| (B) | 1 | 0.5 | 0.5 | 0.0366 |
| (C) | 1.1 | 0.5 | 0.605 | 0.1470 |
| (C) | 1.2 | 0.4 / 0.5 | 0.576 / 0.72 | 0.1307 / 0.2529 |
| (C) | 1.4 | 0.4 / 0.5 | 0.784 / 0.98 | 0.0537 / 0.1653 |

The rows (B) and (C) have the couplings 4t^2/U and 4t_r^2/U with U = 8t (J_leg = 0.5) or U = 10t (J_leg = 0.4); the rows (A) do not come from a Hubbard ladder. These are numbers for the t-J model. For the Hubbard ladder itself nothing is proved, and at the couplings of (B) exact diagonalisation on 6 rungs finds no binding in it (-0.007 t, against 0.308 t in the t-J model), see below. The condition L >= 12 belongs to the theorem: on 4 rungs one of the two separate bounds behind row (B) is false.

**What it does not say.**
- It is about a ladder, not about a plane, and about two holes, not about a density of holes. It does not show superconductivity.
- Nothing is proved for the Hubbard ladder. The t-J model is only its strong-coupling form, and the three-site terms of the same order t^2/U are left out. At U = 8t to 10t this matters: on a ring of 6 rungs with equal hopping and U = 8t exact diagonalisation gives a binding of 0.31 t in the t-J model, 0.21 t with the three-site terms, and none in the Hubbard ladder (Table 2 of the paper).
- In the ladder material Sr14Cu24O41 the rungs have the weaker exchange: J_leg = 130 meV and J_rung = 72 meV from neutrons (Eccleston et al., arXiv:cond-mat/9711053), a ratio of about 0.8 from Raman scattering (Gozar et al., arXiv:cond-mat/0108507); we read the abstracts. The theorem needs J_rung >= J_leg.
- Four holes: only numbers. On ladders of 6 and 8 rungs exact diagonalisation gives E(4) + E(0) - 2E(2) between 0.24 t and 0.74 t, so there two pairs repel each other. This is not proved.

**Earlier work.** Binding of two holes at small J/t alone is not new. D. Goel proved it in December 2026 for all sufficiently large U in the plane and in three dimensions, without a value for the coupling (doi:10.5281/zenodo.25442552). C. Kremer proved it by computer on an infinite strip of weakly coupled Hubbard rings at U/t = 3/2 (12 December 2026, doi:10.5281/zenodo.25124466). On the square lattice two holes are proved to bind at named couplings with Ising exchange, with weak spin flips and in the Falicov-Kimball limit (folders `two-holes-binding`, `two-holes-spin-flips`, `two-holes-falicov-kimball` of this collection). Exact solutions exist for ladders with special couplings (Bose and Gayen 1998) and with Ising exchange (Nielsen 2023). T. Kmecl proved a uniform gap for the ladder without holes with a transfer operator along the legs, the tool we use too (5 December 2026, doi:10.5281/zenodo.24870932). We found no earlier proof for the standard ladder at a named J/t (searches of 30 December 2026; HAL and OpenAlex were not searched).

**How it is proved.** (1) The energy without holes grows with the length and must drop out exactly. A hole cuts the magnet into an open piece; reflections at cuts that never touch a hole compare this piece with the closed ladder of the same length. (2) What remains near one hole is a finite problem on 4 to 6 rungs. (3) For two holes an operator that removes two electrons acts on the exact, unknown ground state; the expectation values are bounded by the same reflections. (4) The finite problems are inequalities between matrices, checked by two programs.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing is verified in a proof assistant.

## How to run the programs (this does not verify the parts proved by hand)

    sh programs/verify.sh python3 OUTFOLDER      # about 20 minutes; numpy, scipy, python-flint; up to 1.5 GB for the certificate B_0.50

The last line must be `RESULT ALL PASSED`. Six damaged certificates inside the script must be refused by both programs.

| file in `programs` | content |
|---|---|
| `program_a.py` | program A: interval arithmetic (Arb), basis of coupling paths |
| `program_b.py` | program B: ordinary basis, double precision with bounds for the rounding errors |
| `certificates/*.npz` | the matrices Y, X, B, W and the numbers for each point; arrays only |
| `cert_io.py`, `same_b.py`, `controls.py`, `verify.sh` | reading, equality of B at both ends of an interval, damaged certificates, complete run |
| `su2lib.py`, `pair.py`, `ring.py`, `cone.py` | floating-point guesses for check (C1), and the list of paths used to unpack a certificate |
| `search` | the optimiser that found the certificates; not part of the proof |
| `tests` | exact diagonalisation, the tests of Section 7 and the comparison with the Hubbard ladder; outputs in `tests/logs`; not part of the proof |
| `logs` | outputs of a complete run of `verify.sh` |

Tests (floating point, not part of the proof; start them in `programs/tests`): `python3 rings2.py 8` gives the last column of Table 1; `python3 rings2.py hub` and, written separately, `python3 hub.py 6` give Table 2 (about ten minutes each). The others need the two C++ programs: `c++ -O2 -std=c++17 -o tjed tjed.cpp; c++ -O2 -std=c++17 -o tjgen tjgen.cpp`; then `python3 rptest.py` (reflections), `PYTHONPATH=.. python3 break1.py ../certificates/A_0.35-0.40_at_0.40.npz` and `sh four_holes.sh`.

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
