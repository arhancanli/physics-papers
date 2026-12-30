# Long-range order of d-wave electron pairs in simple three-dimensional arrays of repulsive Hubbard plaquettes, in the limit of vanishing coupling

Paper: `dwave-order-simple-plaquettes.pdf` (source `dwave-order-simple-plaquettes.tex`), 30 December 2026.

**The question.** Two holes on a square of four sites with on-site repulsion U bind into a d-wave pair if U is below 4.58 times the hopping (known since 1996 and 2006). Do the pairs of many weakly coupled squares order over long distances?

**The result.** There are two arrays, with nothing but hopping and one repulsion U:
- (A) squares at the points of the cubic lattice, equal sites of neighbouring squares joined by one weak hopping t';
- (B) stacked checkerboard planes, weak hopping t' in the planes and s t' between them, 1/4 <= s <= 7/8.

With 3/4 electrons per site the ground state has long-range order of d-wave singlet pairs for all 0.1 <= U <= 4.58 (A) and all 0.1 <= U <= 2.6 (B), **if t' goes to zero before the size goes to infinity**. In (A), and in (B) with s = 1/2, this holds also at temperatures up to a constant times t'^2. At a fixed small t' nothing is proved for the model itself; there order is proved, uniformly in the size, only if a pair field of size C t'^4 is added by hand. This is not spontaneous order.

**Why.** The pairs are a quantum magnet. Everything hangs on the ratio D(U) of the repulsion of neighbouring pairs to twice their hopping. We compute D(U) with proven error bounds and find D < 1 in the ranges above. D is so close to 1 because one virtual state, with three electrons on each of two neighbouring squares, carries more than 99.98 per cent of the hopping, and this state alone would give D = 1 exactly.

**What it does not say.**
- The coupling vanishes first. For a fixed t' without a field nothing is proved for these arrays in the infinite system.
- One density, 3/4 (for (A) also an interval around it of unknown width). Every density between 1/2 and 1 is reached only with a designed link due to O. Moriarty.
- Equal weak bonds in (B), s = 1, are not covered.
- The squares are built into the lattice. This is not the Hubbard model with equal hopping on all bonds and not a model of a material.
- Order in the sense of Yang; no Meissner effect, no stiffness.
- The corollary on a single plane (U from 0.1 to 2.6) rests on a theorem of K. Misaki, 24 December 2026, whose formal proof we did not check.

**Earlier work.** The model of pairs and the phases: Tsai and Kivelson 2006; Yao, Tsai and Kivelson 2007. Certified D(U) for the link in the plane: X. Huang, 27 December 2026. Order at a *fixed* small coupling, for other arrays: O. Moriarty, 27 December 2026 (two dimensions, a link with D = 0); K. Misaki, 29 December 2026 (designed arrays, two and three dimensions); S. Cao and D. Goel, December 2026. Order for vanishing coupling in the plane at one U: OpenRSI Foundation. The method, and the case of blocks of three squares: our papers `pair-order-doped` and `pair-order-repulsion-tree`. Section 1.3 of the paper says who did what.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing is verified in a proof assistant. The programs check finite statements; that these imply the theorems is proved in the paper.

## How to run the programs

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 [OUTFOLDER]     # about six minutes, one thread, below 300 MB

The last line must be `RESULT ALL PASSED`. Tested with Python 3.12, numpy 2.5.4, scipy 1.18.1, python-flint 0.9.0, matplotlib 3.11.2 on macOS (arm64). The script waits while the computer is busy (`guard.py`).

| file in `programs` | content |
|---|---|
| `square_a.py` | program 1 for one and two squares: ball arithmetic, orbitals of the ring, exact rational matrices; whole intervals of U, table, links of one strength, designed link |
| `square_b.py` | program 2 for two squares: site basis, both squares with all electrons, double precision with pads |
| `binding.py` | program 2 for one square: all levels, exact characteristic polynomials; the end of the binding |
| `infrared_a.py`, `infrared_b.py` | the magnet of pairs: double precision with a pad; integers with directed rounding |
| `links_scan.py` | all 65535 links of one strength, double precision |
| `compare.py` | compares the tables of the two programs |
| `test_two_squares.py` | two further computations of D, one of them from energies at finite t' |
| `test_lemma.py` | random test of Lemma 4.3 and of the uniqueness of the ground state |
| `figure.py`, `verify.sh`, `guard.py` | figures, script, test whether the computer is free |
| `logs` | outputs of the script |

Controls that must be refused, inside the script: the planar link beyond U = 2.6347 (both programs), U beyond the end of the binding (both programs), layers with coupling ratio 4, a damaged table of weights, a table with a hole.

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
