# Pair order from repulsion away from half filling: a scaling-limit theorem for coupled plaquettes

| file | content |
|---|---|
| `pair-order-doped.pdf`, `pair-order-doped.tex` | the paper (16 pages) and its source |
| `programs/` | the programs for the computer-assisted steps, tests, reference logs and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

The model is a Hubbard model on blocks of three square plaquettes. All hopping amplitudes are real: 1 on the edges of a plaquette, lambda^2 inside a block, lambda^3 and alpha lambda^3 between blocks. The same repulsion U acts on every site, U = 1/2, 1, 3/2, ..., 9/2.

1. With 3/4 electrons per site, in two and in three dimensions, the ground state has d-wave pair off-diagonal long-range order in the limit lambda to 0 first and then L to infinity, and also if lambda <= L^-9 (two dimensions) or L^-12 (three dimensions). This holds for an interval of alpha that contains [0.907, 0.998] and, for U <= 5/2, also alpha = 1.
2. In three dimensions, for one tuned value of alpha (between 0.998 and 1.005, depending on U), the ground state has this order at every density strictly between 2/3 and 5/6 electrons per site, in the same order of limits, and for odd L also if lambda <= L^-30.
3. The ground state of hard-core bosons with nearest-neighbour hopping on the cubic lattice has a condensate at every density strictly between 0 and 1, with a lower bound that does not depend on the volume.

## Limits

- Nothing is proved at a fixed lambda > 0 in the limit of infinite volume. The couplings between plaquettes go to zero before the size goes to infinity, or polynomially with it. The paper states the inequality that is missing (for bosons).
- The model is not the uniform Hubbard model and does not describe a material. The energies per pair are of order lambda^6, and for U = 2 the corrections are as large as the leading term already near lambda = 0.01.
- In the range of lambda covered by the theorems the electron system is, up to an error that vanishes with L, a finite magnet of hole pairs. The theorems do not establish a thermodynamic phase of the electrons.
- At densities other than 3/4 the ratio alpha is tuned to one number, which moves with lambda at finite lambda according to our tests.
- The word d-wave refers to the symmetry of one plaquette; the graph itself has no quarter-turn symmetry.
- In two dimensions only density 3/4 is proved here.
- That coupled plaquettes give a d-wave superconductor on doping has been known in physics since the work of Tsai and Kivelson (2006) and Yao, Tsai and Kivelson (2007). Order of the XY magnet at zero field is a theorem of Kennedy, Lieb and Shastry (1988).
- The treatment of the bosons follows the method of K. Misaki (preprint, December 2026), who treats two dimensions. The paper says which lemmas are his. Other preprints of December 2026 treat small densities in three dimensions. Our search of the literature was limited.
- The proof has not been reviewed by a human specialist. The programs check finite inequalities only; that these imply the theorems is proved in the text, and this part has to be read.

## How to verify

Python 3.12 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3             # two to four minutes; last line: ALL VERIFIED

Every computer-assisted statement is checked by two programs that share no code, and controls with wrong data must be refused. `programs/README.md` says which program belongs to which step of the paper.
The paper compiles with `tectonic pair-order-doped.tex` or any recent LaTeX.

## Author, licence, use of AI

Arhan Canli, 22 December 2026. Paper and programs: CC BY 4.0, see `LICENSE`.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
