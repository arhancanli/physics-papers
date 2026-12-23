# d-wave pair correlations up to polynomial distances in a designed lattice of weakly coupled Hubbard plaquettes with repulsion only

| file | content |
|---|---|
| `dwave-fixed-coupling.pdf`, `dwave-fixed-coupling.tex` | the paper and its source |
| `programs/` | the programs for the three computer-assisted steps, controls, two tests, and a README of its own |
| `logs/` | reference output of all parts |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

Electrons hop on a periodic three-dimensional lattice of square plaquettes, three plaquettes per block, with real hopping strengths 1 (inside a plaquette), lambda^2 (inside a block), lambda^3 and alpha lambda^3 (between blocks), and the same repulsion U on every site. Nothing else is in the model.

Let U be one of 1/2, 1, 3/2, ..., 9/2 (or in an open set described in the paper), Q any power, and the density strictly between 2/3 and 5/6 electrons per site (or, by the particle-hole map, between 7/6 and 4/3). There are lambda_0 > 0 and L_0 such that for every fixed lambda <= lambda_0, every ratio alpha within lambda^2 of one tuned number, and boxes of every size L >= L_0, the ground states at a chemical potential have d-wave pair correlations that stay above a positive constant, on average over cubes of side R and their positions, for all R <= min(L, lambda^-Q). The s-wave correlations between different blocks are at most a constant times lambda^2.

## Limits

- Nothing is proved about infinite distance. Q is fixed beforehand and lambda_0 depends on it. Long-range order is not proved, and so superconductivity is not proved.
- The lattice is designed for the proof. The model is not the uniform Hubbard model and not a model of a material.
- One ratio of two hopping strengths is tuned.
- Only the ground state, or temperatures below a tiny power of lambda.
- lambda_0 is not computed and extremely small: already for Q = 1 the present proof needs -log10(lambda) of at least 48000 because of one condition alone, and about 900000 because of another (Section 6.3).
- "d-wave" is the symmetry of one plaquette. The lattice has no quarter-turn symmetry.
- The hopping has to be real. The paper gives an example where the corresponding statement for the magnet fails with complex hopping.
- That weakly coupled plaquettes give a d-wave superconductor on doping was derived in theoretical physics by Tsai and Kivelson (2006) and by Yao, Tsai and Kivelson (2007). The paper does not prove it. The two-copy method is due to K. Misaki (preprint, December 2026). The search of the literature was limited.
- The text and the programs were written and checked by AI systems only. No human specialist has examined the proof. The programs check finite statements only; that these imply the theorem is proved in the text, and this part has to be read.

## How to verify

Python 3.12 or newer, a C and a C++17 compiler. In this folder:

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3             # about three minutes; last line: ALL VERIFIED

`programs/README.md` says which program belongs to which statement and how to run single parts. The paper compiles with `tectonic dwave-fixed-coupling.tex` or any recent LaTeX.

## Author, licence, use of AI

Arhan Canli. Paper and programs: CC BY 4.0, see `LICENSE`.

Version 2 (23 December 2026): the earlier work of C. Kremer on two-hole binding on a chain of four-site Hubbard rings (doi:10.5281/zenodo.25159312) is cited. No theorem, proof, constant or program has changed.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
