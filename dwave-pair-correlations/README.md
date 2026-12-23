# d-wave pair correlations up to stretched-exponential distances in a designed lattice of weakly coupled Hubbard plaquettes with repulsion only

Version 3, 23 December 2026.

| file or folder | content |
|---|---|
| `dwave-fixed-coupling.pdf`, `dwave-fixed-coupling.tex` | the paper (version 3) and its source |
| `programs/` | the programs for the computer-assisted steps, controls, tests, and a README of its own |
| `logs/` | reference output of all parts |
| `version2/` | version 2 of the paper (PDF and source). Its theorem is not contained in version 3 and remains valid |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

Electrons hop on a periodic three-dimensional lattice of square plaquettes, three plaquettes per block, with real hopping strengths 1 (inside a plaquette), lambda^2 (inside a block), lambda^3 and alpha lambda^3 (between blocks), and the same repulsion U on every site. Nothing else is in the model. U is one of 1/2, 1, 3/2, ..., 9/2. alpha_*(U) is an explicit number near 1.

**Theorem 1.1.** Let 0 < delta <= 1, and let the density be strictly between 2/3 and 5/6 electrons per site (or, by the particle-hole map, between 7/6 and 4/3). There are a, lambda_0, w_0 > 0 and L_0 such that for every fixed lambda <= lambda_0, every alpha with lambda^(2-delta) <= alpha - alpha_* <= w_0, and boxes of every size L >= L_0, the ground states at a chemical potential have d-wave pair correlations that stay above a positive constant, on average over cubes of side R and their positions, for all R <= min(L, exp((alpha - alpha_*)^(-a))). The s-wave correlations between different blocks are at most a constant times lambda^2.

**Theorem 1.2.** For distances R up to 1/lambda and densities between 17/24 and 19/24, every lambda <= 10^-80 is allowed, with an explicit window for alpha and boxes of side L >= 110/lambda.

## How version 3 is related to version 2

| | window for alpha | distances | coupling | proof |
|---|---|---|---|---|
| version 2, Theorem 1.1 | abs(alpha - alpha_*) <= lambda^2 | up to lambda^-Q, any fixed Q | lambda <= lambda_0(Q), not computed | `version2/` |
| version 3, Theorem 1.1 | lambda^(2-delta) <= alpha - alpha_* <= w_0 | up to exp((alpha - alpha_*)^(-a)) | lambda <= lambda_0, not computed | version 3 |
| version 3, Theorem 1.2 | about 10^50 lambda^2 to 10^-40 (formula in the paper) | up to 1/lambda | every lambda <= 10^-80 | version 3 |

None of the three statements contains another one, and all three are valid. Versions 1 and 2 said that their proof needs lambda < 10^-48000, and because of a second condition about 10^-900000. These are necessary conditions of that proof, for its own window; they are not changed by version 3. The 10^-80 of Theorem 1.2 is sufficient. Version 1 differs from version 2 only by one citation.

## Limits

- Nothing is proved about infinite distance. Long-range order is not proved, and so superconductivity is not proved.
- The lattice is designed for the proof. The model is not the uniform Hubbard model and not a model of a material. Couplings of 10^-80 are far outside of physics.
- alpha must lie on one side of the number alpha_*(U), in a window: alpha > alpha_*, where second hole pairs on neighbouring blocks attract each other weakly. A separation of the pairs into two densities strictly between the empty and the full one is not excluded.
- a, lambda_0 and w_0 of Theorem 1.1 are not computed and extremely small. As the proof stands, a is below 1.7*10^-7, w_0 is below 10^(-2.9*10^7), and the distance exceeds 1/lambda only for lambda below about 10^(-7*10^7). At the upper end of the window the distance is a constant. At lambda = 10^-80 only Theorem 1.2 has a content.
- Only the ground state, or tiny temperatures.
- "d-wave" is the symmetry of one plaquette. The lattice has no quarter-turn symmetry.
- The hopping has to be real. The paper gives an example where the corresponding statement for the magnet fails with complex hopping.
- That weakly coupled plaquettes give a d-wave superconductor on doping was derived in theoretical physics by Tsai and Kivelson (2006) and by Yao, Tsai and Kivelson (2007). The paper does not prove it. The two-copy method is due to K. Misaki (preprint, December 2026). The search of the literature was limited.
- The text and the programs were written and checked by AI systems only. No human specialist has examined the proof. The programs check finite statements only; that these imply the theorems is proved in the text, and this part has to be read.

## What is certified by computer

Table 1, the classes of the cube, the path lengths and Proposition 5.3 (for the list of boxes that is used) are each checked by two separately written programs. The constants of Section 7, on which "every lambda <= 10^-80" rests, are proved in ball arithmetic by one program (`constants_ball.py`), written by an AI system that had no part in the paper; two further programs recompute them with 50 to 60 digits, without enclosures.

## How to verify

Python 3.12 or newer, a C and a C++17 compiler. In this folder:

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3             # about ten minutes; last line: ALL VERIFIED

The script ends with exit status 1 if a part fails or if Python is missing. `programs/README.md` says which program belongs to which statement and how to run single parts. The paper compiles with `tectonic dwave-fixed-coupling.tex` or any recent LaTeX.

## Author, licence, use of AI

Arhan Canli. Paper and programs: CC BY 4.0, see `LICENSE`.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
