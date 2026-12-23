# Long-range d-wave pair order for repulsive electrons on weakly coupled plaquettes with one localised electron each

| file | content |
|---|---|
| `main.pdf`, `main.tex` | the paper and its source |
| `programs/` | the programs, see below |
| `logs/` | reference output |
| `verify_all.sh` | runs everything, with the controls |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files |

## What the paper proves

Electrons with real hopping and repulsive interactions only, on a cubic lattice of square plaquettes. Each plaquette has one more electron, confined to two extra sites. For every sufficiently small fixed coupling lambda between plaquettes the ground state has off-diagonal long-range order of pairs (in the sense of C. N. Yang), uniformly in the volume (in the average over all ground states), and the pair field changes sign under a quarter turn. With exactly one localised electron on each plaquette the same holds for temperatures up to lambda^2/20.

## Limits

- The model is designed for the proof and finely tuned; it is not a model of a material. The sum of two potentials must have one value exactly, another potential must lie in a window of width 0.18 lambda^2.
- The plaquettes hold on average exactly one electron per site. The potentials alternate between neighbouring plaquettes. Nothing is said about systems with a changed number of carriers.
- The lattice of plaquettes has flux pi through every square, and the hopping between plaquettes is not that of nearest neighbours on a square or cubic lattice.
- The threshold for lambda exists but is not computed; it is astronomically small.
- No uniqueness of the ground state, no stiffness, no Meissner effect. Nothing is said about superconductors known in nature.
- The proof quotes one theorem (Gaussian domination) from the paper in the folder `pair-order-triangles`; the part needed for theorem (a) is checked in Lean there. Everything else is proved in the paper, not in a proof assistant.
- The earlier paper in the folder `pair-order-plaquettes` already has long-range order of pairs that are d-wave on each plaquette, with on-site repulsion only: in three dimensions for blocks of two plaquettes, in two dimensions for blocks of sixteen. Section 1.5 says what is different here.
- No human specialist has examined the proof. The programs check finite statements only.

## Programs

| program | statement | kind |
|---|---|---|
| `block_a.py` | Proposition 3.2 (one block) | proof, ball arithmetic |
| `block_b.py` | Proposition 3.2 and the energies in Lemma 2.1 | proof, exact polynomials and ball arithmetic |
| `constants.py` | Lemma 6.6, Lemma B.1 | ball arithmetic |
| `two_blocks.py` | two blocks with all electrons, compared with Lemma 6.2 | test, floating point |
| `domination_test.py` | the quoted Theorem 4.2 on small tori | test, floating point |

Python 3.11 or newer; tested with numpy 2.5.4, scipy 1.18.1 and python-flint 0.9.0. In this folder:

    shasum -a 256 -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh verify_all.sh python3        # two to three minutes, below 300 MB; last line: ALL VERIFIED

The paper compiles with `tectonic main.tex` or any recent LaTeX.

## Author, licence, use of AI

Arhan Canli. Paper and programs: CC BY 4.0, see `LICENSE`.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
