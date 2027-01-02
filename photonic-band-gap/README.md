# Complete photonic band gaps in explicit three-dimensional crystals: a computer-assisted proof

| file | content |
|---|---|
| `photonic-gap.pdf`, `photonic-gap.tex` | the paper (version 1) and its source |
| `figures/` | the two figures and the programs that draw them (not part of the proof) |
| `programs/` | the two proof programs, the coefficient files, the lists of cubes, the reference logs and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

Three dielectric functions eps(x) on R^3 are given by formulas. They are smooth, periodic (face-centred cubic lattice, cubic lattice
constant a) and have the symmetry of diamond; 1/eps is a trigonometric polynomial with 5 or 10 integer parameters. For each of them
Maxwell's equations have a complete band gap: no wave with a frequency in the interval below propagates, in any direction and polarisation.

| crystal | bound for eps | gap in units of omega a/(2 pi c) | relative width |
|---|---|---|---|
| A | 1 <= eps <= 12 | (0.4638, 0.5127) | 10.0 % |
| B | 1 <= eps <= 12 | (0.5045, 0.6000) | 17.2 % |
| C | 1 <= eps <= 5.76 | (0.6372, 0.6650) | 4.2 % |

For every wave vector outside the reciprocal lattice exactly two bands lie below the gap. (At wave vector 0 there are three
eigenvalues 0, from the constant fields.) A gap remains if 1/eps is changed at every point by a factor between 1-t and 1+t, periodic or
not, with t <= 0.099 (A), 0.171 (B), 0.042 (C).

## Limits

- The profile of eps is smooth. These are mathematical examples, not models of a fabricated structure with two materials and a sharp
  interface. The diamond lattice of spheres studied by Ho, Chan and Soukoulis in 1990 is not treated.
- Nothing is said about the widest possible gap or the lowest possible index contrast. The coefficients come from a numerical search.
- Nothing is proved about localised states, losses, dispersion or finite samples.
- That periodic Maxwell operators can have gaps was known: N. Filonov (Comm. Math. Phys. 240 (2003) 161-170) constructed piecewise constant
  coefficients with this property; we have read only the abstract. The method of enclosing eigenvalues on a set of wave vectors is
  due to V. Hoang, M. Plum and C. Wieners in two dimensions (2009); H. Behnke, V. Hoang and M. Plum described the strategy in three
  dimensions in 2008. A two-page note of 2009 on the three-dimensional problem by Behnke, Brown, Hoang and Plum could not be read by us.
- Covering the zone by cubes with a second-order test is also done by A. Itin (arXiv:2611.32789v2, 14 December 2026), in floating point and for
  finite plane-wave models; the paper does not present it as a proof for Maxwell's equations.
- No human specialist has reviewed the proof or the programs. The programs check finite inequalities only; that these imply the
  theorem is proved in the text, and this part has to be read.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 4 quick     # crystal A with both programs and the controls
    sh verify_all.sh python3 4 all       # all three crystals; last line: ALL VERIFIED

On one core of a laptop computer the job list `quick` takes about 5 minutes and `all` about 20 minutes. The work is cut into small pieces; after an interruption start the same command again. `programs/README.md` says which piece
proves which condition of the paper.

A C++17 compiler with 128-bit integers (GCC or Clang) and LAPACK are needed for program 2.
