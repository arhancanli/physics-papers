# Coexistence of crystalline and off-diagonal long-range order in a quantum lattice model

| file | content |
|---|---|
| `supersolid.pdf`, `supersolid.tex` | the paper (18 pages) and its source |
| `programs/` | the programs for the computer-assisted steps, tests, reference logs and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

The model: bosons on the simple cubic lattice at half filling, at most 2S per site, with nearest-neighbour hopping that has the matrix elements of a
spin operator, nearest-neighbour repulsion, and an on-site potential of degree four. In spin language this is the Heisenberg
antiferromagnet with easy-cone single-ion anisotropy.

1. For S = 5/2 and S = 3 (cubic lattice) with explicit parameters, the ground state has density-wave order and off-diagonal long-range order.
   There are pure phases in which both symmetries are broken, so the coexistence is not only a mixture of a crystal and a superfluid. The same holds at all temperatures up to
   1/20 (S = 5/2) and 1/5 (S = 3) in units of the exchange constant. For S = 4 and S = 9/2 it holds for the ground state on the square lattice.
2. For a related family with large spin (S >= 11 in one explicit case in three dimensions) the proof needs no computer.
3. With on-site and nearest-neighbour repulsion only (S = 3/2), the same holds in every dimension d >= 3000.

This is a lattice supersolid in the sense of Matsuda and Tsuneto and of Liu and Fisher. For the magnet it is Neel order
along a tilted axis (about 46 degrees from the z axis in mean-field theory). For a mean-field model coexistence was proved by A. Suto (2009).

## Limits

- The method is that of Dyson, Lieb and Simon (1978). A specialist may regard the theorems as a consequence of it. We found no earlier proof of
  coexistence for a model with short-range interactions, but the search was limited.
- The filling is commensurate. There is no result away from half filling, and none on condensed vacancies or interstitials.
- The hopping amplitude is that of a spin operator, not that of the Bose-Hubbard model.
- In three dimensions a quartic on-site term is needed, and it does a good part of the work. For S = 5/2 it contains an attractive three-body term.
- Long-range order is proved, not superflow: there is no lower bound on the superfluid density.
- Nothing is proved about solid helium, dipolar gases or any system in the continuum.
- The proof has not been reviewed by a human specialist. The programs check finite inequalities only; that these imply the theorems is proved in the
  text, and this part has to be read.

## How to verify

Python 3.12 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3             # about five minutes; last line: ALL VERIFIED

Two programs that share no code check the criterion of Theorem 1.1, and a third checks the numbers in the proofs of Theorems 1.2 and 1.3.
Controls with wrong data must be refused. The paper compiles with `tectonic supersolid.tex` or any recent LaTeX.

## Author, licence, use of AI

Arhan Canli, 22 December 2026. Paper and programs: CC BY 4.0, see `LICENSE`. Link: https://github.com/arhancanli/physics-papers

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
