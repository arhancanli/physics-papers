# Explicit gap bounds for a dimer model with positive ring exchange on the kagome lattice

| file | content |
|---|---|
| `kagome-dimers.pdf`, `kagome-dimers.tex` | the paper (version 1) and its source |
| `programs/` | two separately written programs, the comparison with the paper, `verify_all.sh` and reference logs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

The model: hard-core dimers on the kagome lattice on a torus of hexagons. Ring exchange around one hexagon moves n = 3, 4, 5 or 6 dimers with a positive amplitude t_n; a potential v_n may be added.

1. If v_n - t_n is linear in n, for example t = (4,3,2,1) without potential, the uniform superpositions of the coverings in the four topological sectors are exact ground states, and the gap in every sector is
   at least 4 times the smallest amplitude. For t = (3,2,1,0) it is at least 8/7.
2. In an explicit region of amplitudes and potentials the gap in every sector is bounded below, uniformly in the size of the torus, and the lowest levels of the four sectors differ by an amount that is exponentially small in the size.
   The region contains t_n = x^(n-3) without potential for 0.7388 <= x <= 1.3535, and equal amplitudes 1 with an energy |v_3| <= 0.6506 for each hexagon that carries three dimers.

## Limits

- All amplitudes are positive. In magnets with Heisenberg exchange the amplitudes of the simplest approximation alternate in sign. Nothing is proved for that case, and the kagome Heisenberg magnet stays open.
- Apart from the case of item 1 the lowest levels of the four sectors are in general not exactly equal on a finite torus. The proved bound for their splitting is useful only from a certain size, for example 20 x 20 hexagons at x = 0.8 and thousands near the ends of the window (Table 1).
- The ends of the windows are limits of the proof, not of the dimer liquid.
- The case of equal amplitudes was solved by Misguich, Serban and Pasquier in 2002. The method is the expansion of Kirkwood and Thomas (1983). That a gap survives small perturbations was known from general theorems; new are the explicit numbers and the exact ground states of item 1,
  as far as a limited search of the literature shows.
- No human specialist has reviewed the proof, and nothing is formally verified.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 logs        # seconds: reference logs against the paper
    sh verify_all.sh python3             # runs everything again; last line: ALL VERIFIED

Measured on 24 December 2026 for one complete run of the script on a laptop with other work on it: 4 minutes 21 seconds (3 minutes 17 seconds of processor time), at most 137 MB of memory; `spins.py` 167 s, `dimers.py` 93 s, the two controls less than 1 s each.

`spins.py` uses one two-valued variable per hexagon, exact fractions and integer arithmetic with directed rounding. `dimers.py` finds the dimer coverings of small tori by backtracking and uses 50-digit decimal numbers.
`cases.py` is the list of the models in Table 1. Both programs diagonalise the model on 3 x 4 and 4 x 4 hexagons (floating point, a test and not part of the proof). With the argument `control` each program tries three altered, false statements and must refuse them.

The paper was compiled with tectonic (`tectonic kagome-dimers.tex`).
