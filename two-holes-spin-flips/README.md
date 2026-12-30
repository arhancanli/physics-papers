# Two holes bind in the anisotropic t-J model on the square lattice with weak quantum spin flips: a computer-assisted proof, uniform in the volume

Arhan Canli. Version 2, 30 December 2026: references added, no theorem changed. Version 1: 24 December 2026. Paper, programs and data: https://github.com/arhancanli/physics-papers

| file | content |
|---|---|
| `two-holes-spin-flips.pdf`, `two-holes-spin-flips.tex` | the paper and its source |
| `certificates/` | the 33 certificates for one hole, `c_LAMBDA_J.txt` |
| `data/pair_states.npz` | the 27 integer trial states for two holes |
| `programs/` | two chains of programs, the search program, tests, `verify.sh`, `requirements.txt` |
| `logs/` | reference outputs, see below |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

The model: hopping t = 1; exchange J_z (S^z_x S^z_y - n_x n_y / 4), with the density term; spin flips (J_perp/2) (S^+_x S^-_y + S^-_x S^+_y).
The box: any rectangle with sides of at least 130 sites, surrounded by spins fixed in the Neel pattern. E(n) is the lowest energy with n holes over all spin states.

Two holes bind: E(2) + E(0) - 2 E(1) <= -delta, with delta independent of the box, for all ratios J_perp/J_z from 0 to the maximum in this table.

| largest J_perp/J_z | J_z/t | delta/t |
|---|---|---|
| 0.02 | 0.52 to 0.7 | 0.14 |
| 0.05 | 0.68 to 1.2 | 0.13 |
| 0.1 | 1.15 and larger | 0.15 |
| 0.13 | 2 and larger | 0.09 |

The energy without holes grows with the volume and is not known. It cancels exactly, because every history with a hole splits into a part linked to the hole and a complete history without a hole.

## Limits

- The isotropic model has J_perp/J_z = 1, about eight times more than the largest value here. It is not treated, and neither is the Hubbard model.
- Two bound holes are not a superconductor. Nothing is proved about the symmetry or size of the pair, a density of holes, order or positive temperature. Larger clusters of holes are not excluded; for Ising exchange (J_perp = 0) they are proved at larger J_z/t in the earlier papers `hole-pairs-attract` and `hole-clusters`.
- The boundary is a fixed Neel pattern.
- That two holes can bind in a model with full quantum spin flips is not new: D. Goel proved it for the Hubbard model at very large repulsion (20 December 2026, doi:10.5281/zenodo.25442552). There J/t tends to 0 and the holes share a ferromagnetic droplet. Here J_z/t is fixed and the holes move through antiferromagnetic order. Older still, for another geometry: C. Kremer, binding of two holes on an infinite strip of Hubbard rings of four sites (12 December 2026, doi:10.5281/zenodo.25124466).
- The proof is on paper, with finite tables checked by computer. It is not formalised in a proof assistant, and no specialist from outside has reviewed it.

These sentences would be wrong or are not proved here: "holes pair in the Hubbard model"; "the isotropic model binds two holes at J/t = 0.5"; "the pair has a certain symmetry"; "this explains superconductivity".

## How to verify

Python 3.9 or newer with numpy and scipy, and a C++17 compiler (clang++ or g++). In this folder:

    shasum -a 256 -c SHA256SUMS                     # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh quick python3 c++         # 3 to 5 minutes, 200 MB; last line: ALL VERIFIED (quick)
    sh programs/verify.sh full python3 c++          # 30 to 60 minutes, 200 MB; last line: ALL VERIFIED (full)

| check | `quick` | `full` |
|---|---|---|
| rows of the certificates, chain 1 (directed rounding) | 5 of 33 computed; the final step READS all 33 from `logs/` | 33 of 33 computed |
| rows of the certificates, chain 2 (double precision) | not computed, read from `logs/` | 33 of 33 computed |
| trial states for two holes, chains 1 and 2 | computed | computed |
| final inequalities, controls, tests | computed | computed |

Only `full` repeats the proof. A step that does not end as stated, a missing compiler or a control that is not refused gives a last line `FAILED` and exit status 1.
Results go to `programs/out/`.

| program | role |
|---|---|
| `chain1/patterns.cpp` | the 2^24 patterns of the 24 sites around the hole, for (5.6) |
| `chain1/rows.cpp` | checks (4.5) for all configurations with directed rounding: tables T1, T2, T3 of Section 5 |
| `chain1/pair.py` | upper bound for two holes in integers and rational numbers, 80 pieces in J_perp/J_z (Section 6) |
| `chain1/final.py` | joins the bounds for all J_z/t (Section 7), rational numbers |
| `chain2/rows.py`, `chain2/pair.cpp` | the same bounds by separately written programs, final formulas in double precision |
| `search/search.cpp` | finds certificates; not part of the proof |
| `tests/` | exact diagonalisation of small boxes, variational energies of one hole, test of the counting lemma; `density_term.py` and `torus16.cpp` belong to two remarks in Sections 8.3 and 9 and are not run by `verify.sh` |

The proof rests on chain 1. Chain 2 is a check, not a second proof: its last steps are not rounded in a controlled way.

Logs. Every part of the stage `full` has been run and passed, part by part; as one single run without interruption the stage has not been carried out. `verify_quick.log` is the screen output of a complete run of
`verify.sh quick`. `chain1_rows.log`: all 33 certificates, chain 1. `chain2_rows.log`: all 33 certificates, chain 2, made before the comments and the form of the output line in `chain2/rows.py` were changed.
The other `chain1_*`, `chain2_*`, `control_*` files, `patterns`, `test_counts`, `test_one_hole_upper` and `test_boxes` are outputs of the steps of the quick run.
`test_boxes_11.log` (11 cases on small boxes), `test_density_term.log` and `test_torus16.log` come from separate, earlier runs of the programs in `tests/`; they are floating point and no part of the proof.
In `test_density_term.log` the lines "lam0 0.13 J [1.90,2.00]" lie outside the theorem: there the method gives no binding.

Controls that must be refused: a certificate with its value raised by 0.003; a damaged certificate; lower bounds lowered by 0.02; a missing certificate.

Format of a certificate. Line 1: two parameters of the search, J, lambda_0, kappa, e, ratio; the certified bound is epsilon = e + J. Then G(0) to G(80), one number per line; G(b) = 0 for b = 0, 1, 2, 3, 5, values that no set outside the list has. Then one line for each set of the list: the value u and the flipped sites as `x,y`, with the hole at `0,0`.

The paper compiles with `tectonic two-holes-spin-flips.tex` or any recent LaTeX.

## Licence and use of AI

CC BY 4.0, see `LICENSE`.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
