# Condensate and insulator in one Hamiltonian: a machine-checked proof for the Bose-Hubbard model

Author: Arhan Canli. Date: 25 December 2026 (version 3); versions 1 and 2: 23 December 2026.

The Bose-Hubbard model describes bosons that hop on a lattice and repel each other when they share a site. We consider it on the periodic
cubic lattice (Z/L)^3 with exactly one particle per site, hopping amplitude 1 and repulsion U, and prove:

* for 0 < U <= 5.5 and L >= 30000 every ground state has more than 30 per cent of its particles at momentum zero (a Bose-Einstein condensate);
* for U >= 468 and L >= 2 no one-particle state holds more than 2 particles, and the charge gap and the gap at fixed particle number are at
  least U - 170 (a Mott insulator).

The complete proof has been checked in Lean 4 with Mathlib; it uses only the three standard axioms. The paper gives it also in ordinary mathematics.

Not shown: anything for 5.5 < U < 468 (numerically the transition is near U = 29.3), a single critical point, superfluid flow, positive
temperature, other densities or dimensions. That large U gives a phase with a gap was known, and so was the method used for it (the
Kirkwood-Thomas expansion in the form of Yarotsky and of Datta and Kennedy); see Section 2.5 of the paper.

No human specialist has reviewed the text. A specialist should read first the definitions in `lean/BoseHubbard/Plain.lean`, and Sections 2.5
and 4 of the paper.

## Files

| | |
|---|---|
| `two-phases.pdf`, `two-phases.tex` | the paper and its source (compiles with `tectonic two-phases.tex`, or with pdflatex run three times) |
| `lean/` | the formal proof; `lean/README.md` says how to read and to check it in about half an hour |
| `SHA256SUMS` | check sums; `shasum -a 256 -c SHA256SUMS` |

Programs: https://github.com/arhancanli/physics-papers

## Changes

Version 3 (25 December 2026): references added and corrected; no change of results. Versions 1 and 2 said that we had found no earlier
machine-checked proof that one quantum many-body Hamiltonian has two different phases at the same density. There is one: K. Misaki,
https://github.com/takkyu2/square-xxz-lean, 22 December 2026 (doi:10.5281/zenodo.25539691), for hard-core bosons at half filling on the square
lattice with a repulsion between nearest neighbours. We have read its statements, not its proofs. The model of this paper, bosons with
on-site repulsion on the cubic lattice, is a different one.

Version 2 (23 December 2026): the work of S. Farhat, M. Lemm, D. Périce and S. Petrat on the mean-field functional (arXiv:2612.31448) is cited. Nothing else has changed.

Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.

## Licence

Text: Creative Commons Attribution 4.0 (CC BY 4.0). Folder `lean`: Apache License 2.0. See `LICENSE`.
