# Stable polynomials and convexity of the energy in the particle number for lattice bosons with on-site repulsion

| file | content |
|---|---|
| `stable-bosons.pdf`, `stable-bosons.tex` | the paper (version 3) and its source |
| `programs/` | two test programs, `verify_all.sh`, reference logs and a README of its own |
| `lean/` | the formal proofs in Lean 4, with a README and a licence (Apache 2.0) of its own |
| `LICENSE` | CC BY 4.0, for everything except `lean/` |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

E(N) is the lowest energy of N bosons.

1. For the Bose-Hubbard model on every finite graph, with hopping amplitudes >= 0, arbitrary real site energies and arbitrary on-site repulsion U_x between 0 and infinity: E(N+1) + E(N-1) >= 2 E(N). This follows from a stronger inequality at every imaginary time, N d_N^2 >= (N+1) d_(N-1) d_(N+1). The convexity is strict if the graph is connected and the U_x are finite and not all zero.
2. No hypothesis can be dropped: there are examples with attraction, with repulsion between neighbours (a star with four sites) and with hopping of the other sign (four sites). They are proved by hand and enclosed by exact arithmetic.
3. The same for hard cores with a neighbour coupling of at most twice the hopping amplitude (|Delta| <= 1), with a sharp range, and for bosons on the line with contact repulsion in any trap.
4. An inequality for pair amplitudes. On tori the condensate density is at least 2^(-1/2) times the local pair amplitude between the ground states with N-2 and N particles.
5. The condensate decreases when the repulsion grows, for two bosons on every torus and for any number of bosons if all hopping amplitudes are equal (for example two sites). In general this is open.
6. Remove particles from the ground state on a torus coherently at momentum zero, d of them per site. Then no other momentum is macroscopically occupied in the state that is left: each holds at most (rho - d)/d particles, for every volume, where rho is the density before the removal. Nothing follows for the ground state itself.

Checked in Lean 4, for finite U_x: the two inequalities of item 1, on every finite graph, connected or not. The energies belong to temperature zero, and the stronger inequality is a statement at one imaginary time, not about thermal states. Hard cores (U_x = infinity), the case of equality, strict convexity and items 2 to 6 are not part of this formal proof. All files were compiled again from the published sources and replayed with leanchecker; the theorems named here, with everything they use, were also accepted by nanoda, a proof checker written in Rust independently of Lean's kernel.

## Limits

- Nothing is proved about atoms or electrons, about dilute gases in two or three dimensions, or about thermal states. Convexity is false in general for electrons in the field of fixed charges (Di Marino, Lewin, Nenna, arXiv:2409.08632).
- The preservation of stability in item 3 (hard cores) is the theorem of Suzuki and Fisher (1971) after a rotation of the spins; for Delta = -1 it is due to Borcea, Braenden and Liggett. Strict convexity in item 1 uses the two-copy method of Misaki and D'Ambrosio.
- Item 4 is an implication. It does not prove condensation.
- For finite repulsion on connected graphs, convexity in the strict form is not new: it is stated in our papers in the folders `bose-hubbard-transition` and `bose-hubbard-two-phases`. In a short search of the literature we found no earlier proof of the inequality at imaginary time or of the inequality for pair amplitudes.
- The proof has not been reviewed by a human specialist.

## How to verify

Python 3.10 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3             # about a minute; last line: ALL VERIFIED

The theorems are proved on paper; the programs test items 1 to 5 and enclose the examples. The Lean proof is independent of the programs; `lean/README.md` says how to compile it. The paper compiles with `tectonic stable-bosons.tex` or any recent LaTeX.

## Author, licence, use of AI

Arhan Canli, version 3, 23 December 2026. Paper and programs: CC BY 4.0, see `LICENSE`; Lean files: Apache 2.0, see `lean/LICENSE`.

Version 3 (23 December 2026): the folder `lean` and Sections 6.2 and 10 of the paper are new. Section 6.2 is item 6. Section 10 says what has been checked in Lean and gives a simpler proof of the convexity for finite U_x. The other theorems and proofs, the constants and the programs have not changed.

Version 2 (23 December 2026): the Lee-Yang theorem for fermions of C. Rayudu, T. Misawa, A. Zhao and J. Takahashi (arXiv:2609.23942) is cited. No theorem, proof, constant or program has changed.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
