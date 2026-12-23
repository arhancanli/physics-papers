# Long-range order of phonon-bound electron pairs in a lattice model of Jahn-Teller molecules

| file | content |
|---|---|
| `phonon-pair-order.pdf`, `phonon-pair-order.tex` | the paper (version 2; the last section lists the changes) and its source |
| `programs/` | programs for the constants of one molecule, checks, controls, reference logs and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

Related papers: folders `pair-order-triangles` and `pair-order-plaquettes` of https://github.com/arhancanli/physics-papers.

## What the paper proves

A cubic lattice of identical molecules. Each molecule has three degenerate orbitals and five quantum Jahn-Teller modes (coupling g,
frequency omega, no bound on the number of phonons). The electrons repel each other (U) and have a Hund coupling (J). They hop between
neighbouring molecules with amplitude lambda, with flux pi through every square. The number of electrons per orbital is one.

1. If 0 <= 3J <= U and U/2 + J < (10/3) g^2/omega, and if g/omega is small enough, then for every small enough fixed lambda the pairs
   of different molecules have long-range order in three dimensions, uniformly in the volume, at all temperatures 0 <= T <= theta lambda^2.
2. The lowest energy over all particle numbers is attained at half filling, and at least one ground state with exactly this number of
   electrons has a macroscopic eigenvalue of the two-electron density matrix.
3. Both follow from a theorem for weakly coupled blocks whose state space may be infinite-dimensional. All steps are proved by hand.

## Limits

- The pairs exist on single molecules before the molecules are coupled. The coherence of the pairs is proved. This is not the mechanism
  of Bardeen, Cooper and Schrieffer in a metal.
- The thresholds for g/omega and lambda and the constants theta, m, c exist, but they are not computed.
- g/omega is small: weak coupling, phonons fast compared with the binding energy. U and J are at most of the order of g^2/omega.
- Flux pi, half filling and three dimensions are used in the proof. Nothing is shown about doping, a Meissner effect or a stiffness.
- The model is not a model of a material. It shares three orbitals and five modes with models for alkali-doped fullerides and differs
  from them in the points listed in Section 1.4.
- The numbers in Table 1 are in floating point. No proof depends on them.
- Formally verified (in Lean 4, with the paper in `pair-order-triangles`) is only the basic inequality, for finite-dimensional blocks at
  positive temperature on the full Fock space. No other part of this paper is, and the formal proof contains no phonon.
- No human specialist has reviewed the paper. The parts that most need a second reader are case II of Proposition 5.1 and Section 8.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 4           # a few minutes; last line: ALL VERIFIED

The programs check numbers and identities for one molecule. The theorems are proved in the text, which has to be read.
