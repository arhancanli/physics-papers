# Energy at finite twist and many-body gaps in exactly flat bands with attraction

| file | content |
|---|---|
| `flat-band-twist.pdf`, `flat-band-twist.tex` | the paper (version 1) and its source |
| `programs/` | two independent programs, a third one for single blocks, tests, controls, reference logs and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

Electrons with an attractive on-site interaction U, projected to an isolated, exactly flat band with uniform pairing, at zero temperature,
on a torus of side L in d dimensions. rho is the filling of the band, theta the twist of the boundary conditions (flux theta/2 pi in units
of h/e).

1. The ground-state energy rises by at least c |U| rho (1 - rho) L^(d-2) dist(theta, pi Z^d)^2, with a constant c that does not depend on
   the volume and the filling. There is an upper bound of the same form. For bands with exponentially decaying projections, topological bands
   included, both hold up to an exponentially small error. For finite range the minima are exactly at the multiples of h/2e. This is a
   statement about the minima: h/2e is in general not a period of the energy in a finite volume.
2. At fixed particle numbers the ground state is unique (known under uniform pairing, Mielke 1993) and all other states lie at least
   c |U| / L^2 higher. All states of low energy have long-range pair order.
3. For bands built from orbitals on the vertices of a graph, the many-body gap equals the gap of a single pair, at every filling. With at
   least four vertices it is the second-lowest eigenvalue of the weighted graph Laplacian, and a broken pair is never lower. For bond
   lattices it is |U| (1 - cos(2 pi / L)) / (4 d^2). For d = 1 the bond lattice is the Creutz ladder with flux pi. For it the reduction of
   the pair sector to the ferromagnetic Heisenberg chain is due to Tovmasyan, Peotta, Torma and Huber (2016, arXiv 1608.00976). What is
   added here is the exact lowest energy of the states with broken pairs, for every graph, size and filling.
4. The equality also holds for every set of vectors if the band has only four states (Theorem 1.8). For more states it is a conjecture. It was
   not violated by 1,080 random examples with 5, 6 and 7 states, nor by one topological band with 9 and 16 states. Numerical searches for a
   counterexample covered 5 states and, thinly, 6 and 7.

## Limits

- The attraction is put in by hand and projected to the flat band. Nothing is said about where an attraction comes from. This is not a theory
  of magic-angle graphene.
- Uniform pairing, time reversal symmetry and conservation of the spin component S_z are assumed; the other bands are empty.
- Zero temperature only. No band width, no mixing with other bands, no critical temperature, no dynamics.
- The second derivative of the energy at zero twist is not ours. It was proved by others in August 2026 (arXiv 2608.26245 and 2608.27446).
- That the ground state is unique under uniform pairing is a theorem of Mielke (1993; J. Phys. A 32 (1999) 8411, arXiv cond-mat/9910385).
- The constants in items 1 and 2 are explicit but poor. In the example of Section 5.6 the curvature of the lower bound at zero twist, for a
  twist along one axis, is about 4000 times too small, and the bound on the gap about 9000 times.
- Item 3 uses the theorem of Caputo, Liggett and Richthammer (2010) without proving it.
- We did not find the bounds of items 1 and 2, nor the equality of the many-body and one-pair gaps for these projected models, nor Theorem 1.8
  in the literature in a short search. This does not show that they are new. The paper says which references were read only in part.
- No human specialist has reviewed the proofs. The programs illustrate the theorems on systems that are smaller than the sizes for which
  item 1 is stated; the proofs are in the text and have to be read.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 4           # 107 short runs, a few minutes; last line: ALL VERIFIED
