# Fractional Hall conductance, charge 1/2 and abelian braiding for lattice bosons with Kapit-Mueller hopping

| file | content |
|---|---|
| `fractional-charge.pdf`, `fractional-charge.tex` | the paper and its source |
| `programs/` | programs for the numbers in Section 10, controls, reference logs, and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Two companion papers are in the same place, https://github.com/arhancanli/physics-papers, and this paper uses their results:

- folder `torus-degeneracy`: exactly two ground states with total Chern number 1, and a uniform spectral gap for this lattice model.
- folder `laughlin-contact-gap`: the gap of the continuum contact interaction on the torus, on which the lattice gap rests. That proof is computer-assisted. Neither paper has had an external human review.

## What the paper proves

Bosons on an L1 x L2 torus of the square lattice, Kapit-Mueller hopping, on-site repulsion of any strength U (hard core included), flux phi per cell, filling 1/2 (two flux quanta for one particle), every twist of the boundary conditions. L is the shorter side. "Error below any power" means: smaller than C_k L^(-k) for every k, with constants that depend on phi only and are not computed.

1. Without a gap, 0.008 <= phi <= 0.496: every single ground state has a Hall conductance above a positive constant that depends on phi only.

With the gap of the companion papers, 0.008 <= phi <= 0.47 and L >= 9/sqrt(pi phi):

2. The two ground states are locally indistinguishable, with an error below any power of L. The density is phi/2 at every site, with such an error.
3. Each ground state has Hall conductance 1/2 (in units of q^2/h) at every twist, up to an error below any power of L.
4. A dressed flux quantum along a segment makes an excitation of bounded energy. Nothing changes away from the two ends. The charge without its boundary fluctuations is sharp: the ground-state value plus 1/2 around one end, minus 1/2 around the other. The errors are below any power of the distance to the ends.
5. The operator that carries one end once around the other gives an extra factor -1. The excitation cannot be made by operators that act away from a curve around one end.

Two smaller statements concern a missing particle (charge 1, two quasi-holes at one point) and a counting identity for one quasi-hole.

## What was known

The excitation, its charge and the loop phase are the constructions of Bachmann, Bols, De Roeck and Fraas (Phys. Rev. B 101, 085138, 2020). They assume a uniform gap and local indistinguishability. For electrons in the continuum at filling 1/3, two preprints of D. Goel (15 and 20 December 2026, doi 10.5281/zenodo.25250139 and 10.5281/zenodo.25442593) state a gap, Hall conductance 1/3, fractional charge and, in the second, indistinguishable ground states and an exchange phase. We know them by their abstracts only and have not checked their proofs. This paper treats a different case, lattice bosons with hopping and on-site repulsion at filling 1/2, and proves local indistinguishability for this model, given the gap of the companion papers. The point is that the zero-energy states depend holomorphically on the twist, which excludes one state with Hall conductance 1 and one with 0. We have found no earlier proof of these properties for an interacting chiral lattice model with a proved gap; our search was limited.

## Limits

- Items 2 to 5 rest on the gap of the companion papers, which is computer-assisted and has had no external human review.
- The exchange phase of two excitations is not proved. The full turn -1 leaves +i or -i.
- "Charge 1/2" is a statement on flux insertions, not on the quasi-hole in Laughlin's wave function. For the quasi-hole there are numbers and a counting identity only.
- "Abelian anyons" is meant in the sense of the full turn -1 only.
- The flux insertion is the dressed (quasi-adiabatic) one.
- The statements are asymptotic. No size is given from which they hold, and no value on a finite torus is claimed to be exact.
- Not shown: stability under perturbations, a classification of the excitations, anything about electrons, Coulomb forces or real materials.
- No external human review of this paper; the proofs were checked by AI systems only.

## How to repeat the numbers

Python 3.10 or newer with numpy, and a C compiler for one part. The programs illustrate the theorems; no proof uses them.

    shasum -a 256 -c SHA256SUMS                       # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3                 # everything: two to four minutes
    sh programs/verify_all.sh python3 controls        # one part

The last line must begin with `RESULT verify_all PASS`.

## Author, licence, use of AI

Arhan Canli, 23 December 2026. Paper and programs: CC BY 4.0, see `LICENSE`. Programs: https://github.com/arhancanli/physics-papers

Version 2 (23 December 2026): two preprints of D. Goel are quoted in their versions of 23 December 2026. No theorem, proof, constant or program has changed.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.

No external human review yet. Corrections are welcome.
