# Non-Abelian exchange of fluxes in a designed chiral spin model: proof, error bounds and stability

Paper: `exchange-of-fluxes.pdf` (source `exchange-of-fluxes.tex`), 30 December 2026.

**The question.** In a two-dimensional superconductor with chiral pairing, every vortex should carry half of a fermion mode, a Majorana zero mode. If two distant vortices are exchanged, the nearly degenerate states should be rotated by exp(±(π/4) γ₁γ₂), so that the order of two exchanges matters. This was predicted by Read and Green (2000), Ivanov (2001) and Kitaev (2006). Can it be proved for a concrete Hamiltonian?

**The result.** The model is a designed, exactly soluble spin model on the square lattice with four states per site, one-site and nearest-neighbour two-site terms of norm 1/2, and conserved Z₂ fluxes, which play the role of the vortices.
- The ground states carry no flux; a state with N fluxes lies at least N/50 higher; there are three ground states on large tori.
- 2n distant fluxes have 2^(n-1) nearly degenerate states for each of the four holonomies.
- Two fluxes are exchanged by hops: switch one bond off, turn on and off a field on one site together with a four-site trap, switch the bond on. Afterwards the Hamiltonian is what it was. The states are rotated by exp(±(π/4) γ₁γ₂), up to a phase, with explicit errors, as a parallel transport and as a time evolution. Neighbouring exchanges do not commute.
- The fermions of the model, a lattice p_x - i p_y superconductor, have at most one level per vortex below the bulk gap, for every arrangement of the vortices and also while they move.
- Without computed constants: the gap, the near-degeneracy and the exchange (up to a phase) survive sufficiently weak static perturbations of short range, if the fluxes are far apart and, for perturbations that move fluxes, held by sufficiently strong pinning terms.

**What it does not say.**
- The model is not a material. It breaks time reversal explicitly and has no spin rotation symmetry.
- The explicit bounds say something about the exchange only from a flux distance of 48 lattice constants (parallel transport) and 50 (time evolution, about 8 million units of time per hop).
- The phase of the exchange is not computed, and the sign in the exponent is not related to the sense of rotation.
- It is not known how weak the perturbation has to be, nor how strong the pinning. This theorem was tested numerically only for perturbations that are quadratic in the fermions and conserve the fluxes; for interactions and for perturbations that move fluxes there is only the proof.
- Nothing is said about freely moving fluxes in a perturbed model, about positive temperature, noise or the honeycomb model, and nothing about a quantum computer.

**Earlier work.** The hop is a variant of a protocol of Wang and Principi (arXiv:2306.11092). Exchange theorems for non-Abelian anyons are known for models with commuting terms (quantum doubles; Levin-Wen models, Bols and Kjær, arXiv:2603.01936). That the braided category of anyons does not change along gapped paths was proved in an abstract setting by Ogata (arXiv:2106.15741) and, under other conditions, by Cha, Naaijkens and Nachtergaele (arXiv:1804.03203). Section 1.6 of the paper says what each of these gives. We found no earlier proof of the exchange rule for a chiral lattice model with non-commuting terms (searches of 30 December 2026).

**How it is proved.** The square of the one-particle Hamiltonian minus 1 is a sum of plaquette operators; those without flux are nonnegative, each one with flux has one negative eigenvalue. This gives the gap for all positions and motions. The rotation of the zero modes has determinant 1, which fixes the relative minus sign. The cost of a flux comes from reflection positivity and two polynomials. For perturbations: local operators act on the degenerate states as numbers, so the curvature that a perturbation produces is a number, and the exchange can change only by a phase.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing is verified in a proof assistant.

## How to run the programs (this does not verify the parts proved by hand)

    python3 -m pip install -r programs/requirements.txt
    bash programs/verify.sh python3 OUTFOLDER     # everything, about seven minutes, one thread, below 300 MB, C++17 compiler for one of the tests

The last line must be `RESULT ALL PASSED`. The stored outputs are in `programs/logs`.

| file | content |
|---|---|
| `programs/blocks_a.py`, `blocks_b.py` | exact arithmetic, two separately written programs: characteristic polynomials of the plaquette blocks (Lemma 2.1); program b also checks the identity (2.3) |
| `programs/certificates_a.py`, `certificates_b.py`, `data/` | exact arithmetic, two separately written programs: polynomials, moments and trial vector (Sections 4.3 and 4.4) |
| `programs/controls.py` | three wrong inputs that both certificate programs must refuse |
| `programs/design.py` | how the data were found (not trusted, not needed) |
| `programs/distances.py` | from which distance the bounds say something |
| `programs/count_levels.py` | number of levels in the gap for many arrangements |
| `programs/spin_levels.py`, `full_space.py`, `full_space_exchange.py` | the spin model in its full space against free fermions; exchange by hops |
| `programs/lattice.py`, `exchange_fermions.py`, `exchange_hops.py`, `time_evolution.cpp` | exchange in the one-particle picture; time evolution |
| `programs/weights_energy.py`, `stability_test.py` | tests of two lemmas and of the exchange under perturbations |
| `programs/check_paper.py`, `verify.sh` | comparison with the numbers in the paper; all runs |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
