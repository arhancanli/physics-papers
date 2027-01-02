# A circuit that behaves like one atom: order from a gap, and the lowest levels of two islands of lattice electrons with their own electromagnetic field

Paper: `a-circuit-that-behaves-like-one-atom.pdf` (source `a-circuit-that-behaves-like-one-atom.tex`), 2 January 2027.

**The question.** A superconducting circuit contains billions of electrons, and yet it can have a few sharp energy levels, like a single atom (Leggett 1980; Martinis, Devoret and Clarke 1985). Textbooks describe two islands that exchange pairs by one variable, the difference of the two phases, and by one Hamiltonian, a pendulum: 4E_C(n-n_g)^2 - E_J cos(phase). Why does nothing else happen at low energy? Is there a Hamiltonian of electrons for which one can prove it?

**The answer, for one designed Hamiltonian at temperature zero and strong coupling.** The electrons live on a cubic torus of side L, with 10^4 orbitals at every vertex, and carry their own quantised electromagnetic field. A sister paper proves a gap that does not depend on L. Here two consequences are proved, for all large L (how large is not computed):

1. *The gap gives order.* A pair of electrons together with its static electric field can be taken out at one bond and put back at any other, at every distance, with an amplitude of at least 0.028 (the largest possible value is about 1/16).
2. *Two islands, one pendulum.* Two such islands that exchange pairs through a contact plane have, up to a common constant, the levels of the pendulum, the k-th with an error of at most C_k/L, as long as it lies below an explicit line given by the gap. Apart from an exact 64-fold repetition there are no other levels below that line.

**Why charge is needed.** In a large neutral superfluid, sound costs almost no energy, and two neutral islands have arbitrarily many levels immediately above the lowest one: the statement on levels is false there. Charge turns sound into plasma oscillations, which cost at least a fixed energy.

**What is put in by hand.** The charging energy 4E_C(n-n_g)^2 and the strength E_J of the contact, both kept fixed while the islands grow; a tunnelling operator that moves a pair together with its static field through the whole of both islands at once; no field in the junction; designed electrons with 10^4 orbitals per vertex.

**What is not shown.** No number for a device or an experiment (the constants C_k are not computed), no dissipation, no temperature, no leads, no surface. The field is screened within a fraction of one lattice spacing. The statement on levels is empty if E_J is large compared with the gap: with the gap of this model, "no other levels" says something for E_J up to 0.49 (if J is at least 0.77 and K at least 0.2) and nothing from 1.36 on, in units of the inverse lattice spacing. Everything rests on the gap theorem of the sister paper.

**Check it.** `./verify.sh` (Python 3 with numpy and scipy, about one minute, below 280 MB; `PYTHON=...` chooses the interpreter). `constants.py` and `bounds.py` are two separate certifications of the constants of the order; `fields.py` tests the field of a pair on three-dimensional tori; `plaquettes.py` diagonalises small islands. Each has controls that must fail. Before it runs them, `verify.sh` compares the four programs with `SHA256SUMS`, so that a damaged file is refused. The last two are floating-point tests and not part of the proofs.

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0, see `LICENSE`.
