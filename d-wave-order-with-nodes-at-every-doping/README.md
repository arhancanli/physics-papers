# A designed electron Hamiltonian with d-wave pair order and four nodes at every doping

Paper: `d-wave-order-with-nodes-at-every-doping.pdf` (source `d-wave-order-with-nodes-at-every-doping.tex`).

**The question.** In 1987 Anderson proposed that an insulator whose spins form a liquid of singlets becomes a superconductor when electrons are removed. In 1988 Kotliar and Liu found in mean-field theory that the pairs are of d-wave type, with nodes. Is there an electron Hamiltonian in which order, sign and nodes can be proved?

**The answer.** For a designed model at temperature zero, yes for the properties listed here. One Hamiltonian of finite range on the square lattice conserves the number of electrons and the total spin and has all symmetries of the square. On tori whose side is 2 modulo 4, at every doping 0 < delta < 1 and every even number of electrons:

- The ground state is unique, and singlet pairs of neighbouring electrons have long-range order, with one sign on horizontal and the other sign on vertical bonds. Pairs of total momentum zero with any other symmetry have none.
- At low energy an electron can be removed only near four momenta, the nodes. At any other fixed momentum the weight below the energy omega is at most of order omega^2.
- The energy is strictly convex in the doping, so the system does not separate into two phases, and a twist of the phase costs energy.
- Without doping the model is an insulator whose neutral excitations of spin 1/2 have the same four nodes.
- In each sector of a conserved Z2 flux a magnetic field acts on the orbits of the holes only. So within a sector the nodes enter the spin susceptibility and the heat, but not the orbital magnetic response. The response at positive temperature, where the sectors are mixed, is open, and a strong field can change the sector of the ground state.

**What is put in by hand.** A projection onto chosen states at each vertex; a move of an electron that turns the electron on the bond in the same step, so that a cell gives two electrons or none to its neighbour; and the term that pairs the spins. The sign of this last term is forced by the symmetry of the square. Its strength is chosen so that the two velocities at the nodes are equal; other ratios are open. On the low-energy space the model is by construction, sector by sector, a sum of two known systems: hard-core bosons (the holes, which carry the charge) and free fermions (neutral, with the spin, the sign of the pairs and the nodes).

**What is not shown.** This is not the state of the cuprates: there the penetration depth is linear in the temperature, which excludes the state found here. The separation of charge and spin is not protected: a small general coupling removes it already at first order. That the penetration depth of the model has no term linear in the temperature is not proved. Nothing is proved about order at positive temperature, a Meissner effect, the Coulomb force, the t-J or Hubbard model. No number is given for the size of the order.

**What was known.** The scenario is due to others: Anderson; Kotliar and Liu; Balents, Fisher and Nayak; Senthil and Fisher. That equal hopping and d-wave pairing of the spins is the same as a flux pi is due to Affleck, Zou, Hsu and Anderson (1988). That nodal quasiparticles may carry no current when spin and charge separate has been in the literature since Ioffe and Millis (2001). The paper lists these works and says which texts were read.

**Check it.** `./verify.sh` (Python 3 with numpy 2.0 or later and scipy, a few minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `programs/electrons.py` and `programs/electrons_second.py` use true fermion operators on up to four vertices; `programs/flux.py` tests the theorem on the best flux; `programs/holes.py` tests the holes on small tori. They contain variants that must fail and do: the same sign on all bonds, no core electrons, a velocity ratio of 14, a side divisible by 4. A run writes the files in `programs/logs` again, so compare `SHA256SUMS` before it. These are floating-point tests of finite statements and no part of a proof.

The results on hard-core bosons that the proofs use are in the folder `pair-order-and-stiffness-from-single-holes` at https://github.com/arhancanli/physics-papers/tree/main/d-wave-order-with-nodes-at-every-doping; they rest in part on inequalities checked by computer programs.

The proofs in this paper were made by AI systems; no human specialist has checked them.
