# A designed electron Hamiltonian in which single holes in a gapped Z2 spin liquid give pair order and a stiffness at every doping

Paper: `pair-order-and-stiffness-from-single-holes.pdf` (source `pair-order-and-stiffness-from-single-holes.tex`), 2 January 2027.

**The question.** In 1987 Anderson proposed that an insulator whose spins form a liquid of singlets becomes a superconductor when electrons are removed. Is there an electron model in which the steps can be proved, with holes that move one at a time?

**The answer.** For a designed model at temperature zero, in part. One Hamiltonian of finite range on the square lattice (six or more orbitals per cell) or the cubic lattice (seven or more):

- Without doping it is a gapped Z2 spin liquid, a toric code in the positions of the bond electrons.
- At every doping 0 < delta < 1, for every even number of electrons on a large torus, it has one ground state, a spin singlet, and pairs of electrons have long-range order.
- The ground-state energy is strictly convex in the doping: no separation into two phases.
- A magnetic flux through the torus costs an energy of order L^(d-2), and the lowest energy has exactly the period h/2e.
- The gaps for spin and for Z2 flux stay open at every doping.

**What is put in by hand.** A projection onto one chosen singlet at each site; the move of one electron is tied to a turn of the electron on the bond; a commuting term on the faces. There is no term that moves two holes, no attraction between holes and no imposed flux. But neighbouring cells exchange no electron or two in a move, never one: in this form pairs are built into the model.

**What is not shown.** Nothing about positive temperature, a Meissner effect, a critical current, the Coulomb force, the t-J or Hubbard model or a material. There is no useful number for the order, and no gap is claimed among the states of spin 0. The ordered pair leaves one turned bond electron behind; bare pairs are ordered in a second Hamiltonian with the same spectrum. The period h/2e belongs to the lowest energy over all Z2 fluxes, which the Hamiltonian conserves; at a fixed Z2 flux the period is h/e.

**What was known.** The mechanism (spinless holes of charge e that condense, a Z2 gauge field, flux h/2e) is due to others, above all T. Senthil and M. P. A. Fisher. The method of two copies is due to K. Misaki and I. D'Ambrosio. The paper lists earlier models and says which texts were read.

**Check it.** `./verify.sh` (Python 3 with numpy and scipy, well under a minute, below 280 MB; `PYTHON=...` chooses the interpreter). `programs/electrons.py` uses true fermion operators on small graphs; `programs/bosons.py` tests the lemmas on the holes. Both contain controls that must fail. A run writes the two files in `programs/logs` again, so compare `SHA256SUMS` before it. They are floating-point tests of finite statements and no part of a proof.

One input, the condensation of the bosons, is proved in an earlier paper with the help of computer programs. Nothing new here was checked by a proof assistant.

The proofs in this paper were made by AI systems; no human specialist has checked them.
