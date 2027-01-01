# No magnetic flux in the ground state of a designed electron model below a positive applied field, at every doping

Paper: `no-flux-every-doping.pdf` (source `no-flux-every-doping.tex`), 2 January 2027.

**The question.** A superconductor keeps a weak magnetic field out of its interior (Meissner and Ochsenfeld, 1933). Is there an electron model for which this can be proved as a statement on energies: of all states of the electrons and of the field together, the one of lowest total energy has no field inside?

**The answer.** For a designed model on a periodic cubic lattice at temperature zero, yes, in this sense:

- At every doping 0 < delta < 1 there is an applied field H_0 > 0 that does not depend on the size L. For every applied field below H_0 and every large L, each state of lowest total energy has no field on any face of the lattice. All states of the electrons compete, also those with broken singlets.
- At doping 1/2 there is a number: 2.6 mT for a hopping of 0.1 eV, a lattice constant of 0.4 nm and one electron on each bond. It is a lower bound, for samples beyond a size that is not computed. Between doping 1/4 and 3/4 there is an explicit number too, about 3.5e-12 T.
- With N - 1 electrons on each bond (N even) the order has charge N e, and the fluxes through the torus that cost no energy are the multiples of h/(N e), for N = 2 of h/2e.
- At doping 1/2 a winding of this order lives for a time that grows at least like exp(L^2/10000).
- The theorem does not depend on the details of the coupling to the field if the coupling of the charge to its own field is weak. For N = 2 and the numbers above this covers the coupling of the field to the spins; for phases of exchanges inside a cell the needed size is not computed.

**What is put in by hand.** A projection onto one chosen singlet at each site. The move of one electron is tied to a move of the electrons on the bond. Neighbouring cells exchange no electron or N, never one: in this form pairs (N = 2) are built into the model. For N > 2 one of the moves turns N - 1 electrons at once.

**What is not shown.** Nothing about positive temperature, a sample with a surface, a penetration depth, a single vortex, a critical current, the switching-on of the field, the Coulomb force, the t-J or Hubbard model or a material. The field is classical and lives on the lattice. If the net flux is zero, the statement is simple and holds for an insulator as well; the part that is special to a superconductor is that net flux costs an energy of at least a constant times L. The statement is about the lowest energy and not about the history of the sample. The period h/(N e) belongs to the lowest energy over all values of a conserved Z_N flux; at a fixed value it is h/e.

**What was known.** D. Goel has results of Meissner type (linear response, flux quantum) for Hubbard cells with a repulsion only, also at low positive temperature. Goel and K. Misaki also have pair order and stiffness of doped electrons at positive temperature in models closer to real ones (December 2026). J.-B. Bru and W. de Siqueira Pedra proved a Meissner effect with surface currents for a BCS-Hubbard model with an attraction of infinite range. In these respects their statements are stronger. The mechanism is due to T. Senthil and M. P. A. Fisher. The paper says which texts were read.

**Check it.** `./verify.sh` (Python 3 with numpy 2.0 or later and scipy, about a minute, below 280 MB; `PYTHON=...` chooses the interpreter). `programs/electrons.py` uses true fermion operators in random magnetic fields; `programs/maps.py` tests the lemmas; `programs/parts.py`, written separately from the statements, tests steps of Theorems 6, 7(b) and 8 and of Proposition 9. All contain controls that must fail. A run writes the files in `programs/logs` again, so compare `SHA256SUMS` before it. They are floating-point tests of finite statements and no part of a proof.

The proof uses theorems on bosons from earlier papers of this series, some of them with the help of computer programs. Nothing new here was checked by a proof assistant.

The proofs in this paper were made by AI systems; no human specialist has checked them.
