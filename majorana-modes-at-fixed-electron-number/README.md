# Majorana modes in h/2e flux tubes of a designed electron model with a fixed number of electrons

Paper: `majorana-modes-at-fixed-electron-number.pdf` (source `majorana-modes-at-fixed-electron-number.tex`), 2 January 2027.

**The question.** In mean-field theory a vortex of a chiral two-dimensional superconductor carries a Majorana mode, and an exchange of two vortices rotates nearly degenerate levels (Read and Green, Ivanov). The mean-field Hamiltonian does not conserve the number of electrons. Does the conservation of the number by itself forbid these effects?

**The answer, for one designed model: no.** A local Hamiltonian of electrons on the square lattice conserves their number exactly. Its mobile holes have order at every doping 0 < delta < 1 and no gap. At temperature zero:

- With 2n distant tubes of flux h/2e, each with a Z2 flux (a vison), every level of the holes comes 2^(n-1) times up to exponentially small energies, for an even and for an odd number of electrons.
- A slow exchange of two tubes acts on all these states, up to a phase and a small error, as exp(+-(pi/4) gamma gamma') times a motion of the holes alone.
- Without a flux through the torus, the visons sit at the tubes by energy if the energy scale of the unpaired electrons is small enough compared with the hopping of the holes. There is no number for "small enough".
- For an electron that tunnels into a tube the line at zero energy has at most the fraction delta (1 - delta) of its mean-field weight; for one of the site orbitals every fixed window around it has at least 0.5 (three or more orbitals per site) or 0.12 (two orbitals) of this bound.
- Without tubes the lowest energy has a part of period h/e in the flux through the torus. Its sign is the parity of the number of electrons.
- A weak coupling of the unpaired electrons to the positions of the holes leaves at least 2^(n-1) levels together at the bottom of the spectrum, up to exponentially small energies. How weak is not known.

**What is put in by hand.** A projection onto one chosen state for each set of occupied orbitals of a cell; moves that are tied to an electron on the bond (a hole move exchanges no electron or two between cells, the terms for the unpaired electrons exchange one); the chirality of the unpaired electrons and the loss of spin rotation; ideal flux tubes; in some of the statements a term that prefers a vison at each tube.

**What is not shown.** In each Z2 sector holes and unpaired electrons are an exact product, so the model does not tell how strongly the two disturb each other in a real superconductor. Open: an exchange in the presence of a coupling, couplings that move visons, interactions among the unpaired electrons, the binding of the vison at fixed amplitudes when delta goes to zero or with a flux through the torus, a lower bound for the line itself, positive temperature, any material. Nothing here is a statement about a quantum computer.

**What was known.** The modes and their exchange: Read and Green, Ivanov, Kitaev. Number-conserving models with such modes in one dimension: several, one of them with an exchange (Lang and Buechler 2015). The picture of a superconductor in which the electron is a product: Senthil and Fisher. The paper says which texts were read.

**Check it.** `./verify.sh` (Python 3 with numpy 2.0 or later and scipy; about a minute, below 300 MB; `PYTHON=...` chooses the interpreter). `programs/electrons.py` uses true fermion operators with a fixed number of electrons, `programs/vortices.py` tests the free fermions and the decisive lemma for the coupling, `programs/holes.py` tests the holes and a small many-body example. All contain cases that must fail. A run writes the files in `programs/logs` again, so compare `SHA256SUMS` before it. They are floating-point tests of finite statements and no part of a proof.

The proofs use theorems from two earlier papers of this series (`pair-order-and-stiffness-from-single-holes`, `exchange-of-fluxes`); the first of them takes the order of the holes from a third one (`condensation-every-density`). Nothing here was checked by a proof assistant.

The proofs in this paper were made by AI systems; no human specialist has checked them.
