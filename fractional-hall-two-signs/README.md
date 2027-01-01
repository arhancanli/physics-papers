# Fractional Hall conductance of both signs at zero field in an electron model with time reversal symmetry and one on-site repulsion, given a gap theorem of K. Misaki

Paper: `fractional-hall-two-signs.pdf` (source `fractional-hall-two-signs.tex`).

**This is an implication.** Everything fractional rests on a theorem of K. Misaki (github.com/takkyu2/fci-gap-lean, 26 December 2026): spinless electrons with two orbitals per cell, a designed hopping whose sign is put in by hand, and a repulsion between the two orbitals have a uniform gap, three ground states and Hall conductance 1/3 at filling 1/3. Its proof, written in Lean, has had no peer review, and we have not checked it. We read its statements only. If it fails, the main theorem here says nothing fractional.

**What is proved, if that theorem holds.** There is a designed lattice model of electrons with spin 1/2 with

- a Hamiltonian that is even under time reversal: hopping with spin-orbit coupling, site energies and one on-site repulsion U, nothing else;
- 20 sites (21 orbitals) and on average 3 + 1/3 electrons per cell;
- on all large tori exactly six ground states, three with Hall conductance +1/3 e^2/h and three with -1/3 e^2/h;
- a gap to all other states that depends neither on the size nor on U, as soon as U is at least a fixed U_0.

Localised electrons order as a ferromagnet because of U and hand their sign to the mobile ones. A second theorem is for spinless electrons, with hopping of finite range and further two-body terms put in by hand; there the six lowest levels are nearly degenerate, the order of the sign is also proved at positive temperature, and that last part needs no hypothesis. The Hall value is proved at temperature zero.

**What is not shown.** Finite range with U alone (the mobile hopping has exponential tails). Order at positive temperature with U alone. A Hall value at positive temperature. Stability against other small terms. Spin-orbit coupling that does not conserve S_z. Anything about a material. The gap that is guaranteed is very small and not explicit.

**For experiments.** In the model the sign is set by localised electrons and the plateau by mobile ones. The temperature up to which the sign is ordered and the temperature below which the plateau is flat are two different numbers without a fixed ratio; they should be measured apart.

**What was known.** Haldane (1988) and Raghu, Qi, Honerkamp and Zhang (2008) for the question; Neupert, Santos, Ryu, Chamon and Mudry (2011, 2012) and Li, Kumar, Sun and Lin (2021) for models that are even under time reversal and whose ground states break it by themselves, with fractional states seen numerically in small systems (2021); Lian and others (2020) for exact ground states with Chern numbers of both signs at integer filling, in a flat-band limit of twisted bilayer graphene; Mielke, Tasaki, and Katsura, Maruyama, Tanaka and Tasaki for ferromagnetism of flat bands; Misaki for the fractional part; Herzog-Arbeitman, Liu, Hu and Fang (2026) for exact fractional states from on-site repulsion. The paper says which texts were read.

**Check it.** `./verify.sh` (Python 3 with numpy 2.0 or later and scipy, two to five minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `programs/localized.py` diagonalises the localised electrons in one and two full cells; `programs/mobile.py` builds the mobile hopping from its formula, counts the states of energy zero on small tori and computes the Chern numbers of both signs. `programs/mobile.py 4 6` counts them on a larger torus (one to five minutes, log in `programs/logs/torus46.log`). Both programs contain controls that must fail. They are floating-point tests and no part of a proof. A run writes the two files in `programs/logs` again, so compare `SHA256SUMS` before it.

The proofs in this paper were made by AI systems; no human specialist has checked them.
