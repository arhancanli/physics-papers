# Long-range order of electron pairs above zero temperature, in infinite volume, in a designed model in which each hop moves one site electron and one edge electron

Paper: `pair-order-above-zero-temperature.pdf` (source `pair-order-above-zero-temperature.tex`), version 2, 2 January 2027, Arhan Canli.

**The question.** In some models of superconductivity the electrons do not move in pairs: single holes move in a field of signs on the bonds, and only two holes together do not feel the signs. Do pairs order at a temperature above zero, in infinite volume, when loops of flux are present at a positive density?

**The answer.** Yes, for one designed Hamiltonian on the cubic lattice: singlet pairs have long-range order at every temperature 0 < T <= 2.5 t (t is the hopping amplitude), for volume to infinity at fixed couplings, in the trace over the whole Fock space. The lower bound stays positive as T -> 0. Above 43.3 t there is no order; between the two numbers the paper decides nothing.

**What a proof assistant has checked.** Lean 4 with Mathlib has checked the order at every temperature 0 < T <= 2.5 t completely, from the anticommutation relations of the electrons on, for the Hamiltonian without its term for the faces (K = 0), M = 5 orbitals per group and J >= 40 t, with a smaller constant: 3.2e-5 for t <= T <= 2.5 t and every even L >= 10^10, and 3.2e-5 (T/t)^2 below. Only the three usual axioms are used. Not in Lean: K > 0, the constant 9.3e-4 and its uniformity down to T = 0, other M, the absence of order above 43.3 t. See Section 8 of the paper and `lean/README.md`.

**What is put in by hand.** An energy J >= 40 t that binds the electrons of each vertex into one chosen singlet (a pairing energy in the usual sense); a hop that is tied to a move of the electron on the edge; ten site orbitals, six edge orbitals and one idle orbital per vertex; density of holes 1/2 on the site orbitals. No term of the Hamiltonian moves two site electrons, but the sum over the states of the edge electrons acts on the site electrons like a motion of pairs. The parity of the number of electrons of every vertex is conserved, so charge passes between vertices only in units of two electrons. A neutral order of the same strength (an electron of one group with a hole of the other) stands beside the order of pairs.

**What it is not.** 2.5 t is a number of this model (about 2900 K for t = 0.1 eV, which would need J = 4 eV), not a prediction for a material. Nothing is proved about a stiffness, a Meissner effect, other densities, or fewer than four site orbitals in each of the two groups.

**Credit.** The main step uses the antisymmetric operators between the two halves of a bond weight that L. Eriksson found for classical spins (doi:10.5281/zenodo.25112408, December 2026). X. Han (arXiv:2611.41598, November 2026) has infrared bounds for O(N) spins with general positive kernels. Order of pairs at positive temperature in other models, also with a hopping of single electrons, was proved by others before (D. Rens, D. Goel, K. Misaki, X. Sun and others). Lean files for such theorems also exist already, above all by K. Misaki (December 2026). Section 9 of the paper lists these works.

**What an experiment can take from it.** One qualitative statement for quantum simulators in which matter moves in a field of signs: in three dimensions a positive density of flux loops in thermal equilibrium does not have to destroy the order of pairs.

**Check it.** `./verify.sh` (Python 3 with numpy, scipy and mpmath, a few minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `bound.py` certifies the numbers of Table 1 with interval arithmetic and is used in the proof. `electrons.py` (true fermions against formulas (3) and (4)), `formal.py` (the definitions of the Lean statement against formulas (3) and (4)), `words.py` and `identity.py` (the variables and the central identity of the proof), `exact.py` and `cube.py` (the infrared bound for every field on small lattices) are floating point checks and are not used in the proof. All programs contain false versions that have to fail.

**Changes in version 2 (2 January 2027).** New: the formal proof in Lean (`lean/`, Section 8); a shorter proof of the infrared bound (an exact identity, Lemma 1); the programs `formal.py` and `identity.py`; formal proofs of others in Section 9. Theorems and numbers are those of version 1 (2 January 2027).

The proofs in this paper were made by AI systems; no human specialist has checked them. The part named above has been checked by the proof assistant Lean.

Licence: CC BY 4.0, see `LICENSE`.
