# Electrons with hopping and on-site repulsion only: a gapped Mott insulator without order, and states in which one removed electron is split into charge and spin. An existence proof

Paper: `mott-insulator-separated-hole.pdf` (source `mott-insulator-separated-hole.tex`), Arhan Canli, 1 January 2027.

**The question.** Can electrons with nothing but hopping and the same on-site repulsion U on every site form an insulator without any order, and can the charge and the spin of a removed electron be at different places?

**The answer.** Yes, as an existence statement. There is a translation-invariant lattice in two dimensions with real hopping of finite range such that, for every U above some U_0 and one electron per site, there are four singlet ground states (on tori with an even number of cells) that no local measurement distinguishes, a gap of order 1/U uniform in the size, and a charge gap U + O(1). With one electron removed there are explicit states with the charge at x, a spin 1/2 without charge at y, and a mean energy that stays below one bound at every distance. Within C/U of the lowest energy with one missing electron there are also states in which a region with the missing charge has integer spin and a half spin without charge is far away.

**General form.** Every magnet with exchange couplings J_ij >= 0 only whose gap and order are stable (in the sense defined in the paper) is the half-filled state of such an electron model, with t_ij = sqrt(J_ij)/2. This part also gives an explicit model with 32 sites per cell and the order of the toric code; in that model charge and half spin stay together.

**What is not proved.** U_0 is not computed and is enormous; the lattice with separated charge and spin has 69919 sites per cell. Nothing about the square, triangular or kagome Hubbard model, nothing about a finite density of holes, nothing about superconductivity. The lowest state with one missing electron is not known, nor whether charge and spin are separated in it. The explicit states are not claimed to be eigenstates, the bounds are on mean energies, and nothing is said about motion.

**What it rests on.** Two earlier papers of the same collection, folders `topological-order` (version 2) and `spinons-from-heisenberg-exchange`. They were also written and checked by AI systems only.

**Check it.** `./verify.sh` (Python 3 with numpy and scipy, a few minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `programs/states.py` and `programs/independent.py` compare small Hubbard clusters with the exchange magnet and test charge, spin, strings and exchange signs in the soluble model; `programs/operators.py` checks operator identities. `independent.py` was written from the statements without the other two. All three contain false versions that have to fail. The uniformity in the size rests on the written proofs, not on programs.

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0, see `LICENSE`.
