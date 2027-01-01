# Electrons with real hopping and one on-site repulsion: a gapped state that chooses a chirality, currents in it, and a non-Abelian exchange of defects. An existence proof

Paper: `chiral-state-from-hopping.pdf` (source `chiral-state-from-hopping.tex`), [DATE].

**The question.** Numerical work of Szasz, Motruk, Zaletel and Moore (2020) found strong evidence that electrons on the triangular lattice, with real hopping and on-site repulsion only, choose a sense of rotation (a chirality) by themselves. Can this be proved for any model of this kind? And can such electrons hold defects for which the order of two exchanges matters?

**The answer.** Yes, as an existence statement. There are lattices in the plane and real hoppings t_ij >= 0 of finite range such that, for every on-site repulsion U above some U_0 and one electron per site, all large tori with a bounded ratio of the sides have exactly six nearly degenerate ground states, three for each of two chiralities, with a gap of order 1/U uniform in the size, on the whole Fock space, and a charge gap U + O(1). The hoppings can be chosen such that the two kinds of ground state carry bond currents of order 1/U^2 in opposite directions. In a second family 2n distant defects are held by changed hoppings; changing only real hoppings near one defect at a time, at fixed U, exchanges two of them with the gap open and rotates the nearly degenerate states by exp(+-(pi/4) g_i g_k), g_i Majorana operators, up to phases and an error that vanishes with the distance of the defects. For four or more defects the order of two exchanges matters.

**What it is not.** An existence proof: 422 sites per cell in the first theorem, about 2400 in the second (an estimate by one way of counting); hoppings of very different sizes that are not computed and have to be tuned accurately; other weak terms allowed only below a bound that is not computed; U_0 not computed and enormous; zero temperature; no doping; no named lattice, not the triangular one; not the order found numerically there; not a material and not a device.

**What an experiment can take from it.** Arrays of quantum dots and atoms in optical lattices have the tunnel amplitudes and the on-site repulsion as natural knobs. In principle these two are enough for such states: no magnetic field, no complex hopping phases, no spin-orbit coupling, no pairing. Nothing stronger is said.

**What it rests on.** Theorems from the folders `topological-order` (version 2), `chiral-magnet-from-exchange`, `exchange-by-couplings` and `mott-insulator-separated-hole` of the same collection, which use `su2-spin-liquid`, `spinons-from-heisenberg-exchange` and `exchange-of-fluxes`. Those papers were also written and checked by AI systems only.

**Check it.** `./verify.sh` (Python 3 with numpy, about half a minute, below 280 MB; `PYTHON=...` chooses the interpreter). `real_hopping.py` and `independent.py` test the identities: orders two and three in 1/U, currents, conjugation, loops of real hoppings, four cases in which the argument must fail, the count of sites. Some parts are exact, others floating point, as marked in the output. None of it is used in the proofs. Both programs contain false versions that have to fail.

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0, see `LICENSE`.
