# Pairs of electrons that keep their order against a static Coulomb repulsion between all electrons: a designed lattice model at hole density one half

Paper: `pairs-with-coulomb-repulsion.pdf` (source `pairs-with-coulomb-repulsion.tex`), [DATE].

**The question.** In 1958 and 1963 Anderson showed, in an approximation, that the long-range Coulomb force leaves the order of a superconductor intact and moves its sound wave up to the plasma energy. Can any part of this be proved for electrons on a lattice with the static 1/r repulsion between all of them?

**The answer, for one designed model.** The electrons of the paper `pair-order-and-stiffness-from-single-holes` of the same collection get the repulsion e^2/(4 pi eps_0 eps |x-y|) and a neutral background. At hole density 1/2 and temperature zero: one ground state, a singlet; broken singlets and Z2 fluxes cost a fixed energy, uniformly in the size, if J > 6.75 r t + g and U > 3.75 r t + 1.5 t + g; pairs have long-range order if r = e^2/(4 pi eps_0 eps a t) <= 2.07; for the same r a weak static charge from outside is screened completely for long waves; for every r > 0, of the weight of a long density wave at most the fraction (w/w_p)^2 lies below the energy w, w_p being the plasma energy.

**How large is this?** At t = 0.1 eV and a = 0.4 nm the condition r <= 2.07 needs a background dielectric constant of at least 17.4, and then J > 1.40 eV and U > 0.93 eV. No material is claimed to satisfy this.

**What is put in by hand.** The Hamiltonian without the repulsion, in which electrons change their cell only in even numbers; both orbitals of a bond at one place, a third of the way along the bond; a fixed uniform background; a static force; images of the charges cut at a length between L and L^(3/2). For Ewald's sum the gaps and the bounds for the density are proved, the order only with an additional tiny source.

**What it is not.** Not Anderson's full statement. No decision whether a charge order with the wave vector (pi, pi, pi) exists beside the order of the pairs; no other density than 1/2; no positive temperature; no gap of the whole spectrum; no stiffness, flux quantisation or Meissner effect with the Coulomb force; no useful number for the order of the pairs; not the Hubbard or t-J model and not a material.

**Check it.** `./verify.sh` (Python 3 with numpy, scipy and mpmath, one to two minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `order.py` verifies the numerical inequality behind r <= 2.07 in exact rational arithmetic, with Madelung's number and Watson's integral from a library with 30 digits; this one is part of the proof. `second_way.py` computes the same numbers independently in floating point. `mirror.py` and `response.py` test the inequalities on tori with 8 and 16 sites. `rest.py` shows on rings that the rest term in the proof of Theorem 2(c) falls like 1/M. All contain false versions that must be refused: attraction, a wrong mirror, another density, a chain, a nearly classical crystal.

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0, see `LICENSE`.
