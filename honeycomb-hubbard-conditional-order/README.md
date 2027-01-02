# Antiferromagnetic order at every fixed strong repulsion in the honeycomb Hubbard model, conditional on order in the Heisenberg magnet

Paper: `honeycomb-hubbard-conditional-order.pdf` (source `honeycomb-hubbard-conditional-order.tex`), 2 January 2027.

**The question.** Electrons on the honeycomb lattice, one orbital per site, one electron per site, hopping t, repulsion U on the same site: is the state of lowest energy an antiferromagnet at a fixed U, and not only in the limit of infinite U?

**What was known for the neighbouring case.** On the square lattice order at every sufficiently large fixed U was proved by A. Mishra and A. Senthilkumar (arXiv 2612.23527, 13 to 19 December 2026, Theorem 1.2 and Corollary 1.3), by another method and from a computer-assisted theorem of Chadha and others on the magnet. The honeycomb lattice is not treated there.

**What is proved without assumption.** Order seen in a finite window does not get lost at larger distance. For every U >= u0 t, every translation invariant state of lowest energy per site and every n, the squared staggered magnetization of a window of n x n cells exceeds its value at infinite size by at most C (1/n + t/U), with absolute constants C and u0 (not computed). So whoever shows more order than this in one window at one U has shown order at infinite distance at the same U.

**What is conditional.** If every symmetric state of lowest energy per site of the spin-1/2 Heisenberg antiferromagnet on this lattice has staggered order at least beta > 0, then for each beta' < beta there is a U1 such that the Hubbard model has order at least beta' for every U >= U1. The attractive model then has order of on-site pairs and, with the same strength, of charge.

**What the condition rests on.** A computer-assisted theorem of K. Misaki (hexagonmath 2612.03256, 17 and 20 December 2026) gives order 794441/1850200110 for all limits of ground states on periodic lattices. We did not check its numerical tables or its Lean files. Its statement does not cover all states of lowest energy per site. The paper proves that the properties of these limits which that proof uses, as we read it, hold for every symmetric state of lowest energy per site.

**What is not shown.** U1 is not computed. Any value that this proof could give would be far above the value of U/t of about 3.5 that is often quoted for graphene, and nothing is said about the region in between. Temperature is zero. In the attractive model the order is pairs and charge together; no stiffness and no Meissner effect is shown.

**Other earlier work.** Mirrors for electrons with a field during a short time, bounds uniform in the coupling, and the step to infinite distance are in K. Misaki's paper on electrons coupled to localized spins (hexagonmath 2612.08655, 26 December 2026), for couplings at most of the order of the hopping. Mishra and Senthilkumar also prove order at fixed large U in three and more dimensions, and for the magnet on the square lattice they prove mirror positivity at one time, the signs of the correlations and a 1/n bound for every symmetric state of lowest energy per site. Section 11 of the paper gives the credits statement by statement.

**Check it.** `./verify.sh` (Python 3 with numpy 2.0 or later; about two minutes, below 300 MB; `PYTHON=...` chooses the interpreter). `programs/mirror_exact.py` tests the decisive inequality on rings of 4, 6 and 8 sites, `programs/check_steps.py` the other steps, `programs/selection.py` one step of Section 8 on rings of 6 and 8 spins. All three contain cases that must fail. They are floating-point tests of finite statements and no part of a proof. A run writes the files in `programs/logs` again, so compare `SHA256SUMS` before it.

Nothing here was checked by a proof assistant.

The proofs in this paper were made by AI systems; no human specialist has checked them.
