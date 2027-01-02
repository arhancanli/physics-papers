# Kinks that carry charge and no spin: a theorem for a Peierls chain with exponential springs

Paper: `kinks-with-charge-without-spin.pdf` (source `kinks-with-charge-without-spin.tex`), January 2027.

**The question.** Polyacetylene is a chain of atoms with alternating short and long bonds. Su, Schrieffer and Heeger proposed in 1979 that two electrons taken out of the chain leave two walls (kinks) between the two patterns of bonds, each with charge e and without spin. Is this really the lowest state among all arrangements of the atoms and electrons?

**The answer is yes for one model, which is not the model of 1979: its springs are of Toda type, not harmonic.** For electrons of spin 1/2 that do not repel each other, atoms at rest, hopping exponential in the bond length and springs of Toda type (exponential repulsion plus a constant pull), at every coupling, for long rings:

- Two electrons out of an even ring: all lowest states tend to exactly two explicit kinks, their distance tends to infinity, each has charge e, and the spin density is zero at every site. The same for any fixed even number of electrons.
- A state with spin costs 2(E_pol - E_k) more in the limit of long rings: in this model 0.37 eV at the gap (1.4 eV) and band width (10 eV) used for polyacetylene.
- One electron out of an even ring: a polaron, with charge and spin together. Odd rings: one kink; at one electron per site it has spin 1/2 and no charge.
- For every differentiable spring, also the harmonic one, and every finite ring with nonzero hoppings: an even number N of electrons, N not equal to the number L of sites, has a unique ground state of spin 0 at the best positions of the atoms. On even rings half of the missing charge sits on each sublattice.

**What is not shown.** The springs of the main theorem are not the harmonic ones of 1979. For those the distance of the two kinks is open; computations in floating point hint that at very strong coupling the kinks stay together, with an extremely small binding energy. The electrons do not repel each other, the atoms are classical and at rest, there is one chain, and the temperature is zero. So the energies are those of the model, not predictions for a real polymer. Nothing is said about conduction.

**What was known.** The picture (Jackiw and Rebbi 1976; Su, Schrieffer and Heeger 1979), its continuum limit (Takayama, Lin-Liu and Maki 1980), for the chain with Toda springs the kink, its charge on every second site, and a derivation that at a fixed density of electrons the ground state is a regular row of kinks (Brazovskii, Dzyaloshinskii and Krichever 1982), dimer order at half filling for harmonic springs (Kennedy and Lieb 1987), existence of kinks there (Garcia Arroyo and Sere 2012). New here: the proof for a fixed number of missing electrons, against all arrangements of atoms and electrons, with spin, and for odd rings.

**Check it.** `./verify.sh` (Python 3 with numpy and scipy, a few minutes, below 280 MB; `PYTHON=...` chooses the interpreter). `programs/identity.py`: the energy identity and the sum rule on random chains. `programs/rings.py`: all bonds of rings of 20 to 60 atoms minimised from random starts, and other springs. `programs/harmonic.py`: harmonic springs. Each program contains controls that must fail. The programs test the theorems in floating point; the proofs do not use them.

The proofs in this paper were made by AI systems; no human specialist has checked them.
