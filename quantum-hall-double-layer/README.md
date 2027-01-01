# Finite quantum Hall double layers at total filling one: a unique ground state at every layer distance

Paper: `quantum-hall-double-layer.pdf` (source `quantum-hall-double-layer.tex`), 1 January 2027.

**The question.** Two electron layers in a strong magnetic field share one electron per flux quantum. At distance zero they form the 111 state, a condensate of electron-hole pairs. At large distance they are two separate layers, half-filled if the densities are equal. What happens to the ground state in between?

**The answer, for every finite system in the usual model** (one Landau level, one spin state per layer, Coulomb forces):
- The ground state is unique at every distance and for every division of the electrons between the layers (proved).
- It always has the quantum numbers of the 111 state, so it never changes by a level crossing (proved).
- The sign of several quantities that connect the layers is fixed, for example the change of the chemical potential of one layer with the density of the other (proved).

**What it does not say.** No condensation of excitons, no superfluidity and no long-range order is proved. No statement on the gap or on phase transitions of the infinite system. Existing experiments are not explained by it. Not covered: the usual disorder, which is equal in both layers; free spins; mixing of Landau levels. In the small systems computed, equal disorder of only 0.01 e^2/(eps l) breaks several of the statements at a layer distance of three magnetic lengths.

**Check it.** `sh verify.sh` runs all tests in about two minutes (Python 3 with numpy and scipy). `python3 programs/check_large.py` takes another minute. The logs of our runs are in `programs/logs`. `python3 programs/figure.py` draws the figure (needs matplotlib).

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0.
