# A designed electron model with pair order that chooses one of two senses, without currents, magnetic moments or a Hall response in the bulk

Paper: `pair-order-with-a-chosen-sense.pdf` (source `pair-order-with-a-chosen-sense.tex`), 2 January 2027.

**The question.** A chiral superconductor breaks time reversal: it has two equally good states, and a sample chooses one. Is there a Hamiltonian of electrons that treats both senses alike, conserves the number of electrons, and has ground states with ordered pairs that choose a sense? Must the choice show in currents, magnetic moments or a Hall response? Must it happen at the temperature at which pairs order?

**The answer, for one designed model in two dimensions.**

- At temperature zero and every doping there are, for an odd number of electrons on a large periodic lattice, exactly two ground states; Kramers' rule allows no fewer. In each all cells have the same sense, and time reversal exchanges the two. The unpaired electrons have a gap and bands of total Chern number +1 in one state and -1 in the other. At a fixed doping between 0 and 1 pairs of electrons are ordered in both, and a twist of the boundary phase costs energy.
- In these states no orbital has a magnetic moment, no bond carries a current, and the linear response has no Hall part at any frequency, so no polar Kerr rotation follows from it. The last statement is for the periodic lattice at temperature zero; on an open sheet the corner cells are an exception.
- With w the energy scale of the unpaired electrons and t the hopping of the holes: if the energies that bind the cells are large enough, the sense is ordered for T <= 0.00106 w, whatever t is, and pairs are not ordered for T >= 94.5 t. So for w >= 89200 t time reversal is broken at temperatures at which pairs are not ordered.
- A weak term that turns senses does not destroy the order of the sense at T > 0 if t is small compared with w. How weak depends on T, and the bound goes to zero with T.

**What is put in by hand.** The pairs (a hole moves only together with an electron on the bond; neighbouring cells then exchange no electron or two); the bands of the unpaired electrons, those of Yao and Kivelson; the sense of each cell, a classical variable that no term of the basic model turns; the rule that unpaired electrons pass only between cells of the same sense; the enormous ratio w/t. Of the spin rotations only turns by 120 degrees about one axis are left (a variant keeps all of them, with Chern number +-4, and there the number of electrons is even).

**What is not shown.** We do not call the model a superconductor. Proved are order of pairs and a stiffness at temperature zero. Not proved are order of pairs above temperature zero, a transition temperature, zero resistance, the expulsion of a magnetic field, heat transport (by known theory a thermal Hall conductance of +-1/2 is expected; here only the bands and their Chern number are proved), order of the sense at T = 0 with a fixed term that turns senses, any material. The correlation of the ordered pairs is the same in both states. Pairs that contain two unpaired electrons do have a phase that tells the states apart (computed in floating point), so a measurement that is sensitive to the phase of pairs is not excluded.

**What was known.** The spin model with a chosen chirality: Yao and Kivelson 2007, with simulations at positive temperature by Nasu and Motome 2015. Moving electrons that order a classical variable, with proof: Kennedy and Lieb 1986. Missing edge currents and Kerr signals, and time reversal broken above the transition, in mean-field and Ginzburg-Landau theory, simulations and experiments. The paper says which texts were read.

**Check it.** `./verify.sh` (Python 3 with numpy 2.0 or later; two to three minutes, below 300 MB; `PYTHON=...` chooses the interpreter). `programs/cells.py` tests one and two cells with true electrons, `programs/walls.py` attacks the decisive lemma with optimised fields and tests the bands, `programs/statements.py` was written later from the text of the theorems only. All contain cases that must fail. They are floating-point tests of finite statements and no part of a proof. A run writes the files in `programs/logs` again, so compare `SHA256SUMS` before it.

The proofs at temperature zero use theorems from two earlier papers of this series (`pair-order-and-stiffness-from-single-holes`, `yao-kivelson`). Nothing here was checked by a proof assistant.

The proofs in this paper were made by AI systems; no human specialist has checked them.
