# Bulk samples and false zero resistance

Paper: `bulk-samples-and-false-zero-resistance.pdf` (source `.tex`), 1 January 2027.

**The question.** In a film two contact permutations protect a four-wire measurement against a false zero. What protects a bulk sample?

**The answer.**
- No number of contacts does. For any n contacts on the surface there is an uneven ordinary metal of finite contrast in which every four-wire reading is exactly zero (proved). For four corners of a cube face a contrast of about 7 is enough, for six face centres 127 (computed, upper values).
- A single reading is safe exactly when two electrodes cut the whole current path (proved).
- **The cure.** Plate both ends of a long bar, read the voltage on the two current wires close to the joints, and take half the difference for the two current directions: some place in the bar has a resistivity of at most R A/l, l counted between the edges of the plating, whatever the metal, the solder or the contact layers do (proved). With l from end to end and plating that climbs round the edges by half a width the value is 14 per cent too low (bar 5 x 1 x 1, computed). Layers inside the bar are safe only if they are ideal; real ones can read too low.
- Or measure without contacts: a moment of induced currents that is still seen after the time t bounds the resistivity (proved).
- During cooling record the two-wire resistances too: if the resistivity falls nowhere, none of them falls (known, Rayleigh), even if all four-wire readings go to zero. The cooling example is a tuned model: a fall by a factor 1000 needs wires right to about 0.03 per cent (computed).

**What is not said.** That any reported sample is such a case, or that real samples are likely to be. The contrast numbers are found by search and are not the smallest possible. The block patterns in `programs/patterns` are not recipes: each is a zero of its own discretisation only. A low R A/l proves a low resistivity at some place, not superconductivity of the sample.

**Check it.** `./verify.sh` (Python 3 with numpy and scipy, about two minutes, below 220 MB; `PYTHON=...` chooses the interpreter). `programs/theorems.py`: formulas with exact fractions, finite elements for four rows of the table, the decay constant. `programs/own_check.py`: another discretisation, written separately, for the corners of a cube face, the real metal layers, the uniform ball and the cooling examples. `programs/mixed.py`: a fourth discretisation with exactly conserved currents and its own search, for the bar, the plating, the cooling model and the decay time. Controls that must fail: one wire changed or left out, a wrong weight, a wrong sign, shuffled blocks, better metal in the bar. `programs/design.py`, `wires.py`, `lower.py`: the search for the contrasts; `star.py`: cores with many bridges.

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: see `LICENSE`.
