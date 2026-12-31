# Three inequalities for clean weak-coupling superconductors that a laboratory can test

Paper: `superconductor-inequalities.pdf` (source `superconductor-inequalities.tex`), 1 January 2027.

**The question.** Laboratories divide the upper critical field of a superconductor by its transition temperature Tc times the slope of the field curve at Tc, and compare the result with 0.69 or 0.73. These numbers belong to special cases. What are the limits?

**The results**, for clean superconductors with weak coupling, a field that acts only on the orbits of the electrons, and no repulsive pairing channel. They hold for every Fermi surface, every gap shape and every number of bands:
1. Hc2(T) / (T^2 ln(Tc/T)) never falls on cooling. This test needs one curve and no slope.
2. If the gap has one component, Hc2(T) / (Tc |slope|) is never below a universal curve, 0.5905 at T = 0. All Landau levels are included.
3. The condensation energy at T = 0 is at least 0.1658 times Tc times the jump of the heat capacity at Tc.

There is no upper limit in 2 and 3. A large ratio is not a sign of anything unusual.

| T/Tc | 0 | .1 | .2 | .3 | .4 | .5 | .6 | .7 | .8 | .9 |
|---|---|---|---|---|---|---|---|---|---|---|
| limit for Hc2/(Tc abs(slope)) | .5905 | .5835 | .5628 | .5287 | .4821 | .4240 | .3554 | .2774 | .1912 | .0982 |

**What a value below a limit does not say.** It does not say which assumption fails.
- Field: the spin of the electrons, a repulsive pairing channel (in the extreme case the limit drops from 0.59 to about 0.40), a gap with two components (only 0.166 is proved), a mass that changes with the field, or a slope that was taken too large.
- Heat: strong coupling above all (lead: 0.111), pair breaking near its end, a narrow dip in the density of states.

**Whose work this rests on.** The equation of Eilenberger; Helfand, Werthamer and Hohenberg (0.727, 0.693, and the role of the Fermi surface, 1966 and 1967); Kita and Arai, Kogan and Prozorov (any Fermi surface); Pokrovskii (the jump). The value 0.591 for a cylinder is known. The data are from the open papers named in the paper.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. Nothing is verified in a proof assistant.

## How to run the programs (this does not verify the proofs, which are in the paper)

    bash programs/verify.sh python3 OUTFOLDER

Some minutes, one thread, below 280 MB; numpy, scipy, mpmath and matplotlib are needed. The last line must be `RESULT ALL PASSED`.

| file in `programs` | content |
|---|---|
| `curve.py` | the universal curve by two formulas, chord table, weaker curve, repulsion, curvature near Tc |
| `models.py`, `models_core.py` | random models with 30 Landau levels against all statements about the field; three controls that must fail |
| `channels.py` | two bands with a second pairing channel: slope, chord test; heat ratio with a repulsive channel |
| `chord_search.py` | search for an exception to the chord statement, 40 and 90 Landau levels |
| `ratio.py` | the heat ratio: random pairing matrices, pair breaking, density of states; one control that must fail |
| `strong.py` | upper critical field with strong coupling (floating point) |
| `eliashberg.py`, `eliashberg2.py` | heat ratio with strong coupling, two programs with different formulas (floating point) |
| `data.py`, `data_core.py`, `curves.csv` | measured curves, digitised by us from open papers, and single ratios |
| `figure.py` | the figure |
| `check.py` | tests all logs |
| `verify.sh` | runs everything |

`programs/logs` holds the logs of the run used in the paper.
