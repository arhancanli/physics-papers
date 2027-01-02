# How much coherence a light source can hand over with at most n stored quanta

Paper: `coherence-from-a-finite-store.pdf` (source `coherence-from-a-finite-store.tex`).

**The question.** A source of light keeps the phase of its beam only through what it stores. Schawlow and Townes (1958) and, in 2020, Baker, Saadatmand, Berry and Wiseman asked how narrow the line can be for a given store; the limits of Baker and others (2020, 2022, 2025; fourth power of the mean number) are for large numbers and need conditions on the correlations of the beam. Their idea, to compare the beam before and after a cut through the store, is used here; for an ideal laser beam their limit of 2025 is better than ours by a factor of two. What holds for a store of a few quanta, and what if the beam is not ideal?

**What is proved** for a store that never holds more than n quanta and gets no phase from outside, with c = cos(pi/(n+2)):
- one cut in time: a mode A before and a mode B after the cut obey |<A^+B>| <= c (N_A + N_B + 1)/2 with the mean photon numbers N_A, N_B; c is the best constant (with few photons the vacuum term 1 matters: one photon spread over both modes has visibility 1); an analogous law holds for the photon-weighted mean of the store;
- stationary beam, any line: (N_y + 1/2) y^c never decreases with the width y of a Lorentzian filter, N_y being the photons per filter mode;
- Lorentzian line: the number of photons in the best mode is at most 2c/(1-c)^2, that is 4, 16.5, 44.4, 96.5 for n = 1, 2, 3, 4 and about 0.082 (n+2)^4 for large n;
- without a condition on the line there is no such power law: n two-level atoms in a row can come close to (4/3)((25/16)^n - 1) photons in one mode;
- any line: the photons in an exponential mode of length T grow at most like T^(n/(n+2));
- n = 1 without memory in the surroundings: at most one photon per mode.

**How to test it.** Count the store, send the beam through two Lorentzian filters (same centre, same peak transmission), compare the powers in photons per second (page 2 of the paper). Losses do no harm, an amplifier whose gain is not corrected does. "At most n" is meant strictly: the paper says what rare higher numbers, a small outside phase and a background under the line do.

**What is not shown.** The optimum for stationary sources with n >= 2; the best devices without inner states that we found stay below the limit by factors of 4 to 8. For ordinary lasers with thousands of quanta the law is empty. No device was found for which a counted store of a few quanta and the flux with the line width are both published.

**Check it.** `./verify.sh` (Python 3 with numpy and scipy; about one minute, below 150 MB; `PYTHON=...` chooses the interpreter). `programs/one_cut.py`: the one-cut law for all earlier states at once, with controls that must fail. `programs/beams.py`: rows of atoms, random sources, one quantum, small errors. `programs/tables.py`: the tables and the best simple ladders. All numbers are floating point; the theorems do not depend on them.

The proofs in this paper were made by AI systems; no human specialist has checked them.
