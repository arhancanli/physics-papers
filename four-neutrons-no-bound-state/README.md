# Two, three or four neutrons do not bind through the Argonne v18 two-body force: a computer-assisted proof

Paper: `four-neutrons-no-bound-state.pdf` (source `four-neutrons-no-bound-state.tex`), 30 December 2026.

**The question.** Can neutrons alone form a nucleus? Careful numerical calculations say no for four neutrons. Experiments keep the question open: Duer et al. (2022) reported a structure above the energy at which four neutrons separate; Faestermann et al. (2022) reported indications of a bound state.

**The result.** Two, three or four neutrons that interact only through the neutron-neutron part of the Argonne v18 two-body potential (Wiringa, Stoks, Schiavilla 1995) have no bound state, that is, no state in which they stay together with an energy below that of separate neutrons. After the centre of mass is removed, the Hamiltonian is at least one thousandth of the kinetic energy. This holds with and without the magnetic interaction of the neutrons, and with any repulsive three- or four-neutron force added.

**What it does not say.**
- Three-neutron forces are not included. Attractive ones are not covered.
- Resonances are not excluded, nor structures above threshold such as the one of 2022. There is no contradiction to that experiment.
- Other two-neutron forces and five or more neutrons are not covered.
- It is a statement about a model force, not about nature. It cannot refute the reported indications of a bound state; it says that such a state would not come from this two-body force alone.

**Earlier work.** The conclusion is not new: Tang and Bayman 1965, Okamoto and Davies 1967, Barbi 1967, Offermann and Glöckle 1979, Pieper 2003, Timofeyuk 2003, Lazauskas and Carbonell 2005, Deltuva 2018, Higgins, Greene, Kievsky and Viviani 2020 (with the same force) and others reached it by approximate or numerical methods; two papers of 1966 and 1968 with separable forces had found a bound trineutron possible. For idealized forces of zero range, Moser and Seiringer proved in 2018 that four neutrons have no negative energy. What is added is a proof for a realistic force, with bounds for the errors of all approximations. We found no earlier proof for a realistic force (searches of 25 and 30 December 2026, listed in Section 1.4 of the paper).

**How it is proved.** (1) The force is bounded below by one twentieth of the kinetic energy of the pair and six separable terms: interval arithmetic, two separately written programs. (2) Four neutrons are reduced by hand to an inequality for three, with the momentum q of the fourth as a parameter. (3) Two separately written programs verify this inequality for all q; each covers all q alone. The largest certified ratios are 0.9521 and 0.8631; a value below 1 is needed. Step 3 uses double precision and a rounding analysis by hand, not interval arithmetic.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing is verified in a proof assistant.

## How to run the programs (this does not verify the proofs)

Python 3.12 or newer is needed (we used 3.12.13; older versions do not find the package versions in `requirements.txt`). In this folder:

    python3.12 -m venv env
    env/bin/python -m pip install -r programs/requirements.txt
    sh programs/verify.sh env/bin/python quick          # about ten minutes, below 320 MB
    sh programs/verify.sh env/bin/python full OUTFOLDER # everything again: about 14 hours with one thread, up to 2 GB; finished parts in OUTFOLDER are kept

The last line must be `RESULT ALL PASSED`. The quick mode runs the pair part by both programs, the end pieces and the 94 steps of the inequality, all tests, and the controls, and evaluates the stored outputs of the 72 intervals (program 1) and 95 values (program 2). The full mode computes these again.

Controls that must fail, inside the script: the exchange term with the other sign, and the P-wave part of the force multiplied by 2.4 with the pair still unbound, each in all three programs; the pair inequality with a wrong phase of the F wave; a weight table that ends too early; four damaged copies of the stored outputs. If one of them passes, the script reports an error. The script waits, and says so, while the computer is busy: load of 48 or more, or on macOS less than 40 per cent free memory (the limits are in `guard.py`).

| file in `programs` | content |
|---|---|
| `p1_force.py` | the force in floating point, scattering length, effective range, phase shifts |
| `p1_pair_count.py`, `p1_pair_strength.py`, `p1_pair_waves.py` | program 1, pair inequality: negative directions, strength, all other partial waves (ball arithmetic) |
| `p2_pair_count.py`, `p2_pair_strength.py`, `p2_pair_waves.py` | program 2, the same with other methods (intervals of mpmath) |
| `p1_base.py`, `p1_weight.py`, `p1_errors.py`, `p1_interval.py`, `p1_ends.py`, `p1_grid.py` | program 1, inequality for whole intervals of q, error terms, end pieces, list of the intervals |
| `p2_base.py`, `p2_point.py`, `p2_steps.py` | program 2, inequality at single q, steps between them, end pieces |
| `p3_ratio.py` | program 3, plain values of the ratio by another method, no error bounds |
| `t_*.py` | tests (Lemmas 2 and 3 in the output of `t_finite.py` are Lemmas 4.2 and 4.3 of the paper): force, pair inequality in momentum space, finite models of the reduction, quadrature, weights, rounding, radii above 72, cut-off term, controls |
| `evaluate.py`, `figure.py`, `verify.sh`, `guard.py` | evaluation of the outputs, figure, script |
| `data` | the six strength functions (`strength.json`, the numbers of Appendix A) and the trial functions of the pair part |
| `logs/p1`, `logs/p2` | outputs of the 72 intervals, 95 values, steps and end pieces |
| `logs/quick`, `logs/ratio3.txt`, `logs/cutoff.txt` | outputs of the quick mode, plain values, cut-off term of all 95 values |

`MAG=0` in the environment runs the pair part without the magnetic interaction.

**Note on the stored outputs.** `logs/p1` and `logs/p2` were computed on 25 to 27 December 2026 with the same programs under other file names (warnings in the outputs mention them: `tberr.py` is now `p1_errors.py`, `refQ.py` is now `p2_steps.py`). After these runs unused functions were taken out, a check that D(0) is positive was added, and one function was improved: `cutoff_err` in `p2_point.py` had left out boxes that contribute at most 2.8e-5 in the norm. They add in squares, and the term grows by less than 1e-8 for each of the 95 values (`t_cutoff.py`, `logs/cutoff.txt`), so no printed digit changes. All other functions are unchanged, which was checked by comparing the syntax trees. The interval with the largest bound was computed again with the present version on another computer: all printed numbers are equal (`logs/Q043_present_version.txt`).

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
