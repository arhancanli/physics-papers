# Giant magnetoresistance of coherent multilayers, checked in Lean 4

This folder contains formal proofs of a part of the paper "An inequality for the mean conductance of coherent magnetic multilayers with equal or random
spacers", version 2.

**In words.** A stack of N equal magnetic layers separated by a normal metal is crossed by electrons that stay coherent. An electron meets a layer of type A
if its spin is along the magnetisation of the layer, and of type B if it is against it. The conductance (units e^2/h) is the sum over the two spins of the
transmission probability of the whole stack. The parallel state (all layers magnetised in one direction) is compared with other states.

| statement of the paper | theorem in Lean | file in `GMR/` |
|---|---|---|
| Theorem 1: one channel, equal spacers, mean over the common phase, layers with mirror symmetry, every N >= 2: both closed formulas, the formula for the difference, G_AP < G_P if the reflection amplitudes have different moduli a, b; limits 2-a-b, 2-2max(a,b), \|a-b\| | `theorem_one` | `Main` |
| Theorem 2 **for one channel**, fixed layers, independent spacer phases, N even, any set of flipped layers: G <= a^(1-t) b^t + a^t b^(1-t) <= a + b = G_P, where t is the fraction of flipped layers and a, b are now the mean transmissions of the two spins in the parallel state | `independent_spacers`; strict: `independent_spacers_strict`; alternating state, 2 sqrt(ab): `alternating_bound`, `polarisation_form` | `RandomSpacers`, `Main` |
| the same for independent random layers | `random_layers`; strict: `random_layers_strict`; what a and b are: `spin_up_parallel`, `spin_down_parallel` | `RandomLayers`, `Instances` |
| Proposition 5: the same bound for three fixed layers | `three_layers_bound`; strict: `three_layers` | `Instances`, `RandomSpacers` |
| Theorem 3 (a): three dimensions, one given stack, no average, equal spacers of thickness D, layers with mirror symmetry, every N >= 2: limits for D to infinity; there is D_0 such that G_AP < G_P for all D > D_0 | `tendsto_equal`, `theorem_three_limits`; `giant_magnetoresistance_equal` | `ThreeDim`, `Main` |
| Theorem 3 (b): spacers D d_j with rationally independent d_j, no mirror symmetry, N = 3 or N even | `tendsto_generic`; `giant_magnetoresistance_generic` | `ThreeDim` |

**Not checked in Lean:**

* Theorem 2 and Proposition 4 of the paper for two or more channels mixed by random unitary matrices;
* Propositions 6 and 7 (deviations of the spacer thicknesses);
* the examples of the section "When the order is reversed" (two simpler ones are proved here, see below);
* all numbers for Co/Cu and Fe/Cr, the table and the figure.

There is no explicit value of D_0, neither here nor in the paper. Spin flips, roughness, real band structure and current in the plane are not part of the model.

## Where to begin

Read `GMR/Defs.lean`: all definitions of the model, with Mathlib only, and one short proof.

* `Scatterer`, `Unitary`, `Mirror`: the amplitudes (r, t; r', t') of a layer, conservation of the current, mirror symmetry;
* `comp`: two scatterers in series; `comp_waves` proves this formula from the matching of the waves;
* `stack`, `stackT`: N layers and their transmission probability |t|^2;
* `seen`, `parallel`, `alternating`: which type an electron meets;
* `conductanceEqual`, `conductanceIndep`, `conductance3D`: mean over one phase, mean over independent phases, sum over the transverse wave vectors without a
  mean. (`conductanceRandom`, for random layers, is in `GMR/RandomLayers.lean`; `flipped`, the number of flipped layers, in `GMR/RandomSpacers.lean`.)

Then read the statements in `GMR/Main.lean`, or `axioms.txt`, which has all definitions, statements and axioms in one place. What follows `:= by` is proof and
need not be read. Lean checks that the proofs prove the statements. That the statements say what the words above say has to be checked by a reader.

Remarks for this reader:

* The phase in the definitions is the one of a single passage of the spacer; it is uniformly distributed exactly if the phase of a round trip, used in the
  paper, is. The phases of the reflection amplitudes are arbitrary.
* Lean sets x/0 = 0 and the integral of a function that is not integrable to 0. Neither plays a role: for unitary layers with t != 0 the denominators in `comp`
  are not zero, a stack that contains a layer with t = 0 has transmission 0, and all functions under the integral signs are integrable (`integrable_equal`,
  `integrable_indep`, `integrable_random`, `integrable_3D`; positive means: `conductanceIndep_pos`, `conductanceRandom_pos`).
* `stackT S u 0` is the same as `stackT S u 1`. All theorems of the paper have N >= 2.
* In `theorem_three_limits` the closed formulas are stated for layers with t != 0 at every k inside the Fermi disc. The other theorems on three dimensions do not
  need this. They assume that the amplitudes are measurable functions of k.

## The theorems are not empty, and the hypotheses are needed

`GMR/Instances.lean` and `GMR/Check.lean` prove:

* layers with the reflection amplitudes 3/5 and 4/5 satisfy the hypotheses of Theorem 1; for two layers the conductances are 481/697 (parallel) and 288/481
  (alternating), for many layers they tend to 3/5 and 2/5 (`numbers_two`, `instance_one`);
* instances of Theorem 2 with a layer without mirror symmetry and with random layers, of Proposition 5, and of Theorem 3 (a) and (b) with thin barriers of
  transmission 1/(1+(u/2k_z)^2), u = 1/20 and 1/5, Fermi wave number 1 (`instance_two`, `instance_two_random`, `instance_five`, `instance_three_equal`,
  `instance_three_generic`);
* without the mean over the phase the order can be reversed: 1 + 64/289 < 32/25 (`fixed_phase_fails`);
* with spacers of thickness zero the order can be reversed in three dimensions (`thin_spacers_fail`), so "thick enough" is needed;
* one layer shows no effect (`one_layer`), and neither do two equal types (`no_difference`); the reversed inequality is false (`reversed_fails`).

## How to compile

Lean 4.35.0 and Mathlib v4.35.0, commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (fixed in `lean-toolchain` and `lake-manifest.json`).

With [elan](https://github.com/leanprover/elan) installed, in a new terminal and in this folder:

    lake exe cache get        # downloads the compiled Mathlib, several GB
    sh build.sh               # compiles the files, compares the output with axioms.txt, runs the control; last line: DONE

If you already have a Lean project with exactly this Mathlib, `sh build.sh PATH_TO_THE_PROJECT` uses it and writes nothing there. `lake build` also
compiles the files, without the comparison and the control. The compiler prints warnings about style; they do not matter.

A complete build of the fourteen files from an empty folder took about two minutes on a Linux machine with four threads, after three minutes for the toolchain and the download of Mathlib. (`GMR/Instances.lean` and `Control.lean` were not part of that run; they were compiled on one Mac.)

## Axioms

`Statements.lean` prints the definitions, the statements and the axioms; `axioms.txt` is its output. For every theorem it says

    depends on axioms: [propext, Classical.choice, Quot.sound]

or fewer. These are the three standard axioms of Lean and Mathlib. There is no `sorry` and no `native_decide`.

## Control

`Control.lean` repeats two theorems word for word and changes one thing at a time: the order reversed, the mean over the phase left out, one layer allowed,
N odd in place of even, every thickness in place of large thickness. `build.sh` checks that the compiler accepts the two and refuses the five.
(A refusal only shows that this proof does not give the changed statement. That the changed statements are false is proved for the first three and the last
one, see above. For odd N >= 5, fixed layers and one channel the question is open.)

## Second check

    sh recheck.sh             # after build.sh; with PATH_TO_THE_PROJECT as above
    sh nanoda.sh              # after build.sh; with PATH_TO_THE_PROJECT as above

`recheck.sh` replays all declarations with `leanchecker`, a program that comes with Lean, one file per run. `nanoda.sh` writes the theorems with everything they
use as text and has them checked by `nanoda`, a proof checker written in Rust, independently of Lean's kernel; it comes with the toolchain of Lean 4.35.0.

Results of 30 December 2026 on that second machine (Linux, empty folder, all files of `GMR/` except `Instances.lean`): `leanchecker` accepted all fourteen files; `nanoda` checked 64,676 declarations without a type error (its only message is that it does not print the axioms). `GMR/Instances.lean`, which contains `three_layers_bound`, has not been through the second machine.

## Files

| file in `GMR/` | content |
|---|---|
| `Defs` | the definitions; the matching of the waves |
| `Stack` | a stack of layers with mirror symmetry as two polynomials |
| `Circle` | means over a phase; subtraction of the poles on the circle |
| `Poly` | the closed form of the polynomials |
| `EqualSpacers` | Theorem 1 |
| `Resistor` | the mean over one spacer in the variable 1/T - 1 |
| `Words` | sequences of two types of layers, Cauchy-Schwarz, three layers |
| `RandomSpacers` | Theorem 2 for one channel and fixed layers; three layers |
| `Transform` | two different laws of the transmission are separated by the mean |
| `RandomLayers` | Theorem 2 for one channel and random layers |
| `Fermi` | the Riemann-Lebesgue lemma on the Fermi disc; several phases at once |
| `ThreeDim` | Theorem 3 |
| `Check` | smallest cases, a wrong variant |
| `Main` | Theorem 1 and the closed limits of Theorem 3 in one statement each |
| `Instances` | explicit layers for each theorem, integrability, Proposition 5 for the stack, false variants |

## Licence

Copyright (c) 2026 Arhan Canli. The files in this folder are released under the Apache License 2.0, the licence of Mathlib; see `LICENSE`.
