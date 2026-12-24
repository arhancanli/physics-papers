# No magnetic flux below an explicit applied field, from two inequalities for the energy of the matter: a proof in Lean 4

This folder contains a formal proof of a criterion. It belongs to the paper "A criterion for no magnetic flux below an explicit applied field: two inequalities for the energy of lattice matter", version 1.
The two inequalities are hypotheses. They are proved in this folder for hard-core bosons at half filling (even L >= 10^10) and for no other matter; see "What is not here".
**Start with `NoFluxStatement.lean`:** 82 lines, only Mathlib is needed, every definition and the four statements.

**The setting.** On the periodic lattice (Z/L)^3 a gauge field A is a real number A_b on every bond. The energy of the matter is **any** real function E(A), a variable of the theorem. The magnetic
field B is a real number on every plaquette, equal to the curl of A up to multiples of 2 pi q, and without monopoles: the flux out of every unit cube is zero. q = 1 is for particles that see
the phase A, q = 2 for electrons when A is the phase of a pair. An applied field h acts in direction 3, and g > 0 is a coupling constant:

    G(A,B) = E(A) + (1/(2 g^2)) sum over plaquettes p of (B_p - H_p)^2,      H_p = h on the plaquettes orthogonal to direction 3, H_p = 0 on the others.

Let M(A) be the largest sum of numbers W_x >= 0 with sum_x W_x |f_x|^2 <= sum over bonds b = (x,y) of |f_x - e^{i A_b} f_y|^2 for all f.

**The two hypotheses** (`LocalMatter E a C`), for all A and with a > 0:

    E(A) >= E(0)      and      E(A) - E(0) >= a M(A) - C.

**The theorems.** Let 1/H_1 = 1/pi + pi/(g^2 a).

| name | statement |
|---|---|
| `NoFlux.fluxCosts` | The flux through all planes orthogonal to direction 3 is the same number 2 pi q m, and G(A,B) - G(0,0) >= (2 pi/g^2)(H_1 - \|h\|) \|q m\| L - C. |
| `NoFlux.noFluxBelow` | If \|h\| < H_1 and L > C g^2/(2 pi (H_1 - \|h\|)), then the state without field has the least energy, and **every** field of least energy has B = 0 on **every** plaquette, and E(A) = E(0). |
| `NoFlux.noFluxLarge` | For a family E_L on the even tori L >= L_1 with the same a and C, and \|h\| < H_1: there is one size from which on no field of least energy has B different from 0 anywhere. |
| `NoFlux.fluxAbove` | If \|h\| > pi q, q >= 1, then every field of least energy has B different from 0 on some plaquette. Only E(A) >= E(0) is used. |
| `NoFlux.bosons_local` | The two hypotheses hold for E(A) = lowest energy of hard-core bosons with the hopping phases A (hopping amplitude 1, all particle numbers together), with a = 1/3000, C = 4, for even L >= 10^10. |

## What is not here

* **The hypotheses for other matter.** The criterion is not a theorem about every kind of matter. The two inequalities are proved here for hard-core bosons at half filling only. For quantum rotors, for bosons at
  other densities and for electrons in some designed lattices they, or weaker forms, are proved on paper, see Section 6 of the paper. For electrons nothing of this kind is proved in this folder.
* **Not the best threshold.** H_1 is a lower bound for the field at which flux enters. It is not the critical field, and it is not the best number that follows from the two hypotheses: the paper has a larger one
  (Theorem 4.1), not in Lean.
* **The weaker inequality** with a multiple of sum B_p^2 (Theorem 5.1 of the paper), and the statement without E(A) >= E(0) (Proposition 5.2).
* **No surface, no currents.** The torus has no boundary. Nothing is proved about the decay of a field inside a sample.
* **A classical static field**, in three dimensions. There are no photons and no fluctuations of the field. Temperature enters only in so far as E may be a free energy.
* **B = 0, not A = 0.** A small twist of the phases around the torus is not excluded.
* `fluxAbove` is elementary: flux 2 pi q through one straight column of plaquettes is not felt by the matter at all.
* For ONE size the second hypothesis holds for every E with E(A) >= E(0), with a constant C that grows like L^3 (`Examples.M_le_volume`). Then the condition on the size in `noFluxBelow` is not met. The content is
  that C does not depend on the size.

## The proof

1. *Flux forces a gradient.* In a plane torus with flux 2 pi k: sqrt(|k|) <= sqrt(M(A)/2) + (sum B^2)^(1/2)/(2 pi). Go around a plaquette along great circles of the unit sphere, from one vector to the next, and
   turn the phase at constant speed, in total by pi - B_p. The curve leads from a vector psi to -psi, so its length is at least pi. Add up over the plaquettes. The numbers W_x are read off from a configuration
   of unit vectors of least energy, in one dimension more than there are sites. (`Flux/Arc`, `Flux/Main`, `Flux/Dual`)
2. *Three dimensions.* The numbers W_x of the planes orthogonal to direction 3 together satisfy the condition in M(A); without monopoles k is the same in all planes. (`Flux/Slice`)
3. *The balance.* (`NoFlux.lean`) The second hypothesis and steps 1 and 2 give the price of a flux quantum; the first hypothesis settles the case of no net flux.
4. *Hard-core bosons.* (`Flux/Final` and the files of `XYLocal`, `XYTwist`, `LatticeSum`) See the README of `hard-core-critical-field/lean` in the same collection.

Section 3 of the paper is this proof in words.

## Examples and changed statements

`NoFluxExamples.lean` contains: E = a M(A) satisfies both hypotheses with C = 0, for every a > 0 (`aM_local`); C is never negative (`C_nonneg`); without matter, E = 0, flux enters as soon as |h| > pi/L^2 (`no_matter`),
so the second hypothesis cannot be left out. And it proves that four changed statements are **false**:

| changed statement | |
|---|---|
| `noFluxBelow` with 1/(2 pi) in the place of 1/pi in 1/H_1 | `big_false` |
| `noFluxBelow` without the condition on the size | `everySize_false` |
| `fluxCosts` without the constant C | `noConstant_false` |
| `fluxAbove` with pi q/2 in the place of pi q | `half_false` |

## How to compile

Lean 4.35.0 and Mathlib v4.35.0, commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (fixed in `lean-toolchain` and `lake-manifest.json`).
With [elan](https://github.com/leanprover/elan) installed, in a new terminal and in this folder:

    lake exe cache get        # downloads the compiled Mathlib, several GB
    sh build.sh               # compiles the files, compares the output with axioms.txt, runs the control; last line: DONE

If you already have a Lean project with exactly this Mathlib, `sh build.sh PATH_TO_THE_PROJECT` uses it and writes nothing there. To compile only the criterion, without the bosons:

    sh build.sh . NoFluxStatement Flux.Def Flux.Arc Flux.Main Flux.Dual XYTwist.Def XYTwist.Fold XYTwist.Cut XYTwist.Torus Flux.Slice NoFlux

Measured on a Linux machine with four processors, up to four files at the same time: 44 files, the longest one 67 seconds, at most 7.3 GB of memory for one file (`logs/build.log`; `axioms.txt` is the output of `Check.lean` in this build).
The compiler prints warnings about style; they do not matter.

## Axioms

`Check.lean` prints the definitions, the statements and the axioms; `axioms.txt` is its output. The theorems named above depend on `propext`, `Classical.choice` and `Quot.sound` only, the three standard axioms of Lean
and Mathlib. There is no `sorry` and no `native_decide`. A finite sum over closed walks (`wgo_le` in `LatticeSum/PT2Walk.lean`) and some tables of whole numbers in `LatticeSum/PTNumber.lean` are evaluated by the
kernel of Lean itself; no compiled code is trusted. They concern the bosons only.

## Control

`Control.lean` gives the proofs of `noFluxBelow`, `fluxCosts` and `fluxAbove` directly to the kernel, with the original statement and with changed statements. The kernel has to accept the three originals and to refuse
six changed ones; `build.sh` checks this. **What a refusal shows:** this proof does not prove the changed statement. **What it does not show:** that the changed statement is false. Of the six, four are false, which is
proved separately (table above). One, with 2/pi in the place of 1/pi, is true, because it is weaker (`small_true`); the original proof is refused all the same, since it is a proof of something else.
And for one, with pi/2 in the place of pi in the second term of 1/H_1, the control decides nothing.

## Second check

    sh recheck.sh             # after build.sh; with PATH_TO_THE_PROJECT as above; last line: DONE

replays all declarations of these files with `leanchecker`, one module per run, and checks the main theorems with everything they depend on, Mathlib included, with `nanoda`, a proof checker written in Rust
independently of Lean's kernel. Both programs come with the Lean toolchain. For these files `leanchecker` accepted all 44 modules, and `nanoda` reports: `Checked 72059 declarations with no typechecker errors` (`logs/recheck.log`).
(`nanoda` adds that it cannot print the list of axioms.) Mathlib itself is not replayed with `leanchecker`; `nanoda` checks the part of it that the theorems use.

## How it was checked

The definitions were compared line by line with the model of the paper, and the published theorem on hard-core bosons (`Meissner.noFluxBelow` in `hard-core-critical-field/lean`) was derived again from the criterion
and `bosons_local` (this additional file is not in this folder). This was done by AI systems, one of which had not taken part in the proof. The files `NoFluxStatement.lean`, `NoFlux.lean` and `NoFluxBosons.lean` differ
from the files checked then only in headers, `import` lines and comments. `NoFluxExamples.lean` was written later; its statements were compared with the paper by another AI system. No human expert has reviewed these files.

## Files

| folder or file | content |
|---|---|
| `NoFluxStatement.lean`, `NoFlux.lean` | the definitions and the statements; the proofs |
| `NoFluxBosons.lean` | the two hypotheses for hard-core bosons, and the theorem for them |
| `NoFluxExamples.lean` | examples and changed statements |
| `Flux/`, `XYLocal/`, `XYTwist/`, `LatticeSum/` | 40 files of `hard-core-critical-field/lean` of the same author, unchanged; the README there describes them. "The paper" in their comments is "A positive lower critical field for hard-core lattice bosons at half filling" or a paper named there. The criterion needs `Flux/Def`, `Arc`, `Main`, `Dual`, `Slice` and `XYTwist/Def`, `Fold`, `Cut`, `Torus` only; the bosons need the rest |
| `Check.lean`, `axioms.txt`, `Control.lean`, `build.sh`, `recheck.sh` | see above |
| `logs/` | the output of a complete build, of the control and of `recheck.sh` for the files in this folder |

## Licence

Copyright (c) 2026 Arhan Canli. The files in this folder are released under the Apache License 2.0, the licence of Mathlib; see `LICENSE`.
