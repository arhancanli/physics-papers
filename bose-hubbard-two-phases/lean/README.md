# Two phases of the Bose-Hubbard model, checked in Lean 4

This folder contains the complete formal proof of the theorem of the paper "Condensate and insulator in one Hamiltonian: a machine-checked
proof for the Bose-Hubbard model".

The Hamiltonian on the periodic lattice (Z/L)^3 is

    H = - sum_x sum_(j=1,2,3) (a_x^* a_(x+e_j) + a_(x+e_j)^* a_x) + (U/2) sum_x a_x^* a_x^* a_x a_x

and the number of bosons is exactly L^3, one per site.

* For L >= 30000 and 0 < U <= 5.5 every ground state has more than 30 per cent of its particles at momentum zero.
* For L >= 2 and U >= 468, for every ground state: no one-particle state holds more than 2 particles; every state with L^3 particles that is
  orthogonal to the ground state has energy at least U - 170 above it; adding a particle and removing a particle cost together at least U - 170.
* Ground states exist, and two of them differ by a phase only.

Nothing is proved for 5.5 < U < 468. So there is no statement about the transition itself, nor about superfluid flow, positive temperature,
other densities or other dimensions.

## Where to begin

Read `BoseHubbard/Plain.lean`. It states the theorem with notions of Mathlib only: states are polynomials in variables `X_x`, one for each
site, and the inner product and the Hamiltonian are written out. About 40 lines of definitions (`Plain.Site`, `unit`, `IP`, `Ham`, `Has`, `En`,
`Ground`, `ann`, `zero`, `rho`) and three statements have to be compared with the paper:

* `explicit_plain`: the theorem with all its numbers;
* `two_phases_plain`: the form "there are s > 0 and L_0 such that ...; for every epsilon > 0 there is L_1 such that ...";
* `density_matrix_plain`: for U >= 468 every eigenvalue of the one-particle density matrix lies between 0 and 2.

What follows `:= by` is proof and need not be read. Lean checks that the proofs prove the statements. That the statements say what the words
above say has to be checked by a reader.

The same theorems with creation and annihilation operators are in `Condensate.lean` (`condensate`), `Insulator.lean` (`insulator`, `charge_gap`,
`transition`), `AnyState.lean` (`no_state`) and `TwoPhases.lean` (`neutral_gap`, `two_phases`). `neutral_gap` speaks about eigenvalues other than the
lowest one; that the lowest one is simple is `ground_unique_phase`, and both together give `gap_perp`, the gap above the ground state on its
orthogonal complement. `Textbook.lean` proves that the Fock space and its operators have the properties that determine them up to a unitary map.

## How to compile

Lean 4.35.0 and Mathlib v4.35.0, commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (fixed in `lean-toolchain` and `lake-manifest.json`).

With [elan](https://github.com/leanprover/elan) installed, in a new terminal and in this folder:

    lake exe cache get        # downloads the compiled Mathlib, several GB
    sh build.sh               # compiles the files, compares the output with axioms.txt, runs the control; last line: DONE

If you already have a Lean project with exactly this Mathlib, `sh build.sh PATH_TO_THE_PROJECT` uses it and writes nothing there. `lake build`
also compiles the files, without the comparison and the control.

Measured on a laptop (Apple M5 Pro) in a clean copy of this folder: 15 minutes for the 30 files, one after the other, and the control, with two threads and other programs
running; the largest file needs about 3.7 GB of memory. The compiler prints warnings about style and about old names of lemmas in Mathlib; they do not matter.

## Axioms

`Check.lean` prints the definitions, the statements and the axioms; `axioms.txt` is its output. For the main theorem it says

    'explicit_plain' depends on axioms: [propext, Classical.choice, Quot.sound]

These are the three standard axioms of Lean and Mathlib; no other axiom occurs in the list. There is no `sorry` and no `native_decide`: the
numerical step, a sum of 110592 integers in `LatticeSum.lean`, is evaluated by the kernel.

## Control

`Control.lean` repeats theorems of the project with their proofs: twice word for word, and four times with one number in the statement
changed (`U <= 1000` for the condensate; for the insulator `U >= 5`, or at most 1 particle, or the full amount `U` for an added particle).
In the first of the four the number is also changed where the proof repeats it.
`build.sh` checks that the compiler accepts the unchanged parts and refuses each of the changed ones. `BoseHubbard/FalseStatements.lean` goes further:
it proves that the bound `gamma_0 <= 2` is false from `U >= 5` on, and that the bound on the condensate is false up to `U <= 468`.

## Second check

    sh recheck.sh             # after build.sh; with PATH_TO_THE_PROJECT as above

replays all declarations of these files with `leanchecker`, and checks the main theorems with everything they depend on, down to the axioms, with
`nanoda`, a proof checker written in Rust independently of Lean. Both programs come with the Lean toolchain. For these files
`leanchecker` accepted all 30 files, and `nanoda` reports: `Checked 36784 declarations with no errors`. Both together took 26 minutes on the same laptop,
one step after the other; the largest step (writing the export file) needs about 3 GB of memory.

## Files

| file in `BoseHubbard/` | content | section of the paper |
|---|---|---|
| `Fock`, `Variational`, `Positivity`, `Model` | Fock space; lowest eigenvalue; operators with non-negative amplitudes; the Hamiltonian on a finite graph and its ground state | 3.2 |
| `Folding`, `Tensor`, `Convexity` | two copies, opposite phases, strict convexity of the energy | 3.3 |
| `SecondOrder` | the second-order inequality | 3.4 |
| `Torus`, `Occupation`, `InfraredBound`, `Statements` | momentum modes, sum rule, the infrared bound | 3.5 |
| `SumRules`, `Moments`, `LatticeSum` | chemical potential, particle number, kinetic energy; sums of `ε`, `ε²`, `1/ε` over the momenta | 3.2, 3.6, 3.7 |
| `Excluded35`, `Excluded30` | the excluded values of the condensate | 3.8 |
| `Continuity`, `Condensate` | continuity in `U`; the theorem on the condensate | 3.9 |
| `Excitations` | the product of excitations, the conjugated hop | 4.2, 4.3 |
| `WeightedSums` | weighted sums over configurations | 4.4 |
| `FixedPoint` | the solution of the equation for `v` | 4.5 |
| `ChargeGap`, `NeutralGap` | the gaps on a finite connected graph | 4.6 |
| `Insulator`, `AnyState`, `TwoPhases` | the theorem on the insulator; both phases in one statement | 4.7 |
| `Textbook`, `Plain`, `FalseStatements` | for the reader: properties of the objects; the theorem with Mathlib notions only; two false statements | 2.3, 5.3, 5.5 |

## Licence

Copyright (c) 2026 Arhan Canli. The files in this folder are released under the Apache License 2.0, the licence of Mathlib; see `LICENSE`.
