# Zero conductivity of the honeycomb Hubbard model at strong repulsion, checked in Lean 4

This folder contains a formal proof of Theorems 2 and 3 of the paper "Repulsion turns the semimetal of the honeycomb Hubbard model into an insulator: zero conductivity at strong
coupling", version 2.

**In words.** Electrons on the honeycomb lattice, the lattice of graphene, one per site on average, hop between neighbours (amplitude t) and repel each other on the same site (energy U). If
U > 6 (1 + sqrt 2) t = 14.49 t, the conductivity at zero temperature, defined by the formula of Kubo for the infinite system, is exactly zero. The limits are taken in the order size, temperature,
frequency.

| statement of the paper | theorem in Lean | file in `ZeroConductivity/` |
|---|---|---|
| Theorem 2, all parts in one statement | `theorem_two` | `Summary` |
| (a) bound for the conductivity of an L x L torus at the inverse temperature beta and the frequency p | `sigma_bound` (`sigma_sharp`: smaller numbers) | `Main` |
| (b) zero conductivity: with epsilon; with upper limits; with limits, if they exist | `conductivity_eps`; `conductivity_zero`; `conductivity_limits` | `Main` |
| (c) on the torus the current leads from a ground state only to energies at least E0 + 2 Delta | `no_absorption` | `Absorb` |
| (c) in the infinite system the frequencies below 2 Delta have no weight, a Drude peak included | `no_weight` | `Weight` |
| (d) at positive temperature the weight of the frequencies up to eps is at most a constant times beta exp(-beta (Delta - eps/2)) | `weight_bound`, `weight_volume` | `Weight` |
| the conductivity at imaginary frequency expressed by these weights | `kubo_real` | `Weight` |
| Theorem 3, the selection rule, on every finite graph with two sublattices | `selection_rule` | `Rule` |
| Lemma 3.1 with Lemma 3.2; bounds (4.1) and (4.5) | `pair_bound`; `corr_bound`, `static_bound` | `Limit`; `Currents`, `Cuts` |

**Not checked in Lean:**

* the conducting side: that the conductivity is (pi/2) e^2/h for small U is a theorem of Giuliani, Mastropietro and Porta. It is quoted in the paper, not proved there and not proved here. So Lean
  does not prove that there is a transition;
* Proposition 3.3 (Grover's bound for the charge gap), which Theorem 2 does not need; Lemma 3.1 with the norm of the hopping matrix (here: the largest row sum, on the honeycomb lattice the same number 3t);
* Table 1, the remarks, the numerical tests.

## Where to begin

`Statements.lean` explains the torus, the hopping, U, density one, the current, the formula of Kubo, the units and the order of the limits in words and states the main theorem for a physicist. `axioms.txt` is its output:
all statements, all definitions, all axioms in one place.

* `ham`: H = -t sum (c\*\_xs c\_ys + h.c.) + (U/2) sum (n\_z - 1)^2 on the space of all electron numbers. `density_one`: with this choice of the energy the mean number of electrons is exactly one at every site, for
  every size and temperature (half filling, grand canonical ensemble).
* `curJ`: the current; `charge_conservation` relates its parts to i [H, n\_z]; `current_zero`: its mean is zero, so the correlation in the formula of Kubo need not be truncated.
* `corr`: Tr(e^{-(beta-tau)H} X e^{-tau H} Y) / Tr e^{-beta H}. `kub`, `sigma`: the formula of Kubo; `kubo_with_traces` shows it written out.
* `Mats p`: the inverse temperatures for which p is a Matsubara frequency, p beta in 2 pi Z.
* `Dl U w` = sqrt((U/2 - w)^2 - 2 w^2), `Cw U w` = (U/2 + (sqrt 2 - 1) w) / Dl U w, with w = 3t: Delta and C of the paper.
* `reSig`, `wgt`: the real part of the conductivity at real frequency, a finite sum of atoms on a finite torus, and the sum of the absolute weights with |omega| <= eps.

What follows `:= by` is proof and need not be read. Lean checks that the proofs prove the statements. That the statements say what the words say has to be checked by a reader.

Remarks for this reader:

* e > 0 is the elementary charge and an electron has the charge -e: `curJ` is the current of particles of charge -e, as `charge_conservation` shows. Only e^2 enters the conductivity.
* In (b) the bound is uniform for beta >= beta0 with a number beta0 that is not computed (`sigma_limsup`, file Main).
* The conductivity is in units of e^2, with hbar = 1; the value (pi/2) e^2/h of the semimetal is e^2/4.
* `lowest H N` is an infimum over the energies with N electrons. If there is no state with N electrons, it is 0 by the convention of Mathlib; for two or more sites there are states with V + 2 electrons.
* The torus needs L >= 2. For large L nothing else is assumed.

## The theorems are not empty, and hypotheses are needed

`ZeroConductivity/Instances.lean`: U = 15 t is above the threshold (`threshold_15`), 14.4 t is below it (`below_144`); at U = 15 t the number 2 Delta is exactly 3 t (`gap_15`); part (a) for the torus with 8 sites (`small_torus`); every
frequency belongs to arbitrarily low temperatures (`matsubara`); for two sites joined by a bond, any hopping and any U > 0 the hypotheses of the selection rule hold (`two_sites`).

`Control.lean` repeats two theorems and changes one thing at a time: threshold 4t, threshold 12t (sqrt 2 replaced by 1), the other order of the limits, frequencies that do not belong to the temperature, 3 Delta in place of 2 Delta, a
state that is not a ground state. `build.sh` checks that the compiler accepts the two and refuses the six. (A refusal only shows that this proof does not give the changed statement.)

## How to compile

Lean 4.35.0 and Mathlib v4.35.0 (the exact commit is fixed in `lake-manifest.json`).

With [elan](https://github.com/leanprover/elan) installed, in a new terminal and in this folder:

    lake exe cache get        # downloads the compiled Mathlib, several GB
    sh build.sh               # compiles the files, compares the output with axioms.txt, runs the control; last line: DONE

If you already have a Lean project with exactly this Mathlib, `sh build.sh PATH_TO_THE_PROJECT` uses it and writes nothing there. `lake build` compiles the 29 files of `ZeroConductivity`, without the comparison and the
control. The compiler prints warnings about style; they do not matter.

## Axioms

For every theorem `axioms.txt` says

    depends on axioms: [propext, Classical.choice, Quot.sound]

These are the three standard axioms of Lean and Mathlib. There is no `sorry` and no `native_decide`.

## Second check

    sh recheck.sh             # after build.sh; with PATH_TO_THE_PROJECT as above

`recheck.sh` replays all declarations with `leanchecker`, a program that comes with Lean, one file per run, and then runs `nanoda.sh`. This writes the theorems with everything they use as text and has them checked by
`nanoda`, a proof checker written in Rust, independently of Lean's kernel; it comes with the toolchain of Lean 4.35.0.
Both see the theorems of the modules. The four theorems of `Statements.lean` (`zero_conductivity`, `zero_conductivity_limits`, `kubo_with_traces`, `absorption_threshold`) are the module theorems written out, one term each; they are checked by the compiler only.

On 31 December 2026 the whole folder was built again from an empty project on a second computer (Linux), with the same files up to the name in the copyright line. The build finished without an error and printed the same axioms
as `axioms.txt`; `Control.lean` was refused where it must be. `leanchecker` accepted every module, one run per file, and `nanoda` checked 64975 declarations without a type error.

## How the proof goes

A symmetry of the model, the pseudospin, turns the correlation of two currents into the correlation of two operators that add and remove a pair of electrons. The two added electrons are followed through space and imaginary time as
two curves; everything else sums up to a partition function that cancels. The curves pay U/2 per unit of time, so the correlations decay exponentially, uniformly in the size. The part of the formula of Kubo that does not vanish by itself
for small frequencies is moved by gauge invariance to two distant cuts of the torus, where it is exponentially small. The method of the curves is due to T. Grover (arXiv:2612.19847).

| file in `ZeroConductivity/` | content |
|---|---|
| `Fock` | matrices of the electrons, anticommutation relations |
| `Pseudospin`, `Rule` | pseudospin; the selection rule on a finite graph |
| `Holder`, `Trotter` | an inequality of Hoelder type for traces with 2^m factors; the product formula of Trotter |
| `Paths`, `Follow` | a trace as a sum over histories; the two curves of a history, the lemma that sums over the rest |
| `Hops`, `Site`, `Weights`, `Bounds`, `Discrete` | the weight of a history in discrete time and its bound |
| `Super`, `Scalar`, `Ham`, `Limit` | the supersolution for the sum over one curve; the limit of continuous time |
| `Integrals`, `Ward` | integrals over imaginary time; the identity for a gradient; the rotation of the pseudospin |
| `Honeycomb`, `Currents` | the torus, the current, the conductivity; bound for the current correlations |
| `Static`, `Cuts` | the static part, two distant cuts |
| `Main` | Theorem 2 (a) and (b) |
| `Absorb`, `Weight` | Theorem 2 (c) and (d) |
| `Density` | density one, mean current zero, conservation of the charge |
| `Instances`, `Summary`, `Axioms` | examples; Theorem 2 in one statement; the axioms |

## Licence

Copyright (c) 2026 Arhan Canli. The files in this folder are released under the Apache License 2.0, the licence of Mathlib; see `LICENSE`.
