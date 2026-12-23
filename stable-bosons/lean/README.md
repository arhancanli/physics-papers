# Convexity of the energy in the particle number for lattice bosons, checked in Lean 4

This folder contains the formal proof of the main theorem of the paper "Stable polynomials and convexity of the energy in the particle number for lattice
bosons with on-site repulsion", for finite repulsion.

Bosons hop on a finite set of sites with amplitudes t_xy >= 0 and repel each other on the same site:

    H = - sum_(x != y) t_xy a*_x a_y + sum_x v_x n_x + sum_x (U_x / 2) n_x (n_x - 1),      0 <= U_x < infinity, v_x any real numbers.

E(N) is the lowest energy of N bosons. chi_N is the vector with the components 1 / sqrt(prod_x n_x!) in the occupation basis. For every N >= 1, on every
finite graph, connected or not:

    E(N+1) + E(N-1) >= 2 E(N)                                                                (t symmetric)
    N d_N(b)^2 >= (N+1) d_(N-1)(b) d_(N+1)(b),   d_N(b) = <chi_N, exp(-b H_N) chi_N>,        for every b >= 0

The energies belong to temperature zero. The second inequality is a statement at one imaginary time b, not about a thermal state.

**Not checked in Lean:**

* hard cores, U_x = infinity;
* the case of equality for U = 0 in the second inequality on more than one site;
* strict convexity on connected graphs (the Lean files in the folder `bose-hubbard-two-phases` of the same collection contain it), and all other theorems of the paper (the counterexamples except attraction on one site, hard cores with neighbour
  coupling, bosons on the line, pair amplitudes, tori, the coherent removal of particles).

All files were compiled again from the published sources and replayed with leanchecker; the theorems named here, with everything they use, were also accepted by nanoda, a proof checker written in Rust independently of Lean's kernel.

## Where to begin

Read `BoseConvex/Model.lean`: it defines the configurations `Conf`, the matrix `ham` of H_N in the occupation basis and the number `energy`, with Mathlib only.
In the Lean files `μ` stands for v. The numbers d_N(b) are `heat` in `BoseConvex/Heat.lean`, with the vector `chi`. The theorems:

* `BoseHubbard.energy_convex` in `BoseConvex/Final.lean`;
* `BoseHubbard.finite_time` in `BoseConvex/Heat.lean`. The hopping amplitudes need not be symmetric there.

These theorems show that the definitions mean what the words say:

* `energy_isLeast`: `energy` is the smallest eigenvalue of the matrix `ham`;
* `heat_series`: `heat` is the power series sum_k (-b)^k / k! <chi_N, H_N^k chi_N>;
* `one_site`, `one_site_gap`, `one_site_heat`, `free`, `two_sites_free`, `ham_two_sites`: values that can be checked by hand;
* `fails_for_attraction`: the convexity is false for U = -1 on one site;
* `finite_time_sharp`: on one site with U = 0 there is equality, so the constant (N+1)/N cannot be improved.

What follows `:= by` is proof and need not be read. Lean checks that the proofs prove the statements. That the statements say what the words above say has
to be checked by a reader.

## How to compile

Lean 4.35.0 and Mathlib v4.35.0, commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (fixed in `lean-toolchain` and `lake-manifest.json`).

With [elan](https://github.com/leanprover/elan) installed, in a new terminal and in this folder:

    lake exe cache get        # downloads the compiled Mathlib, several GB
    sh build.sh               # compiles the files, compares the output with axioms.txt, runs the control; last line: DONE

If you already have a Lean project with exactly this Mathlib, `sh build.sh PATH_TO_THE_PROJECT` uses it and writes nothing there. `lake build` also
compiles the files, without the comparison and the control. Measured on a laptop (Apple M5 Pro) in a clean copy of this folder: 9 minutes for the 13 files, one after
the other, with LEAN_OPTS="-j2 -M7500" and other programs running. The compiler prints warnings about style; they do not matter.

## Axioms

`Check.lean` prints the definitions, the statements and the axioms; `axioms.txt` is its output. For every theorem it says

    depends on axioms: [propext, Classical.choice, Quot.sound]

These are the three standard axioms of Lean and Mathlib. There is no `sorry` and no `native_decide`.

## Control

`Control.lean` repeats the two theorems word for word, and once with one change each: `U x ≤ 0` in place of `0 ≤ U x`, and the constant N + 2 in place of N + 1.
`build.sh` checks that the compiler accepts the two and refuses the other two.

## Second check

    sh recheck.sh             # after build.sh; with PATH_TO_THE_PROJECT as above

replays all declarations with `leanchecker`, a program that comes with Lean, one file per run. (One run over all files needs more than 30 GB of memory.)
It accepted all 13 files, in 10 minutes on the same laptop.

    sh nanoda.sh              # after build.sh; with PATH_TO_THE_PROJECT as above

writes the theorems named above, with everything they use, as text and has them checked by `nanoda`. This program is written in Rust, independently of Lean's
kernel; it comes with the toolchain of Lean 4.35.0. It checked 50452 declarations without an error, in 166 seconds.

## Files

The proof is the one of Section 10 of the paper. It uses neither Trotter's formula nor Hurwitz's theorem.

| file in `BoseConvex/` | content |
|---|---|
| `Model` | the definitions |
| `OneVar`, `Newton` | polynomials in one variable without zeros in the upper half plane; Newton's inequality |
| `Stable`, `Step` | the same in several variables; the operators 1 + c z_x d/dz_y; the step T = 1 - eps H + O(eps^2) |
| `Ground` | real symmetric matrices with nonpositive elements off the diagonal |
| `Bridge`, `Final` | from the matrix to polynomials; the convexity |
| `FiniteTime`, `Heat` | powers of the step and the exponential; the inequality at every imaginary time |
| `Sanity`, `SanityHeat`, `Series` | what the definitions mean |

`logs/` holds the output of a clean build, of `leanchecker` and of `nanoda`.

## Licence

Copyright (c) 2026 Arhan Canli. The files in this folder are released under the Apache License 2.0, the licence of Mathlib; see `LICENSE`.
