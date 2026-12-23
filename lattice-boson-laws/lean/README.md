# Density correlations and excitation gaps of lattice bosons, checked in Lean 4

This folder contains the formal proofs of Theorem 1, Theorem 2 and Theorem 5, case (i), of the paper "Density correlations and excitation gaps of lattice
bosons with on-site repulsion", for finite repulsion and ground states (temperature zero).

Bosons hop on a finite set of sites with amplitudes t_xy = t_yx >= 0 and repel each other on the same site:

    H = - sum_(x != y) t_xy a*_x a_y + sum_x v_x n_x + sum_x (U_x / 2) n_x (n_x - 1),      0 <= U_x < infinity, v_x any real numbers.

The graph of the pairs with t_xy > 0 is connected. All U_x = 0 is allowed. E(N) is the lowest eigenvalue for N bosons and <.> the mean in a normalised
ground state. Put g_xy = <a*_x a_y>. Then g_xy is real and >= 0, and

1. |<n_x n_y> - <n_x><n_y>| <= g_xy^2 for x != y (Theorem 1);
2. lambda_i + lambda_j > E(N+1) + E(N-1) for N >= 1 and any two i != j of the eigenvalues of H_N, counted with multiplicity. For the two lowest ones, E(N)
   and E'(N): E'(N) - E(N) > E(N+1) + E(N-1) - 2 E(N) (Theorem 2, first inequality);
3. E(N+1) + E(N-1) - 2 E(N) >= 0 (Theorem 2, second inequality; here the graph need not be connected);
4. |g_xy g_x'y' - g_xy' g_x'y| <= <a*_x a*_x' a_y a_y'> <= g_xy g_x'y' + g_xy' g_x'y (Theorem 5, case (i)).

**Not checked in Lean:**

* hard cores, U_x = infinity;
* positive temperature: case (ii) of Theorem 5 and the trace inequality;
* all corollaries (fluctuations, density order on tori, one-dimensional chains) and Table 1.

All files were compiled again from the published sources and replayed with leanchecker; the theorems named here, with everything they use, were also accepted by nanoda, a proof checker written in Rust independently of Lean's kernel.

## Where to begin

Read the first part of `Occupation/Waves.lean`, "Textbook definitions". There a state is a complex function of the occupation numbers. It defines the operators
`ann`, `cre`, `nop`, the Hamiltonian `hamil`, the inner product `ipr`, the set `EigSet` of the eigenvalues for N bosons, the ground states `IsGround`, the
hypotheses `Hyp`, and the means `rho`, `rho2`, `gma`, `gma4`. The theorems for these definitions:

| theorem | file | statement above |
|---|---|---|
| `Occupation.density` | `Occupation/Waves.lean` | 1 |
| `Occupation.gaps_mult` | `Occupation/Levels.lean` | 2 |
| `Occupation.convex` | `Occupation/Levels.lean` | 3 |
| `Occupation.wick` | `Occupation/Waves.lean` | 4 |

They are derived from theorems on polynomials, where a_x is the derivative d/dX_x and a*_x is multiplication by X_x. These are stated with Mathlib only in
`Laws/Statement.lean` and proved in `Laws/Main.lean` (`Laws.law1`, `Laws.law2`, `Laws.four_point`). `Laws.law2` speaks of eigenvalues other than E(N). The step
to eigenvalues counted with multiplicity, and to the strict inequality also for U = 0, is `Occupation.gaps_mult`. It uses that E(N) is simple (`Occupation.simple`).

These theorems show that the definitions fit together and are not empty:

* `wv_ham`, `ip_eq`, `eig_eq`: the Hamiltonian, the inner product and the eigenvalues are the same for wave functions and for polynomials;
* `ham_act`, `energy_eq`: `energy`, the number E(N) in `gaps_mult`, is the lowest eigenvalue of H on wave functions with N particles;
* `ground_ex`: there is a normalised ground state;
* `two_sites` in `Laws/Sanity.lean`: for two sites, two bosons, t = 1 and U = 3 the eigenvalues are -1, 3 and 4; more numbers at the end of `Occupation/Levels.lean`.

`Laws.fails_with_neighbour_repulsion` in `Laws/Sanity.lean` shows that statement 1 needs the on-site form of the repulsion. For two sites, two bosons, t = 1, U = 1 and an
additional repulsion 4 n_0 n_1 the correlation has the modulus 4/5, and g^2 = 16/25.

What follows `:= by` is proof and need not be read. Lean checks that the proofs prove the statements. That the statements say what the words above say has
to be checked by a reader.

## How to compile

Lean 4.35.0 and Mathlib v4.35.0, commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (fixed in `lean-toolchain` and `lake-manifest.json`).

With [elan](https://github.com/leanprover/elan) installed, in a new terminal and in this folder:

    lake exe cache get        # downloads the compiled Mathlib, several GB
    sh build.sh               # compiles the files, compares the output with axioms.txt, runs the control; last line: DONE

If you already have a Lean project with exactly this Mathlib, `sh build.sh PATH_TO_THE_PROJECT` uses it and writes nothing there. `lake build` also
compiles the files, without the comparison and the control. Measured on a laptop (Apple M5 Pro) in a clean copy of this folder: 18 minutes for the 27 files, one after
the other, with LEAN_OPTS="-j2 -M7500" and other programs running. The compiler prints warnings about style; they do not matter.

## Axioms

`Check.lean` prints the definitions, the statements and the axioms; `axioms.txt` is its output. For every theorem it says

    depends on axioms: [propext, Classical.choice, Quot.sound]

These are the three standard axioms of Lean and Mathlib. There is no `sorry` and no `native_decide`.

## Control

`Control.lean` repeats two theorems word for word, and once with one change each: the exponent 3 in place of 2 in statement 1, and i = j in place of i != j in
statement 2. `build.sh` checks that the compiler accepts the two and refuses the other two.

## Second check

    sh recheck.sh             # after build.sh; with PATH_TO_THE_PROJECT as above

replays all declarations with `leanchecker`, a program that comes with Lean, one file per run. (One run over all files needs more than 30 GB of memory.)
It accepted all 27 files, in 16 minutes on the same laptop.

    sh nanoda.sh              # after build.sh; with PATH_TO_THE_PROJECT as above

writes the theorems named above, with everything they use, as text and has them checked by `nanoda`. This program is written in Rust, independently of Lean's
kernel; it comes with the toolchain of Lean 4.35.0. It checked 56488 declarations without an error, in 110 seconds.

## Files

| files | content |
|---|---|
| `BoseHubbard/` | polynomials as states, two copies, the fold P = (a_1 + a_2)/sqrt 2, M = (a_1 - a_2)/(i sqrt 2), the signs. Seven files of the folder `bose-hubbard-two-phases/lean` of the same collection, unchanged |
| `Laws/Statement` | the definitions and the statements for polynomials |
| `Laws/Exchange`, `Laws/Odd` | the exchange of the copies; the sector with an odd number of M-particles (Lemma 4 of the paper) |
| `Laws/Free` | no repulsion at all, without a limit (end of Section 2.3 of the paper) |
| `Laws/Correlation`, `Laws/FourPoint`, `Laws/Gap`, `Laws/Main` | the proofs of the statements 1, 4 and 2 |
| `Laws/Sanity` | tests, and the example with repulsion between neighbours |
| `BoseConvex/` | the convexity of E(N) by stable polynomials. Files of the folder `stable-bosons/lean`, unchanged |
| `Occupation/Waves`, `Occupation/Levels` | the theorems for wave functions; Theorem 2 with multiplicities |

The proofs of the statements 1, 2 and 4 are those of the paper. The two-copy fold is due to K. Misaki and, for every on-site repulsion, to I. D'Ambrosio.

`logs/` holds the output of a clean build, of `leanchecker` and of `nanoda`.

## Licence

Copyright (c) 2026 Arhan Canli. The files in this folder are released under the Apache License 2.0, the licence of Mathlib; see `LICENSE`.
