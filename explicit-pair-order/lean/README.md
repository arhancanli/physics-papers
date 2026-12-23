# Gaussian domination for two-electron words at exactly half filling, with localised electrons: formal proof in Lean 4

Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679), fixed in `lean-toolchain` and `lake-manifest.json`. No `sorry`, no added axiom, no `native_decide`;
every theorem listed in `axioms.txt` depends only on `propext`, `Classical.choice` and `Quot.sound`.

The files prove one inequality that three papers use, for the Hamiltonians of these papers themselves:

* **(a)** folder `explicit-pair-order`: model A, the attractive Hubbard model on blocks of five sites, and model B, repulsive interactions and one localised electron on every site;
* **(c)** folder `explicit-dwave-order`: four plaquettes with one localised electron each at every point of the lattice;
* **(t)** folder `pair-order-triangles`: blocks of two triangles with a common corner.

**What is not proved here:** long-range order. The infrared bound, every later step of the papers and all computer-assisted numbers are not part of these files.

## Where to look first

`PGPaper.lean`, and `PGPaperB.lean` for model B and (t). The part DEFINITIONS of each file uses Mathlib only: the matrices of c and c* on the Fock space with their signs, the lattice (Z/L)^3 with L = 2n and the signs s_b, the Hamiltonians `HA`, `HB`, `HC`, `HT` by their matrices of hopping amplitudes, operators e^(tH) O e^(-tH), the time ordering
of four of them, the words X_B and the weights. The last part, THE THEOREMS IN TEXTBOOK FORM, has the statements `Paper.*` below. The part between them shows that these definitions agree with those of the other files.

| sentence in the paper | theorem in Lean | still by hand |
|---|---|---|
| (a) Appendix A.1: x -> 2x gives the particle-hole image on odd blocks | `PG.selfDual_A`, `PG.orth_A`, `PG.mirror_form` | |
| (a) inequality (A.4), all particle numbers or exactly 5 L^3 electrons, T > 0, with Z > 0 | `Paper.modelA_GD` (general form `PG.GD_A`) | |
| (a) (5.3), E(N) >= E(5 L^3); (A.4) for the average over the ground states with 5 L^3 electrons | `Paper.modelA_ground` (`PG.ground_A`) | "K + T" is the Hamiltonian (1.3) for abs(U) = 2 |
| (a) (5.4), the bound on the susceptibility | - | choice of w and h, cut and overlapping words, large Theta |
| (a) model B: (A.4) for the Hamiltonian (1.4), one localised electron on every site, all numbers or exactly 5 L^3 mobile electrons, with Z > 0 | `Paper.modelB_GD` (`PG.GD_B`) | the localised electron is described by two fermion modes with n_p + n_p' = 1; `Paper.pauli` gives the relations of tau and tau^x, the unitary map to R^2 is one line by hand |
| (a) model B: (5.3) and (A.4) for the average over the ground states | `Paper.modelB_ground` (`PG.ground_B`) | |
| (a) Lemma 5.2, Theorems A and B | - | all |
| (c) Lemmas 2.2 and 3.1: renaming g, mirror form | `PG.selfDual_kC`, `PG.orth_C`, `PG.mirror_form` | |
| (c) Theorem 3.3, with projection and constraint | `PG.theorem_F`, `PG.theorem_GD_star`, `PG.number_le_half` | |
| (c) Proposition 3.4, T > 0, all numbers or exactly 16 L^3 mobile electrons, one localised electron on each plaquette, with Z > 0 | `Paper.dwave_GD` (`PG.GD_C`) | the spin of the localised electrons is left out, as in the paper |
| (c) Proposition 3.4: E(N') >= E(16 L^3); the same inequality for the average over the ground states | `Paper.dwave_ground` (`PG.ground_C_mobile`) | |
| (c) Proposition 4.2, Theorem 1.1 | - | all |
| (t) Theorem 5.1, inequality (5.4) for the Hamiltonian (2.5), both cases of P_*, with Z > 0 | `Paper.tri_GD` (`PG.GD_T`) | |
| (t) E(N) >= E(5 L^3); (5.4) for the average over the ground states with 5 L^3 electrons | `Paper.tri_ground` (`PG.ground_T`) | |
| (t) infrared bound, theorems of Section 3, certificate | - | all |
| signs s_b: flux pi through every unit square | `Paper.flux` | |
| "one localised electron on each plaquette", "on every site" as a projection | `Paper.T_constraint`, `Paper.T_constraintB` | |
| without flux there is no mirror form (control) | `PG.no_mirror_without_flux` | |
| summation by parts in the choice of h | `Paper.parts` | |

`PG.GD_textbook`, `PG.E_ge_half` and `PG.GD_ground` in `PGTextbook.lean` are the general theorems: any finite set of modes in a block, any real symmetric even block operator that commutes with the number of particles and that a renaming of the
modes carries to its particle-hole image, any real contact orbitals fixed by the renaming, an optional constraint in every block.

"Half filling" in the general files means one half of all modes, localised electrons included. In (c) this is 20 L^3 electrons in all, which with one localised electron on each plaquette means 16 L^3 mobile ones; in model B it is 10 L^3 in all, 5 L^3 of them mobile.

## Normalisation

`Paper.*` has the normalisation of the papers. The `PG.*` theorems use letters built from the contact orbitals as they stand, of norm sqrt 5 in (a) and 2 in (c), and put lambda^2 w into the words. The dictionary is

* (a), both models: w_PG = 5 w, where w is the function in (A.4), with |w|^2 = sum int int (5 lambda)^2 w^2;
* (c): w_PG = w / lambda^2, where w is the function in Proposition 3.4, with 1/(2 lambda^2) sum int int w^2 on the right side; lambda > 0;
* (t): w_PG = w, the normalisation of (5.2) of that paper.

Matrices and vectors are real. H is a real symmetric matrix, so traces, eigenvalues and averages over ground states are the same over the complex numbers.

## Build and check

The Lean version manager elan is needed.

    lake exe cache get        # compiled Mathlib
    sh build.sh               # one file after the other, up to 6 GB of memory; last line: RESULT build OK
    sh recheck.sh             # optional second check with leanchecker, one file per run; last line: RESULT recheck OK

`lake build` works as well and uses more memory. `recheck.sh NAME` checks one file. The theorems `Paper.*` and the theorems in brackets in the table, with everything they use, Mathlib included, were also accepted by nanoda, a proof checker written
independently of Lean's kernel.

## Files

| file | content |
|---|---|
| `GD*.lean` | the files of the folder `pair-order-triangles/lean`, unchanged: Gaussian domination for the trace over all particle numbers, tools for traces and time slices. Numbers of formulas and lemmas in their comments, and in those of `PGBlocks` to `PGTrotterTK`, are those of that paper |
| `PGBlocks`, `PGFinite`, `PGTheoremF`, `PGDiscrete`, `PGTorus` | discrete time, contact orbitals of any norm, an operator P at the far left that is a sum of squares Y (x) Y in every mirror representation |
| `PGTop` | the projection onto half filling and the constraint are such operators |
| `PGTrotterSys`, `PGTrotterWords`, `PGTrotterTK`, `PGMain`, `PGNumber` | continuous time; the number of particles |
| `PGPos`, `PGSanity`, `PGLowest`, `PGGround` | positivity, large inverse temperature, the ground states |
| `PGCarU`, `PGLit`, `PGTextbook` | uniqueness of the representation of the anticommutation relations, the mirror form as a theorem, the general theorems |
| `PGUnits`, `PGGlue` | tools for concrete blocks; one localised electron on every unit |
| `PGModelA`, `PGModelB`, `PGModelC`, `PGCount`, `PGModelT` | the models |
| `PGControl` | control: without flux the mirror form does not exist |
| `PGPaper`, `PGPaperB` | textbook definitions, agreement, the final theorems |
| `PGAxioms`, `axioms.txt` | list of axioms and its expected output |
