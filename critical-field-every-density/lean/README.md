# Two copies of hard-core bosons in different magnetic fields, and the comparison with an ordered state: a proof in Lean 4

This folder contains a formal proof of Lemma 3.1 and Theorem 2.1 of the paper "A positive lower critical field for hard-core lattice bosons at every density, from two copies in different magnetic
fields", version 2. **Theorems 2.3 and 2.4 of the paper, that is, everything about the critical field, are not in Lean.** Begin with `TwoCopiesStatement.lean`: one page, only Mathlib is needed,
every definition and the four statements.

**One copy.** V is a finite set of sites, B a finite set of bonds; the bond b goes from the site x to another site y. Several bonds may join the same two sites; a bond from a site to itself is excluded.
Each site holds at most one boson. S+_x creates and S_x removes a boson, n_x = S+_x S_x. With real potentials mu_x and a real phase A_b on every bond

    H(A) = - sum over bonds b = (x,y) of ( e^{i A_b} S+_x S_y + e^{-i A_b} S+_y S_x ) - sum over sites of mu_x n_x,      E(A) = lowest eigenvalue of H(A), for all particle numbers together.

**Two copies.** Each site exists twice, as (x,0) and (x,1), and a boson that hops along a bond may change the copy. Every bond carries a complex 2x2 matrix U_b:

    K(U) = - sum over bonds b = (x,y) of sum over a, c = 0, 1 of ( U_b(a,c) S+_{x,a} S_{y,c} + h.c. ) - sum over sites of mu_x (n_{x,0} + n_{x,1}).

For U_b = 1 on all bonds these are two copies of H(0) that do not see each other. The potentials are the same in both copies.

**The theorems.** `Con (U b)` says that U_b has norm at most 1: |U_b v| <= |v| for every v.

| name | statement |
|---|---|
| `TwoCopies.two_copies_trace` | If all U_b have norm at most 1, then Tr exp(-beta K(U)) <= Tr exp(-beta K(1)) for every beta > 0. |
| `TwoCopies.two_copies_energy` | If all U_b have norm at most 1, then the lowest eigenvalue of K(U) is at least 2 E(0). |
| `TwoCopies.comparison` | Let phi be a state with phi(S_x) = m for all x, m real. For every state w and every field A, with v_x = w(S_x): w(H(A)) - E(0) + [phi(H(0)) - E(0)] >= (m^2/2) sum over bonds of \|v_x - e^{i A_b} v_y\|^2. |
| `TwoCopies.comparison_torus` | The cubic torus of side L >= 2, a constant real mu, psi a normalised ground state of H(0) with N particles and a_0 = L^-3 sum over x, y of <psi, S+_x S_y psi> > 0. For every state w and every field A: w(H(A)) - E(0) + (12 + \|mu\|)/(2 a_0) >= (a_0/(8 L^3)) sum over bonds of \|v_x - e^{i A_b} v_y\|^2. |

A state is a density matrix; it may superpose different particle numbers. In the paper m = (1/2)(a_0/L^3)^(1/2), so a_0/(8 L^3) = m^2/2. For |mu| <= 6 the error (12 + |mu|)/(2 a_0) is at most 9/a_0.
For L = 2 the neighbours x + e_i and x - e_i of x are the same site: two bonds join each pair of neighbours, each with a phase of its own.

In words: two copies of hard-core bosons on any finite graph without loops, with any complex 2x2 matrices of norm at most 1 on the bonds and the same potentials in both copies, never have an energy below
twice the ground state energy of one copy. The last two theorems compare a state in a magnetic field with an ordered state without field.

The assumptions on psi can be satisfied: `TwoCopies.exists_ordered_ground` gives such a psi with a_0 > 0 for every L >= 2 and every mu > -6.

## What is not here

* **The critical field.** Theorems 2.3 and 2.4 of the paper, Corollary 2.2 and Sections 5 to 10 are not in Lean. Nothing here is a statement about the energy of the magnetic field.
* **Order is an assumption.** a_0 > 0 is an assumption on psi in `comparison_torus`. The error is small only if a_0 is large. That a_0 grows like the volume is not proved in this folder.
* **No force between different sites.** With an attraction of neighbours inside each copy the energy inequality is false, and so it is with different potentials in the two copies (Section 3.2 of the paper, and the control below).
* **Temperature.** Only `two_copies_trace` is a statement about temperature. The comparison with an ordered state is about energies.
* **Hopping amplitudes** other than 1 are covered only as far as several bonds may join two sites. Remark 3.2(iv) of the paper, real amplitudes that depend on the bond, is not in Lean.
* These are lattice bosons, not electrons.

## The paper and Lean

| sentence in the paper (version 2) | theorem in Lean | not in Lean |
|---|---|---|
| (2.1), (3.1): the Hamiltonians | the definitions `H`, `K` in `TwoCopiesStatement.lean`; `E_isLeast`: E is an eigenvalue and the lowest one; `E_K_one`: the lowest eigenvalue of K(1) is 2 E(0) | |
| Lemma 3.1 | `two_copies_trace`, `two_copies_energy` | |
| Remark 3.2(iv): amplitudes tau_b | | all of it |
| Section 3.2: different potentials | the control below: `not_EnergyPot` in `Control.lean` | the other examples of Section 3.2 |
| Lemma 4.1 and (4.2): the reference state and the double commutator | inside the proof of `comparison_torus`; `dc_le`: the double commutator is at most 4 for each bond and \|mu\| for each site, in every state, on every finite graph without loops (there `T` is the sum of all S_x, and `val ρ X` is Tr(ρ X)) | |
| Theorem 2.1 | `comparison_torus`, for L >= 2, every real mu and every psi with a_0 > 0 | that a_0 > 0 for **every** ground state with N >= 1 particles |
| (2.9): the comparison with any reference state on any finite graph | `comparison` | |
| Corollary 2.2, Theorems 2.3 and 2.4, Sections 5 to 10 | | all of it |

## The proof

The formal proof of Lemma 3.1 is not the proof of the paper; it uses no Dyson series, no closed loops in time and no parity argument.

1. Let N(U) = c - K(U) with c = 2 sum |mu_x|. It is a sum of hops and of a diagonal part that is not negative. If |Tr N(U)^k| <= Tr N(1)^k for every k, the power series of the exponential gives
   |Tr exp(-beta K(U))| <= Tr exp(-beta K(1)).
2. A site with one boson carries a label 0 or 1, the copy in which the boson is; a site with no or two bosons carries none. For fixed occupations a matrix on the configurations of two copies is a function of
   the labels of the rows and of the columns. *Arcs* are products of 2x2 matrices of norm at most 1 over pairs of labels. A hop moves the end of an arc, or joins two arcs, or closes one arc, or adds a new one. When an arc is
   closed, the factor is a trace of modulus at most 2, and for U = 1 it is exactly 2. (`TwoCopies/Arc`, `TwoCopies/Fock`)
3. So every power of N(U) is dominated term by term by the same power of N(1), and the trace joins the remaining arcs. (`TwoCopies/Trace`)
4. The spectral theorem and large beta give the lowest eigenvalues; K(1) = H(0) x 1 + 1 x H(0). (`TwoCopies/Energy`)
5. Put the state w into one copy and phi into the other one, and take for U_b the rotation of the copies with the off-diagonal element (m/2)(v_x - e^{i A_b} v_y). This is the argument of the paper. (`TwoCopies/State`)
6. On the torus phi is the mean over all translations of the state (psi + S psi/|S psi|)/sqrt 2, S = sum of the S_x. With Z = 2n - 1 the double commutator [S*, [H(0), S]] is the sum over the bonds of
   2 (S+_x S_y + S+_y S_x) - 2 Z_x Z_y, plus mu times the sum of the Z_x; in every state it is at most (12 + |mu|) L^3. (`TwoCopies/Torus`)

## Where to begin

1. `TwoCopiesStatement.lean`: the matrix that removes a boson, H, K, the lowest eigenvalue, `Con`, and the statements `TraceInequality`, `EnergyInequality`, `StateInequality`, `TorusInequality`.
2. `TwoCopiesMain.lean`: `two_copies_trace : TraceInequality`, `two_copies_energy : EnergyInequality`, `comparison : StateInequality`, `comparison_torus : TorusInequality`.
3. `axioms.txt`: the definitions, the statements and the axioms as Lean prints them.

What follows `:= by` is proof and need not be read. Lean checks that the proofs prove the statements. That the statements say what the words above say has to be checked by a reader.

## How to compile

Lean 4.35.0 and Mathlib v4.35.0, commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (fixed in `lean-toolchain` and `lake-manifest.json`).
With [elan](https://github.com/leanprover/elan) installed, in a new terminal and in this folder:

    lake exe cache get        # downloads the compiled Mathlib, several GB
    sh build.sh               # compiles the files, compares the output with axioms.txt, runs the control; last line: DONE

If you already have a Lean project with exactly this Mathlib, `sh build.sh PATH_TO_THE_PROJECT` uses it and writes nothing there. Measured on a laptop: 11 minutes for the ten files, the comparison and the
control, one after the other, with two threads (`LEAN_OPTS="-j2 -M7500"`) and other programs running; at most 5.9 GB of memory.
`lake build` compiles the same ten files; that it finds all of them was tested with files that contain only the import lines.
The compiler prints warnings about style; they do not matter.

## Axioms

`Check.lean` prints the definitions, the statements and the axioms; `axioms.txt` is its output. The theorems named above depend on `propext`, `Classical.choice` and `Quot.sound` only,
the three standard axioms of Lean and Mathlib. There is no `sorry` and no `native_decide`; no compiled code is trusted.

## Control

`Control.lean` asks the kernel of Lean itself, without the elaborator, whether the proofs of this folder prove the four statements, and whether they prove four changed statements that are false:

| change | false because | the kernel |
|---|---|---|
| \|U_b v\| <= 1.01 \|v\| in the place of \|U_b v\| <= \|v\|, in the trace inequality | proved in `Control.lean`: `not_Trace101` (one bond, U = 1.01) | refuses |
| the same in the energy inequality | proved: `not_Energy101` | refuses |
| potentials that differ in the two copies | proved: `not_EnergyPot` (one bond, potentials 3/4 and -3/4, U exchanges the copies: -5/2 < -2) | refuses |
| an attraction -w n_x n_y of neighbours inside each copy | by hand, Section 3.2 of the paper (one bond) | refuses |

It has to accept the four unchanged statements and to refuse the four others; `build.sh` checks this. Two more examples are in `TwoCopies/Examples.lean`: both inequalities are false if |U_b v| <= 2|v| is allowed
(`energy_false_for_two`, `trace_false_for_two`), and on one bond without potentials 2 E(0) = -2 while the lowest eigenvalue of K(0) is 0, so the inequality can be strict.

## Second check

    sh recheck.sh             # after build.sh; with PATH_TO_THE_PROJECT as above; last line: DONE

replays all declarations of these files with `leanchecker`, one module per run, and checks the theorems named here with everything they depend on, Mathlib included, with
`nanoda`, a proof checker written in Rust independently of Lean's kernel. Both programs come with the Lean toolchain. For these files `leanchecker` accepted all ten
modules, and `nanoda` reports: `Checked 66258 declarations with no typechecker errors`. Everything together took 19 minutes on the same laptop; at most 5.2 GB of memory.
(`nanoda` adds that it cannot print the list of axioms. So `recheck.sh` also takes `Classical.choice` out of the permitted axioms; then `nanoda` has to refuse the theorem `comparison_torus`, and it does.)
Mathlib itself is not replayed with `leanchecker`; `nanoda` checks the part of it that the theorems use.

## How it was checked

Before this folder was put together, all files were rebuilt from nothing and checked with the two kernels, and every definition and statement was read against the text of the paper. The proof files here differ from the files that were
checked then only in one comment and in the lines that print axioms, which are now in `Check.lean`; the sections above are about a separate build of this folder.
The inequalities were also tested in floating point with programs written separately: 282 sets of random matrices on seven graphs with up to four sites, with double bonds and with potentials that depend on the site; 1400 pairs of a random state and a random
field on such graphs, and 600 on the torus with L = 2. No violation was found.

This was an automatic check, together with a check by an AI system that had not taken part in the proof. No human expert has reviewed these files.

## Files

| file | content |
|---|---|
| `TwoCopiesStatement.lean`, `TwoCopiesMain.lean` | the definitions and the statements; the theorems |
| `TwoCopies/Arc`, `Fock`, `Trace` | products of arcs; the matrices of two copies; the trace inequality |
| `TwoCopies/Energy`, `State`, `Torus` | lowest eigenvalues; the comparison for every state and every field; the reference state on the torus |
| `TwoCopies/Order`, `Examples` | ground states with a_0 > 0 exist; equality for U = 1, one bond, and what goes wrong with \|U_b v\| <= 2\|v\| |
| `Check.lean`, `axioms.txt`, `Control.lean`, `build.sh`, `recheck.sh` | see above |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | the versions of Lean and Mathlib |
| `logs/` | the output of `build.sh`, of the control and of `recheck.sh` for the files in this folder |

## Licence

Copyright (c) 2026 Arhan Canli. The files in this folder are released under the Apache License 2.0, the licence of Mathlib; see `LICENSE`.
