# No spontaneous Hall state in one and two dimensions, checked in Lean 4

This folder contains a formal proof of Theorem 1.1 of the paper "Absence of spontaneous Hall states in half-filled bipartite and attractive Hubbard models at
positive temperature", version 2.

**In words.** In 1988 Haldane described a crystal that shows the Hall effect without a net magnetic field, because its electrons circulate in the same sense in
every cell. Can electrons choose such a circulation by themselves, only because they interact? For the models below, in one and two dimensions and at every
positive temperature, they cannot: no periodic equilibrium state of the infinite lattice has such a circulation.

| statement of the paper | theorem in Lean | file |
|---|---|---|
| Theorem 1.1, all three parts in one statement | `theorem_one` | `Statements.lean` |
| (a) repulsion at half filling, bipartite lattice, W >= 0 as a quadratic form: the sum over s of the mean of c\*\_xs c\_ys is 1 for x = y and 0 for other x, y in the same sublattice (mean charge one, no Haldane mass) | `no_haldane_mass` | `NoHallState/Main.lean` |
| (b) attraction, -W >= 0, any lattice, any filling: this number is real for all x, y (no charge current) | `no_current_attraction` | `NoHallState/Main.lean` |
| (c) Hubbard model at half filling on a bipartite lattice, U of either sign: the same as (b) | `no_current_hubbard` | `NoHallState/Main.lean` |
| honeycomb lattice, U >= 3V >= 0: (a); the Haldane mass itself; V = 0 and every real U: (c) | `graphene_no_haldane_mass`; `honeycomb_haldane_mass`; `graphene_no_current` | `NoHallState/Graphene.lean`; `Statements.lean`; `NoHallState/Graphene.lean` |
| every model has a periodic equilibrium state (any dimension; in (b) for periodic mu) | `states_exist`; `equilibrium_exists_R`, `equilibrium_exists_A` | `Statements.lean`; `NoHallState/Existence.lean` |
| bound for finite systems, without the rate | `uniform_bound_a`, `uniform_bound_b`, `uniform_bound_c` | `NoHallState/Main.lean` |

**Not checked in Lean:**

* Theorems 1.2 to 1.6 of the paper: every statement on three or more dimensions, on the Hall response, on currents on the honeycomb lattice with V > 0, on
  spinless electrons, on spins and on bosons;
* the rate C / sqrt(log(1/|l|)) in the bound for finite systems;
* the variational principle: that condition (1.3) of the paper, which is the definition of an equilibrium state here, describes the states with maximal entropy
  density minus beta times energy density, and that these are the KMS states. The paper cites this.

## Where to begin

`axioms.txt` has all definitions, statements and axioms in one place; it is the output of `Statements.lean`. The definitions of the model are in
`NoHallState/Lattice.lean`, the matrices of the electrons in `NoHallState/Fock.lean`.

* `Site d n`: a cell z in Z^d and one of n places in the cell. Every periodic discrete set of sites has this form.
* `LatticeModel`: hopping amplitudes t and interaction W, real, symmetric, periodic; the hopping has a finite range, the sums of |W| are finite.
* `cV V x s`: the operator c\_xs as a matrix on the Fock space of the finite set V; the anticommutation relations are proved (`car`).
* `HR`, `HA`: the Hamiltonians (1.1) and (1.2) of the paper in V; sums over ordered pairs of sites.
* `LState`: a state of the infinite lattice, that is, a density matrix for every finite set such that the mean of a product of operators c, c\* does not depend on the
  set. All states on the even operators are included.
* `LState.Periodic`: invariant under the translations by p Z^d for some p >= 1.
* `IsEquilibrium H beta omega`: [beta omega(H_V) - S(omega_V) + log Tr exp(-beta H_V)] / |V| tends to zero for the cubes V = {-L, ..., L}^d.
* `LState.bond x y`: the sum over the two spins of the mean of c\*\_xs c\_ys. `LState.current`: the mean of i t\_xy sum\_s (c\*\_xs c\_ys - c\*\_ys c\_xs).

What follows `:= by` is proof and need not be read. Lean checks that the proofs prove the statements. That the statements say what the words above say has to be
checked by a reader.

Remarks for this reader:

* `no_spontaneous_hall_state` in `NoHallState/Summary.lean` is the same statement as `theorem_one`. `no_current`: if the number in (b) and (c) is real, the mean of the current
  `LState.current` is zero.
* The quantity named after Haldane is the mean of i sum\_s (c\*\_xs c\_ys - c\*\_ys c\_xs) for second neighbours x, y. Second neighbours lie in the same sublattice, so (a) says that it is
  zero.
* On the square lattice the two sublattices are not invariant under all translations of Z^2. Use a cell with two sites, as the paper does.
* In (b) terms t\_xx are allowed (a site energy), and mu need not be periodic. In (a) and (c) t\_xx = 0 follows from the assumption on the sublattices.

## The theorem is not empty, and hypotheses are needed

* `states_exist`: for every hopping, every interaction and every beta > 0 in the class of the paper there is a periodic equilibrium state (in (b) for periodic mu).
  The state found is invariant under all lattice translations: `exists_state` in `NoHallState/Existence.lean`. Proof: Gibbs states of large cubes, averaged over translations, and a limit along an ultrafilter.
* `atomic_equilibrium`, `atomic_periodic`, `atomic_charge`: for electrons that neither hop nor interact, an explicit product state is a periodic equilibrium state; its mean charge is
  2/(1 + exp(beta eps)).
* `variant_without_bipartite_false`: (a) without the assumption on the sublattices is false. The counterexample is a site energy t\_xx = 1.
* `variant_charge_one_false`: (b) with the conclusion of (a) is false.
* `Control.lean` repeats two theorems and changes one thing at a time: dimension three, hopping inside a sublattice, no condition on the interaction, sites of different sublattices,
  U >= 2V in place of U >= 3V. `build.sh` checks that the compiler accepts the two and refuses the five. (A refusal only shows that this proof does not give the changed
  statement. We do not know whether (a) is false in dimension three.)

## How to compile

Lean 4.35.0 and Mathlib v4.35.0 (the exact commit is fixed in `lake-manifest.json`).

With [elan](https://github.com/leanprover/elan) installed, in a new terminal and in this folder:

    lake exe cache get        # downloads the compiled Mathlib, several GB
    sh build.sh               # compiles the files, compares the output with axioms.txt, runs the control; last line: DONE

If you already have a Lean project with exactly this Mathlib, `sh build.sh PATH_TO_THE_PROJECT` uses it and writes nothing there. `lake build` compiles the 26 files of
`NoHallState`, without the comparison and the control. The compiler prints warnings about style; they do not matter.

## Axioms

For every theorem `axioms.txt` says

    depends on axioms: [propext, Classical.choice, Quot.sound]

These are the three standard axioms of Lean and Mathlib. No declaration of the 26 files uses another axiom. There is no `sorry` and no `native_decide`.

## Second check

    sh recheck.sh             # after build.sh; with PATH_TO_THE_PROJECT as above

`recheck.sh` replays all declarations with `leanchecker`, a program that comes with Lean, one file per run, and then runs `nanoda.sh`. This writes the theorems with everything they use as text and
has them checked by `nanoda`, a proof checker written in Rust, independently of Lean's kernel; it comes with the toolchain of Lean 4.35.0.

On 31 December 2026 all files were rebuilt from an empty folder on a second computer (Linux): `lake build` without an error, the same axioms as in `axioms.txt`, the changed statements of `Control.lean` refused as they should be.
`leanchecker` accepted all 26 files of `NoHallState/`. `nanoda`, a proof checker written in Rust independently of the kernel of Lean, checked 53,278 declarations without a type error (its only message is that it does not print the axioms).

## How the proof goes

The electrons with spin up and those with spin down (or the holes with spin down, for repulsion) are two copies of one system. The interaction couples them so that a Cauchy-Schwarz
inequality for the trace holds: a source for circulation in the same sense raises log Tr exp(-beta H) by no more than the mean of two sources for opposite circulations. Such a source is a
component of a spin triplet, and Bogoliubov's inequality with a rotation of the spin that fades out logarithmically shows that in dimension one and two it has no effect of first
order. The variational principle in finite sets then gives the statement on equilibrium states. The second step differs from the proof in the paper.

| file in `NoHallState/` | content |
|---|---|
| `Base` | the parts of Mathlib that are used |
| `Trotter` | the product formula of Trotter |
| `Thermal` | inequalities of Gibbs, Peierls-Bogoliubov and Bogoliubov for matrices |
| `Profile` | the logarithmic profile, d <= 2 |
| `Fock` | matrices of the electrons, anticommutation relations |
| `Rotation` | rotations of the spin, bound for a source |
| `Glue` | two copies: the trace inequality |
| `PartHole` | exchange of particles and holes for one spin |
| `Lattice` | sites, models, states, equilibrium |
| `Source`, `Transfer` | periodic sources; from the bound to equilibrium states |
| `Pressure`, `Finite` | the trace inequality for the two Hamiltonians |
| `Main` | the three parts of the theorem, bounds for finite systems |
| `Honeycomb`, `Graphene` | the honeycomb lattice |
| `Product`, `ProductState`, `AtomicEquilibrium` | an explicit equilibrium state |
| `Check` | two wrong variants |
| `Embed`, `Split`, `Energy`, `Existence` | equilibrium states exist: the operators of a cube inside a larger set, restriction of a Gibbs state, boundary terms, the limit |
| `Summary`, `Axioms` | the three parts in one statement, the current as an operator; the axioms |

## Licence

Copyright (c) 2026 Arhan Canli. The files in this folder are released under the Apache License 2.0, the licence of Mathlib; see `LICENSE`.
