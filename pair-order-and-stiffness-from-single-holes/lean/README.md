# Pair order at every doping, in Lean 4

This folder proves, with Lean 4.35.0 and Mathlib v4.35.0, one theorem of the paper in the folder above: pair order at every doping of a designed electron Hamiltonian on the cubic lattice, with one site orbital per site.

## The statement in plain words

Take the cubic lattice with side `L` and periodic boundary conditions. Each site has one orbital, and each bond has two, one at each end. Electrons have spin 1/2. The Hamiltonian (`Doped/Statement.lean`, every definition explained there) is

`H = J sum_v (1 - P_v) + U sum_l (n_l - 1)^2 + (K/2) sum_p (G_p - B_p) - t sum_l (T_l + T_l*)`.

`P_v` says that the electrons at a site sit in singlets, `n_l` counts the electrons on a bond, `T_l` moves one electron to the next site and turns the electron on the bond between them, `B_p` turns the four bond electrons of a face.

**Theorem** (`Doped.pairOrder`). For every `delta1 > 0` there are `kappa > 0` and `L0` such that for every `L >= L0`, all `t > 0`, `J > 6t`, `U > 6t`, `K >= 0`, and every even number of electrons with doping between `delta1` and `1 - delta1`: every normalised ground state `Psi` satisfies `Re <Psi, D_l* D_l' Psi> >= kappa` for any two bonds `l`, `l'` without a common site, at any distance. `D_l` removes the two electrons in the site orbitals of two neighbouring sites and turns the electron on the bond between them.

`Doped.pairOrder_at` is the same for one doping `0 < delta < 1` and `2 floor((4 - delta) L^3 / 2)` electrons.

Nothing is assumed about bosons, uniqueness, spin or order. The electrons are any operators with the canonical anticommutation relations and a vacuum, on any complex Hilbert space.

## Limits

- The model is designed. `T_l`, `P_v` and `B_p` are interactions of several electrons, not the terms of a material.
- Three dimensions and temperature zero only. Nothing about a Meissner effect, a critical current or a magnetic field through the faces.
- `kappa` and `L0` exist, but they are not explicit. They depend on `delta1` only.
- The ordered pair leaves the electron on its bond turned.
- Not in Lean: the stiffness, the period h/2e, the uniqueness of the ground state, the gaps, the strict convexity in the density, two dimensions, more than one site orbital.
- Made by AI systems; no human specialist has read it. Lean checks that the proof proves the statement. Whether the statement says what the paper says must be read by a person: `Doped/Statement.lean`.

## Sentence of the paper and name of the Lean theorem (`d = 3`, `m = 1`)

| sentence of the paper | Lean |
|---|---|
| Theorem 4(b): pair order of every two disjoint bonds at every doping | `pairOrder`, `pairOrder_at` |
| Section 4, (4.2): every coefficient of `T_l` on the pictures (the vectors (4.1)) is +1 | `hop_pic` |
| The same for `D_l`, `B_p`, `G_p`, `n_l` | `pairOut_pic`, `faceTurn_pic`, `faceOne_pic`, `bond_pic` |
| A picture with given holes exists if their number is even | `exists_bdr`, `pic_even`, `pic_surj` |
| Theorem 2: the other states cost at least `g = min(J, U) - 6t` for each bad site or bond; here one inequality for all states, without flux | `lower` |
| `D_l` in the ground state is the product of two boson creators | `ground_corr` |
| Lemma 10: exchange inequality (here in another form, with a free parameter `s` in the place of the explicit constant) | `exchange`, `chain_small`, `move` |
| (B2): pair order of the bosons | `pairs` |
| Input (order), with 0.01 in the place of 0.09 | `HardCore.everyDensity` |
| `B_p` is self-adjoint; `G_p = B_p^2` is the projection onto the states with `P_v = 1` at the four corners and `n_l = 1` on the four bonds | `faceTurn_sq`, `faceOne_range`, `faceTurn_range` |
| `H` conserves the number of electrons and the total spin; `D_l` has spin 0 and removes two electrons | `ham_number`, `ham_spin`, `sp_pairOut`, `pairOut_number` |
| The premises can be met together (`J = U = 7`, `K = 0`, `t = 1`, doping 1/2, arbitrarily large `L`) | `premises_met` |
| The statement needs doping and hopping: false at doping 0, false for `t = 0` | `zero_doping_false`, `zero_hopping_false` |
| Theorems 1, 3, 5; Theorem 4(a), (c), (d), (e); `d = 2`; `m >= 2` | not in Lean |

Other controls: `fock_ground` (on the Fock space there is a ground state for `L >= 3` and every number of electrons up to `14 L^3`), `ham_star` (`H` is self-adjoint), `hop_state` (`T_l` sends an explicit normalised state to a normalised state), `hop_local` (`T_l` commutes with the electron operators at all other sites).

## The proof in six steps

1. `Sigma`: a good state is a sum over functions from the bonds to Z/2; the sites with an odd sum are the holes. `T_l` and `D_l` turn one bond, with the coefficient +1.
2. `Collapse`: every state is compared with a state of hard-core bosons, the norms of its parts with given holes.
3. `Connect`, `Ground`: the hops join all good states with the same number of holes, so in every ground state the amplitude is the boson amplitude times one vector.
4. `Exchange`: a set of configurations with a small weight in the ground state of the bosons keeps a small weight after neighbours are exchanged.
5. `Smear`: a boson added near a site is, in the mean, a boson added anywhere, uniformly in the size.
6. `Pairs`, `Final`: pair order of the bosons, and the theorem.

## Files that come from our earlier public folders

| files | origin | changed |
|---|---|---|
| `PairOrder/Core, Model, Fock` | `pair-order-of-projected-bcs-states/lean` | no |
| `BoseHubbard/` (9 files) | `condensation-every-density/lean` | no |
| `HardCore/` (14 files: Statement to Main without Blocks) | `condensation-every-density/lean` | no |
| `HardCore/Blocks0`, `BlocksP0` to `BlocksP7`, `Blocks` | `condensation-every-density/lean/HardCore/Blocks.lean` | cut into ten files; all statements unchanged; the proofs of the two certificates `cert_low`, `cert_high` are cut into 48 pieces so that little memory is needed; `Blocks.diff` shows that only these two proof lines were removed |

SHA-256 of the original `Blocks.lean`: `ede06d0c1504a349850e1740ad3f84849031d629b19b6acb3d433b50d2f13ff7`. The sums of all files are in `SHA256SUMS` of the folder above.

## Check it

Install elan; it reads the version of Lean from `lean-toolchain`. `lake-manifest.json` fixes Mathlib v4.35.0 by its commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. In this folder run `lake exe cache get`, then `sh build.sh`. Needed: about 1.1 GB of private memory per file, about 20 minutes, and disk space for Mathlib with its compiled files (11 GB in our installation). `sh build.sh PROJECT` uses the Mathlib v4.35.0 of another Lean project and writes only into the folder `build`. At the end it compares the statement and the list of axioms with `axioms.txt`; only the three usual axioms `propext`, `Classical.choice`, `Quot.sound` occur. `logs/build.log` is our clean build from the sources into an empty folder: 58 files with 2506 declarations, 2049 of them theorems (22 files with 1049 declarations are new; the others come from the two folders named above), then the axiom list, then the replay of the compiled files in the kernel by `leanchecker`, with the number of files replayed in its last line. In the log `Doped.FaceRange` is compiled twice, and the axiom list is empty the first time (`rc 1`): the name of one definition there occurred twice in the project; it was renamed, and the file and the list were made again before its replay. The replay took about 40 minutes, pauses included. It is not part of `build.sh`; the command is `leanchecker Doped.Final` for one file, with the `LEAN_PATH` that `build.sh` uses.
