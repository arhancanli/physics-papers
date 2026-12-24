# No magnetic flux below a positive applied field, for one designed lattice of electrons with attraction: a proof in Lean 4

For **one designed lattice of electrons with an on-site attraction**, the absence of magnetic flux below a positive applied field is proved here from the Hamiltonian to the state of least energy.
**Read `NoFluxElectronsStatement.lean` first:** one page, only Mathlib is needed, every definition and the statements.
The folder belongs to the paper "No magnetic flux in the ground state below a positive applied field, for designed lattices of electrons with on-site repulsion or attraction" (`no-flux-electrons`, version 4; Section 15.3 of the paper describes this folder).
It proves a short form of **one** of its theorems (Theorem 2.4 with (2.14), (2.15)) for **one** block with attraction. It does not prove the theorem for electrons with repulsion, and it is not a proof that anything is a superconductor.

**The model.** At every point x of the periodic cubic lattice of side 2n stands a cluster of three sites 0, 1, 2. c_{x,i,s} removes an electron with spin s from the site i of the cluster at x. Inside a cluster

    cluster_x = t sum over s of ( c*_2 c_0 + c*_0 c_2 - c*_1 c_0 - c*_0 c_1 )_s - U sum over i of (n_{i,up} - 1/2)(n_{i,down} - 1/2),      n = c* c,  U = 1,  t = 31/224.

U > 0 is an attraction; it binds a pair of electrons in the cluster. Between neighbouring clusters **single** electrons hop with a small amplitude lam through the orbital a_{x,s} = 2 c_{x,0,s} + c_{x,1,s} + c_{x,2,s}:

    H_A = sum over x of cluster_x - lam sum over bonds b = (x,y) of sgn_b sum_s ( e^{i A_b/2} a*_{x,s} a_{y,s} + e^{-i A_b/2} a*_{y,s} a_{x,s} ),      E(A) = lowest eigenvalue of H_A.

The signs sgn_b are fixed; their product around every unit square is -1. A is the phase of a pair (charge 2e), an electron has the phase A/2. No hopping of pairs is put in. The magnetic field B is a real number on every
unit square of the lattice of clusters, equal to the curl of A up to multiples of 4 pi, and the flux out of every unit cube is zero. Net flux through the torus is allowed. The field is classical and static, it has its own energy with a charge g > 0, and an
applied field h acts in direction 3:

    G(A,B) = E(A) + (1/(2 g^2)) sum over squares p of (B_p - H_p)^2,      H_p = h on the squares orthogonal to direction 3, H_p = 0 on the others.

G is minimised over **all** A and B. Let

    1/H_1 = 1/pi + 10^4 pi/(g^2 lam^2).

**The theorems.** Units: U = 1; B = 2 pi is one flux quantum h/2e through one unit square.

| name | statement |
|---|---|
| `NoFluxElectrons.statement` | There is lam_0 > 0 so that for 0 < lam <= lam_0, every g > 0 and every \|h\| < H_1 the following holds on every large lattice (n >= n_0; n_0 may depend on lam, g, h): the state without field, A = 0, B = 0, has the least energy, and **every** state of least energy has B = 0 on **every** square. The same holds if E(A) is the lowest energy among the states with exactly 3 (2n)^3 electrons, one per site. |
| `NoFluxElectrons.comparison` | If \|h\| > 2 pi, every state of least energy has B different from 0 on some square (every lam >= 0, every n). **Without** hopping between the clusters, lam = 0, the state without field is **not** a state of least energy, for every h different from 0, if the lattice is large. |
| `ElectronFlux.noFluxBelow` | the first theorem in the notation of the proof, with the addition E(A) = E(0) for every state of least energy |
| `ElectronFlux.onlySmallPhases` | such a state has no field; along every closed straight line around the torus the sum of its pair phases satisfies \|1 - e^{i phase}\|^2 <= C/n, C independent of n, g, h |
| `EM.electrons_local_ex` | the energy inequality behind it: E(A) - E(0) >= a M(A) - C for **all** gauge fields A and all 2n >= 10^10; a > 0 and C do not depend on A and n; M(A) = max of sum_x W_x over 0 <= W <= (covariant Laplacian of A) |
| `OpIneq.inequality`, `OpIneq.noFieldLowers` | an inequality between operators, and E(A) >= E(0) for every gauge field and every lam >= 0, for all blocks with a mirror symmetry, repulsion or attraction (Theorems 5.3, 2.2(i) of the paper) |

In words: a flux quantum would lower the energy of the field, and if the electrons do not hop between the clusters it does enter. If they hop, however weakly, they pay for it an energy proportional to the side of the lattice, and below H_1 this price is higher.

## What is not here

* **Repulsion.** The attraction U inside the clusters is put in by hand. The paper has two blocks with repulsion, (I) and (IV), the second one with designed site energies, and another block with attraction, (III). For none of them this theorem is proved in Lean. For (I) the paper uses a longer argument
  (Sections 9 to 11), which is not in Lean.
* **lam_0, n_0 and C are not computed.** They exist. From the constants in the lemmas lam_0 is extremely small, and H_1 is then smaller still (it is at most g^2 lam^2/(10^4 pi)). The paper has a theorem with numbers (Theorem 2.6: t = U/8, lam <= 10^-4 U, side >= 10^5); it is computer-assisted
  and **not** in Lean. The theorem here is a statement of existence without a physical size. All lattices considered have side at least 10^10, an artefact of the estimate of a lattice sum.
* **H_1 is not the critical field.** It is a lower bound for the field at which flux enters. Nothing is said between H_1 and 2 pi.
* **A designed crystal.** Clusters, orbital, the signs sgn_b and the ratio t/U = 31/224 are chosen for the proof. This is not the Hubbard model with one orbital per site, and it is no material.
* **B = 0 is a statement about the field.** It does not exclude flat gauge fields with phases around the torus (`onlySmallPhases` bounds these phases), and it says nothing about currents.
* **State of least energy only.** No temperature, no resistance, no trapped flux, no cooling in a field.
* **No surface.** A torus has none. Nothing is proved about currents near a surface or a penetration depth.
* **A classical static field.** It does not fluctuate, and it does not act on the spin. No Coulomb force between the clusters.
* **Vanishing induction in a microscopic model of lattice fermions is not new:** J.-B. Bru and W. de Siqueira Pedra proved it for an attraction of infinite range without hopping (see the paper, Section 2.12). Here the interaction is on-site and the field acts on the motion of the electrons.

## The paper and Lean

| in the paper (version 4; the numbers of theorems, equations and sections are those of version 3) | in Lean | not in Lean |
|---|---|---|
| (2.1), (2.2): block, H_A, E(A); (2.5), (2.6): magnetic field, total energy | the definitions of the page; `car`: anticommutation relations; `E_isLeast`, `Ehalf_isLeast`: the two energies are eigenvalues, the lowest ones | |
| (P1), (P2), J_0, the anisotropy a_n (written `an`) | `EF.PB`, `PB.J0`, `PB.an`; for block (II) at t/U = 31/224: `EF.tri` (one state with 2 and one with 4 electrons, gap >= 1/28), J_0 >= 33 (`tri_J0`), 0 <= an < 0.18 (`tri_an`) | the blocks (I), (III), (IV); other values of t/U. `EF.PB` also asks that rho of (2.3) is antisymmetric in the two spins; in the paper this follows from the spin symmetry, here it is proved for block (II) |
| Theorem 2.2(i): E(A) >= E(0) | `OpIneq.noFieldLowers`, every block with (P1) | Theorem 2.2(ii) |
| Theorem 2.3: no flux below H_0 | for this block, with the smaller field H_1 in the place of H_0: (i), also at exactly half filling; (iii) and (iv) for all numbers of electrons together | H_0, part (ii), (iii) and (iv) at exactly half filling, all other blocks |
| Theorem 2.4: small anisotropy | for this block; the constant a_E = lam^2/10^4 in (2.15) is about 140 times smaller than the one of the paper (floating point: J_0 = 33.50, an = 0.0245); (2.14) holds for every side of at least 10^10, for every lam <= lam_0 and every gauge field. For any block with `PB`, J_0 > 0 and an <= 2/5 the inequality is `EM.electrons_local_ex` | an between 2/5 and 0.46, the constant a_1 |
| Theorem 2.5 (model B, pair hopping put in), Theorem 2.6 (explicit threshold) | | all of it |
| exactly half filling | `NoFluxElectrons.statement`, second half; `EF.half_ground`: without field the lowest energy is attained at half filling | |
| Theorem 5.3 (operator inequality) | `OpIneq.inequality`, `EF.op_all`; for the pairs `EF.op2` | |
| Section 6: dressed pairs, rare broken pairs, second order | `EF.dressing_pb`, `EF.few_broken`, `EF.Pb_V2` | |
| Sections 7, 8: repeated weak measurements, feedback | `EM.basic_err`, `EM.feed`: one round of constant strength in the place of many rounds; `EM.star_torus`, `EM.sqrtR_three` | the optimised constants |
| Theorem 12.1 (flux inequality) | the folder `Flux`; `NoFlux.noFlux_H₀`: no flux below the field H_0 of (2.12) for any matter that has the weaker inequality (2.11) | |

## The proof

1. *A field costs a classical gradient energy.* A reflection argument compares the electrons in the field A, with sources for pairs, with the electrons without field. (`Electrons/`, `GaussianDomination/`, `XYTwist/`)
2. *Pairs.* A unitary transformation dresses the pairs with the virtual hops of single electrons. Broken pairs are rare in the ground state, in every cluster, for every field. In second order in lam the pairs form a magnet of spins 1/2 with the phase A. (`Pairs/`, `Dressing/`)
3. *Weak measurement and feedback.* A completely positive evolution, started in the ground state, measures the pair operators weakly and lets the source follow the outcome. It gains an energy proportional to M(A) and destroys less than that; every error carries the same weight W, so no error grows with the volume. (`Measurement/`, `XYLocal/`, `LatticeSum/`)
4. *The cluster.* The energies of the 64 states of the cluster: a certificate with 62 squares and rational numbers, checked by the kernel. (`BlockTwo/`)
5. *Flux.* If there is flux through the torus, M(A) and the field energy cannot both be small. (`Flux/`, `Field/`)
6. The pieces together, and the translation to the page. (`Final/`, `NoFluxElectrons.lean`)

## Credit

Reflection positivity and Gaussian domination: F. J. Dyson, E. H. Lieb and B. Simon (1978); J. Froehlich, B. Simon and T. Spencer (1976). The matrix of a state between two halves, and flux pi as the best flux: E. H. Lieb (1989, 1994). Order of electrons with attraction in gauge fields: T. Koma. The paper has the full list.

## How to compile

Lean 4.35.0 and Mathlib v4.35.0, commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (fixed in `lean-toolchain` and `lake-manifest.json`).
With [elan](https://github.com/leanprover/elan) installed, in a new terminal and in this folder:

    lake exe cache get        # downloads the compiled Mathlib, several GB
    sh build.sh               # compiles the 160 files, compares the output with axioms.txt, runs the control; last line: DONE

If you already have a Lean project with exactly this Mathlib, `sh build.sh PATH_TO_THE_PROJECT` uses it and writes nothing there. Measured on a computer in a data centre, from an empty folder: the 160 files, the comparison and the control need 99 minutes one after the other (several at the same time: less); at most 11.6 GB of memory for one file.
The compiler prints warnings about style; they do not matter.

## Axioms

`Check.lean` prints the definitions, the statements and the axioms; `axioms.txt` is its output. All theorems named above depend on `propext`, `Classical.choice` and `Quot.sound` only, the three standard axioms of Lean and Mathlib. There is no `sorry` and no `native_decide`.

## Control

`Control.lean` gives the proof of the theorem to the kernel together with the unchanged statement, which has to be accepted, and with changed ones, which have to be refused because the types do not match: 10^2 in the place of 10^4; 2 pi in the place of the pi in 1/pi; B modulo 2 pi in the place of 4 pi;
and at half filling 10^2, B modulo 2 pi, and two electrons per cluster in the place of three. A refusal shows only that these numbers occur in the statement that was proved. It does **not** show that the changed statement is false. Changes inside the Hamiltonian (repulsion, all signs +1) are not tested in this way:
the kernel runs out of time when it compares two different Hamiltonians, and that decides nothing; there the page itself has to be read. Two limits are proved instead: `comparison` shows that lam > 0 cannot be replaced by lam >= 0, and that no theorem of this kind holds for fields above 2 pi.

## Second check

    sh recheck.sh             # after build.sh; with PATH_TO_THE_PROJECT as above; last line: DONE

checks the main theorems with everything they depend on, Mathlib included, with `nanoda`, a proof checker written in Rust independently of Lean's kernel, and replays all declarations of these files with `leanchecker`, one module per run. Both programs come with the Lean toolchain. For these files `nanoda` reports: `Checked 79547 declarations with no typechecker errors`. (It adds that it cannot print the list of axioms; an axiom that is not on the list of the three makes it stop.) `leanchecker` accepted all 160 modules. Both together: 89 minutes one after the other, at most 11.0 GB. Mathlib itself is not replayed with `leanchecker`; `nanoda` checks the part of it that the theorems use.

## How it was checked

The proofs were written by AI systems under the author's direction and compiled under other file names. An AI system that had not written them then compared every definition of the final statement with version 3 of the paper (its theorems are unchanged in version 4), computed the numbers of the cluster (energies, gap, J_0, an) and the
energy of the pairs in second order with separate programs in floating point, wrote the page `NoFluxElectronsStatement.lean` and `comparison`, and compared the files of this folder with the files it had checked: they differ only in the header, the `import` lines and the comments. `Flux/`, `XYTwist/`, `XYLocal/`, `LatticeSum/` and
`GaussianDomination/` are files of earlier folders of the same author. A second AI system then read the page `NoFluxElectronsStatement.lean` line by line, without its proof. **No human expert has reviewed these files.** That the statement says what the words above say has to be checked by a reader: it is one page.

## Files

| folder or file | content |
|---|---|
| `NoFluxElectronsStatement.lean`, `NoFluxElectrons.lean` | the page; its proof from `Final/` |
| `OperatorInequalityStatement.lean`, `OperatorInequality.lean`, `Electrons/`, `GaussianDomination/`, `XYTwist/` | the operator inequality for all blocks with a mirror symmetry (Section 5 of the paper) |
| `Pairs/`, `Dressing/`, `Measurement/`, `BlockTwo/`, `Field/`, `Flux/`, `Final/` | see "The proof" |
| `XYLocal/`, `LatticeSum/` | from `hard-core-critical-field/lean`: covariant Laplacian, measurement of spins, the lattice sum 0.2527... "The paper" in their comments is another paper |
| `Check.lean`, `axioms.txt`, `Control.lean`, `build.sh`, `recheck.sh`, `logs/` | see above; the output of the build, the control and the second check |

## Licence

Copyright (c) 2026 Arhan Canli. The files in this folder are released under the Apache License 2.0, the licence of Mathlib; see `LICENSE`.
