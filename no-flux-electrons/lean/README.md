# No magnetic flux below a positive applied field, for two designed lattices of electrons: proofs in Lean 4

For **two designed lattices of electrons**, the absence of magnetic flux below a positive applied field is proved here from the Hamiltonian to the state of least energy: one with an on-site **attraction**, and one with the same on-site **repulsion** on every site and with **site energies** that are essential.
**Read the two pages first:** `NoFluxElectronsStatement.lean` (attraction) and `RepulsiveElectronsStatement.lean` (repulsion and site energies). Each needs only Mathlib and contains every definition and the statements.
The folder belongs to the paper "No magnetic flux in the ground state below a positive applied field, for designed lattices of electrons with on-site repulsion or attraction" (`no-flux-electrons`, version 5; Sections 15.3 and 15.4 of the paper describe this folder).
It proves a short form of **one** of its theorems (Theorem 2.4 with (2.14), (2.15)) for **two** blocks, (II) and (V). It is not a proof that anything is a superconductor. The Lean files of version 4 are unchanged; the second theorem is new in version 5.

## The first theorem: a block with attraction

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

## The second theorem: a block with repulsion and site energies

**Read `RepulsiveElectronsStatement.lean` first:** one page, only Mathlib is needed. The lattice, the crystal signs, the phases, the magnetic field and the total energy G are the same as above. New is the cluster: five sites 0, ..., 4, and

    cluster_x = sum over s, i, j of t_ij c*_{x,i,s} c_{x,j,s} + 40 sum over i of (n_{i,up} - 1/2)(n_{i,down} - 1/2),

              (   0    6   -6   11  -11 )
              (   6  -22    0   -4    1 )
        t  =  (  -6    0   22   -1    4 ),        a_{x,s} = 30 c_{x,0,s} - 5 (c_{x,1,s} + c_{x,2,s}) - 6 (c_{x,3,s} + c_{x,4,s}).
              (  11   -4   -1    8    0 )
              ( -11    1    4    0   -8 )

The interaction is the same **repulsion** 40 on every site. The diagonal of t contains **site energies**. Let 1/H_1 = 1/pi + 10^5 pi/(g^2 lam^2).

| name | statement |
|---|---|
| `RepulsiveElectrons.statement` | There is lam_0 > 0 so that for 0 < lam <= lam_0, every g > 0 and every \|h\| < H_1 the following holds on every large lattice (n >= n_0; n_0 may depend on lam, g, h): the state without field has the least energy, and **every** state of least energy has B = 0 on **every** square. The same holds if E(A) is the lowest energy among the states with exactly 5 (2n)^3 electrons, one per site. |
| `RepulsiveElectrons.comparison` | For all numbers of electrons together: for \|h\| > 2 pi every state of least energy has flux (every lam >= 0, every n), so the state without field is never one. For lam = 0 it is not one either, for every h different from 0, if the lattice is large. |
| `RB.five` | the cluster has the properties (P1), (P2) of the paper, with one state of 4 and one of 6 electrons, J_0 >= 13 and 0 <= an <= 1/4 (the gap 39/500 is proved on the way) |

In one sentence: for one designed, finely tuned crystal of five-site clusters, in which the only interaction between electrons is the same repulsion on every site, and in which site energies chosen by hand help to bind the pairs, Lean has checked: if the hopping between the clusters is weak enough (how weak is not computed),
then in the state of least energy of electrons and field a weak applied field, below a positive bound, is completely absent, on every square of the lattice.

What has to be said with it:

* **The site energies are essential.** No term is an attraction between electrons, but the site energies -22, 22 are larger than half the repulsion: a second electron on the site 1 costs -22 + 20 = -2. Effectively two electrons on a cluster do attract each other: E_4 + E_6 - 2 E_5 = -0.2135 (floating point). Without site energies this cluster has no pair at the tested repulsions.
* **Finely tuned.** With all other numbers fixed the pair exists only for a repulsion between 39.635 and 40.287, and changing the site energies alone by 1 per cent destroys it (floating point, `../programs/block_v.py`).
* **lam is not the amplitude of the hopping.** Between the sites 0 of neighbouring clusters the amplitude is 900 lam. The number 10^5 depends on the units (repulsion 40) and on this scale; it cannot be compared with the 10^4 of the first theorem.
* lam_0 and n_0 are not computed; the sides considered are at least 10^10. Temperature zero, states of least energy only. Everything under "What is not here" holds for this theorem as well.
* The two other blocks with repulsion of the paper are **not** in Lean: (I), which needs no site energies, and (IV).

How it is proved: the general part (everything except `BlockTwo/` and the last files) is the same as for the first theorem. `Repulsion/` shows that the cluster has the needed properties. One inequality between integer matrices, 8 K + 567 + v v^T + w w^T >= 0 (K the matrix of the cluster, v and w two integer vectors), leaves room for two low states only.
It is split into 36 sectors and written as L L^T plus a diagonally dominant rest, which the kernel evaluates (`Cholesky`, `Sectors`, `Data*`). J_0 and an come from approximate eigenvectors with integer components and bounds for their errors (`Decay`, `Checks`, `Near`, `Five`).

## What is not here

* **The other blocks.** In the first theorem the attraction U inside the clusters is put in by hand, in the second the site energies. The paper has two more blocks with repulsion, (I) without and (IV) with designed site energies, and another block with attraction, (III). For none of these three the theorem is proved in Lean. For (I) the paper uses a longer argument
  (Sections 9 to 11), which is not in Lean.
* **lam_0, n_0 and C are not computed.** They exist. From the constants in the lemmas lam_0 is extremely small, and H_1 is then smaller still (it is at most g^2 lam^2/(10^4 pi), in the second theorem g^2 lam^2/(10^5 pi)). The paper has a theorem with numbers (Theorem 2.6: t = U/8, lam <= 10^-4 U, side >= 10^5); it is computer-assisted
  and **not** in Lean. The theorem here is a statement of existence without a physical size. All lattices considered have side at least 10^10, an artefact of the estimate of a lattice sum.
* **H_1 is not the critical field.** It is a lower bound for the field at which flux enters. Nothing is said between H_1 and 2 pi.
* **A designed crystal.** Clusters, orbitals, site energies, the signs sgn_b and the ratio t/U = 31/224 are chosen for the proof. This is not the Hubbard model with one orbital per site, and it is no material.
* **B = 0 is a statement about the field.** It does not exclude flat gauge fields with phases around the torus (for the first theorem `onlySmallPhases` bounds these phases), and it says nothing about currents.
* **State of least energy only.** No temperature, no resistance, no trapped flux, no cooling in a field.
* **No surface.** A torus has none. Nothing is proved about currents near a surface or a penetration depth.
* **A classical static field.** It does not fluctuate, and it does not act on the spin. No Coulomb force between the clusters.
* **Vanishing induction in a microscopic model of lattice fermions is not new:** J.-B. Bru and W. de Siqueira Pedra proved it for an attraction of infinite range without hopping (see the paper, Section 2.12). Here the interaction is on-site and the field acts on the motion of the electrons.

## The paper and Lean

| in the paper (version 5; the numbers of theorems, equations and sections are those of versions 3 and 4) | in Lean | not in Lean |
|---|---|---|
| (2.1), (2.2): block, H_A, E(A); (2.5), (2.6): magnetic field, total energy | the definitions of the page; `car`: anticommutation relations; `E_isLeast`, `Ehalf_isLeast`: the two energies are eigenvalues, the lowest ones | |
| (P1), (P2), J_0, the anisotropy a_n (written `an`) | `EF.PB`, `PB.J0`, `PB.an`; for block (II) at t/U = 31/224: `EF.tri` (one state with 2 and one with 4 electrons, gap >= 1/28), J_0 >= 33 (`tri_J0`), 0 <= an < 0.18 (`tri_an`) | the blocks (I), (III), (IV); other values of t/U. For block (V) see the row of Theorem 15.1. `EF.PB` also asks that rho of (2.3) is antisymmetric in the two spins; in the paper this follows from the spin symmetry, here it is proved for block (II) |
| Theorem 2.2(i): E(A) >= E(0) | `OpIneq.noFieldLowers`, every block with (P1) | Theorem 2.2(ii) |
| Theorem 2.3: no flux below H_0 | for block (II), with the smaller field H_1 in the place of H_0: (i), also at exactly half filling; (iii) and (iv) for all numbers of electrons together. For block (V) the same without (iii), see the row of Theorem 15.1 | H_0, part (ii), (iii) and (iv) at exactly half filling, (iii) for block (V), the blocks (I), (III), (IV) |
| Theorem 2.4: small anisotropy | for block (II); the constant a_E = lam^2/10^4 in (2.15) is about 140 times smaller than the one of the paper (floating point: J_0 = 33.50, an = 0.0245); (2.14) holds for every side of at least 10^10, for every lam <= lam_0 and every gauge field. For any block with `PB`, J_0 > 0 and an <= 2/5 the inequality is `EM.electrons_local_ex` | an between 2/5 and 0.46, the constant a_1 |
| Theorem 15.1: block (V), repulsion and site energies | `RepulsiveElectrons.statement`; (P1), (P2), J_0, an: `RB.five`; the constant a_E = lam^2/10^5 is about a thousand times smaller than the one of Theorem 2.4 (floating point: J_0 = 26.73, an = 0.0561) | the fine tuning, the numbers in floating point |
| Theorem 2.5 (model B, pair hopping put in), Theorem 2.6 (explicit threshold) | | all of it |
| exactly half filling | `NoFluxElectrons.statement` and `RepulsiveElectrons.statement`, second halves; `EF.half_ground`: without field the lowest energy is attained at half filling | |
| Theorem 5.3 (operator inequality) | `OpIneq.inequality`, `EF.op_all`; for the pairs `EF.op2` | |
| Section 6: dressed pairs, rare broken pairs, second order | `EF.dressing_pb`, `EF.few_broken`, `EF.Pb_V2` | |
| Sections 7, 8: repeated weak measurements, feedback | `EM.basic_err`, `EM.feed`: one round of constant strength in the place of many rounds; `EM.star_torus`, `EM.sqrtR_three` | the optimised constants |
| Theorem 12.1 (flux inequality) | the folder `Flux`; `NoFlux.noFlux_H₀`: no flux below the field H_0 of (2.12) for any matter that has the weaker inequality (2.11) | |

## The proof

1. *A field costs a classical gradient energy.* A reflection argument compares the electrons in the field A, with sources for pairs, with the electrons without field. (`Electrons/`, `GaussianDomination/`, `XYTwist/`)
2. *Pairs.* A unitary transformation dresses the pairs with the virtual hops of single electrons. Broken pairs are rare in the ground state, in every cluster, for every field. In second order in lam the pairs form a magnet of spins 1/2 with the phase A. (`Pairs/`, `Dressing/`)
3. *Weak measurement and feedback.* A completely positive evolution, started in the ground state, measures the pair operators weakly and lets the source follow the outcome. It gains an energy proportional to M(A) and destroys less than that; every error carries the same weight W, so no error grows with the volume. (`Measurement/`, `XYLocal/`, `LatticeSum/`)
4. *The cluster.* First theorem: the energies of the 64 states of the cluster, a certificate with 62 squares and rational numbers, checked by the kernel. (`BlockTwo/`) Second theorem: 1024 states, integer matrices, see above. (`Repulsion/`)
5. *Flux.* If there is flux through the torus, M(A) and the field energy cannot both be small. (`Flux/`, `Field/`)
6. The pieces together, and the translation to the page. (`Final/`, `NoFluxElectrons.lean`; `Repulsion/Final.lean`, `RepulsiveElectrons.lean`)

## Credit

Reflection positivity and Gaussian domination: F. J. Dyson, E. H. Lieb and B. Simon (1978); J. Froehlich, B. Simon and T. Spencer (1976). The matrix of a state between two halves, and flux pi as the best flux: E. H. Lieb (1989, 1994). Order of electrons with attraction in gauge fields: T. Koma. The paper has the full list.

## How to compile

Lean 4.35.0 and Mathlib v4.35.0, commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (fixed in `lean-toolchain` and `lake-manifest.json`).
With [elan](https://github.com/leanprover/elan) installed, in a new terminal and in this folder:

    lake exe cache get        # downloads the compiled Mathlib, several GB
    sh build.sh               # compiles the 181 files, compares the output with axioms.txt and axiomsRepulsion.txt, runs the two controls; last line: DONE

If you already have a Lean project with exactly this Mathlib, `sh build.sh PATH_TO_THE_PROJECT` uses it and writes nothing there. Measured on a computer in a data centre, from an empty folder, for the first theorem: its 160 files, the comparison and the control need 99 minutes one after the other (several at the same time: less); at most 11.6 GB of memory for one file.
The 21 new files need about 25 minutes more, at most 7.5 GB for one file.
The compiler prints warnings about style; they do not matter.

**What was compiled where.** The first theorem: all 160 files together from an empty folder, in a data centre (`logs/`). The second theorem: the 21 new files (`Repulsion/`, `RepulsiveElectronsStatement.lean`, `RepulsiveElectrons.lean`) were compiled on a Mac on top of the object files of the others, under other file names;
the files here have the same code, other names, `import` lines and comments. The kernel of Lean accepts them, and the output of `CheckRepulsion.lean` was `axiomsRepulsion.txt`. Afterwards all 181 files were compiled together from an empty folder on a computer in a data centre; both comparisons and both controls came out as expected (118 minutes one after the other). `nanoda` reports for the second theorem: `Checked 80949 declarations with no typechecker errors`; `leanchecker` accepted all 181 modules; at most 11.6 GB of memory. For that machine the name in the copyright lines and one link in a comment of `LatticeSum/PTNumber.lean` were replaced; the code is the same. (`leanchecker` ran on a copy in which three files had other comments; the changed files were replayed again. This copy was built completely, too, on the same kind of machine, and `nanoda` reports the same number of declarations for it. The object files of the two builds are not all equal byte for byte: 117 of 181 differ. The same happens between builds of equal sources.)

## Axioms

`Check.lean` prints the definitions, the statements and the axioms of the first theorem, `CheckRepulsion.lean` those of the second; `axioms.txt` and `axiomsRepulsion.txt` are their outputs. All theorems named above depend on `propext`, `Classical.choice` and `Quot.sound` only, the three standard axioms of Lean and Mathlib. There is no `sorry` and no `native_decide`.

## Control

`Control.lean` gives the proof of the theorem to the kernel together with the unchanged statement, which has to be accepted, and with changed ones, which have to be refused because the types do not match: 10^2 in the place of 10^4; 2 pi in the place of the pi in 1/pi; B modulo 2 pi in the place of 4 pi;
and at half filling 10^2, B modulo 2 pi, and two electrons per cluster in the place of three. A refusal shows only that these numbers occur in the statement that was proved. It does **not** show that the changed statement is false. Changes inside the Hamiltonian (repulsion, all signs +1) are not tested in this way:
the kernel runs out of time when it compares two different Hamiltonians, and that decides nothing; there the page itself has to be read. `ControlRepulsion.lean` does the same for the second theorem, with 10^5 in the place of 10^4, and at half filling with four electrons per cluster in the place of five. Two limits are proved instead: `comparison` shows that lam > 0 cannot be replaced by lam >= 0, and that no theorem of this kind holds for fields above 2 pi.

## Second check

    sh recheck.sh             # after build.sh; with PATH_TO_THE_PROJECT as above; last line: DONE

checks the main theorems with everything they depend on, Mathlib included, with `nanoda`, a proof checker written in Rust independently of Lean's kernel, and replays all declarations of these files with `leanchecker`, one module per run. Both programs come with the Lean toolchain. For these files `nanoda` reports: `Checked 79547 declarations with no typechecker errors`. (It adds that it cannot print the list of axioms; an axiom that is not on the list of the three makes it stop.) `leanchecker` accepted all 160 modules. Both together: 89 minutes one after the other, at most 11.0 GB. Mathlib itself is not replayed with `leanchecker`; `nanoda` checks the part of it that the theorems use. These numbers belong to the first theorem. For the second the step is called `nanodaRepulsion`; the state of its checks stands under "What was compiled where".

## How it was checked

The proofs were written by AI systems under the author's direction and compiled under other file names. For the first theorem, an AI system that had not written them then compared every definition of the final statement with version 3 of the paper (its theorems are unchanged in version 4), computed the numbers of the cluster (energies, gap, J_0, an) and the
energy of the pairs in second order with separate programs in floating point, wrote the page `NoFluxElectronsStatement.lean` and `comparison`, and compared the files of this folder with the files it had checked: they differ only in the header, the `import` lines and the comments. `Flux/`, `XYTwist/`, `XYLocal/`, `LatticeSum/` and
`GaussianDomination/` are files of earlier folders of the same author. A second AI system then read the page `NoFluxElectronsStatement.lean` line by line, without its proof. For the second theorem, an AI system that had not written it read `RepulsiveElectronsStatement.lean` line by line and compared it with the first page, computed the numbers of the cluster with its own program, and checked the integer certificate of the 36 sectors with its own program in exact arithmetic.
**No human expert has reviewed these files.** That the statements say what the words above say has to be checked by a reader: it is one page each.

## Files

| folder or file | content |
|---|---|
| `NoFluxElectronsStatement.lean`, `NoFluxElectrons.lean` | the page; its proof from `Final/` |
| `RepulsiveElectronsStatement.lean`, `RepulsiveElectrons.lean`, `Repulsion/` | the page of the second theorem; its proof; the cluster with repulsion and site energies |
| `OperatorInequalityStatement.lean`, `OperatorInequality.lean`, `Electrons/`, `GaussianDomination/`, `XYTwist/` | the operator inequality for all blocks with a mirror symmetry (Section 5 of the paper) |
| `Pairs/`, `Dressing/`, `Measurement/`, `BlockTwo/`, `Field/`, `Flux/`, `Final/` | see "The proof" |
| `XYLocal/`, `LatticeSum/` | from `hard-core-critical-field/lean`: covariant Laplacian, measurement of spins, the lattice sum 0.2527... "The paper" in their comments is another paper |
| `Check.lean`, `axioms.txt`, `Control.lean`, the same three with `Repulsion` in the name, `build.sh`, `recheck.sh` | see above |
| `logs/` | the output of the build, the control and the second check of the first theorem (version 4); `logs/*-v5.log`: the same for all 181 files |

## Licence

Copyright (c) 2026 Arhan Canli. The files in this folder are released under the Apache License 2.0, the licence of Mathlib; see `LICENSE`.
