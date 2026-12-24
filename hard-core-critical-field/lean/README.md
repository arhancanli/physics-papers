# No magnetic flux below an explicit applied field in the ground state of hard-core bosons on a cubic torus: a proof in Lean 4

This folder contains a formal proof of one statement about charged hard-core bosons on the cubic lattice at temperature zero. It belongs to the paper "A positive lower critical field for
hard-core lattice bosons at half filling", version 2, which proves much better numbers on paper and with certified computations. **Read `MeissnerStatement.lean` first:** one page, only Mathlib is
needed, every definition and the three statements.

**The model.** On the periodic lattice (Z/L)^3 each site holds at most one boson; the bosons hop between nearest neighbours with amplitude 1. There is no other force between them and no
chemical potential. This is the spin-1/2 quantum XY model. The bosons are charged: a classical static gauge field A gives the phase A_b to a hop along the bond b,

    H_A = - sum over bonds b = (x,y) of ( e^{i A_b} a*_x a_y + e^{-i A_b} a*_y a_x ),      E(A) = lowest eigenvalue of H_A, for all particle numbers together.

The magnetic field B is a real number on every plaquette, equal to the curl of A up to multiples of 2 pi, and without monopoles: the flux out of every unit cube is zero. Net flux through
the torus is allowed; it is 2 pi k with an integer k. The field has its own energy, with a coupling constant g > 0, and an applied field h acts in direction 3:

    G(A,B) = E(A) + (1/(2 g^2)) sum over plaquettes p of (B_p - H_p)^2,      H_p = h on the plaquettes orthogonal to direction 3, H_p = 0 on the others.

The total energy G is minimised over all fields (A,B). Let

    1/H_0 = 1/pi + 3000 pi/g^2.

**The theorems.** L is even and g > 0.

| name | statement | sizes |
|---|---|---|
| `Meissner.noFluxBelow` | If \|h\| < H_0, then the state without field (A = 0, B = 0) has the least energy, and **every** field of least energy has B = 0 on **every** plaquette, and E(A) = E(0). | L >= 10^10 and L > 2 g^2/(pi (H_0 - \|h\|)) |
| `Meissner.fluxCosts` | The flux through all planes orthogonal to direction 3 is the same number 2 pi k, and G(A,B) - G(0,0) >= (2 pi/g^2)(H_0 - \|h\|) \|k\| L - 4. For k = 0 or \|h\| >= H_0 this says nothing. | L >= 10^10 |
| `Meissner.fluxAbove` | If \|h\| > pi, then every field of least energy has B different from 0 on some plaquette. | every even L |

In words: below H_0 not a single flux quantum enters, neither in a vortex nor spread out. A flux quantum would lower the energy of the field, but the bosons pay for it an energy
proportional to L, and the price is higher.

| g^2 | 1 | 10 | 100 | 1000 |
|---|---|---|---|---|
| H_0 in this folder (rounded down) | 0.000106 | 0.00106 | 0.0105 | 0.102 |

B and h are fluxes per plaquette; the flux quantum is 2 pi.

## What is not here

* **Small constant.** The paper has H_0 = 0.0690, 0.422, 1.63 for g^2 = 1, 10, 100 at T = 0 (Theorem 2.1). The number 3000 comes from a short proof with rough estimates. Nothing is said about
  H_0 <= |h| <= pi. The size 10^10 is an artefact of the proof; it comes from the estimate of a lattice sum.
* **No surface.** The torus has no boundary. Nothing is proved about currents, or about the decay of a field inside a sample.
* **A classical static field.** For each field the bosons are in their ground state, and then one minimises over the field. There are no photons and no fluctuations of the field.
* **Temperature zero, three dimensions, bosons.** The paper also treats T > 0 and, for small g, two dimensions. The bosons are a textbook model of a charged superfluid. Nothing is said about electrons.
* **All particle numbers together.** The paper also has the statement for exactly L^3/2 particles.
* **B = 0, not A = 0.** The paper also proves that A is gauge equivalent to 0 (for large L). In Lean only B = 0 and E(A) = E(0) are proved: a small twist of the boundary condition is not excluded.
* `fluxAbove` is elementary: flux 2 pi through one straight column of plaquettes is not felt by the bosons at all. So pi is a bound for the lattice model.

## The paper and Lean

| sentence in the paper (version 2) | theorem in Lean | not in Lean |
|---|---|---|
| Remark 2.7 (a machine-checked version): no flux for \|h\| < H_0, 1/H_0 = 1/pi + 3000 pi/g^2; the price of flux; no minimiser with B = 0 for \|h\| > pi | `Meissner.noFluxBelow`, `Meissner.fluxCosts`, `Meissner.fluxAbove` | |
| (2.1), (2.5), (2.6): the Hamiltonian, the field, the total energy at T = 0 | the definitions in `MeissnerStatement.lean`; `Meissner.E_isLeast`: E(A) is an eigenvalue and the lowest one; `Meissner.exists_flux`: for every integer k there is a field with flux 2 pi k | T > 0; fixed particle number |
| Section 2.2: the flux through all planes orthogonal to direction 3 is the same number 2 pi k | `QFlux.flux_three`, part of `Meissner.fluxCosts` | |
| Theorem 2.1(i), T = 0 | `Meissner.noFluxBelow` with a smaller H_0 and explicit sizes; `QFlux.no_flux_large`: for every \|h\| < H_0 it holds for all large even L | the numbers of the table, T > 0, gauge equivalence, L^3/2 particles |
| Theorem 2.1(ii), second sentence: \|H\| > pi | `Meissner.fluxAbove`, T = 0 | the numbers H_1(g), T > 0 |
| Proposition 4.1, T = 0 (Gaussian domination with a gauge field) | `XYT.gaussian_domination`, every dimension, L even | T > 0 |
| (6.5) in Remark 6.5: sqrt(\|k\|) <= sqrt(M(A)/2) + (1/(2 pi)) (sum B_p^2)^(1/2) for a plane torus | `QFlux.flux_inequality` for unit vectors, `QFlux.flux_weight` for M(A), `QFlux.weight_duality`: there is no duality gap; every L >= 1 | |
| Lemmas 6.1 to 6.4 | | all of it; Lean uses (6.5) in their place |
| Section 7: a lower bound of E(A) - E(0) by the sum of the W_x, for every gauge field | `XYT.local_inequality`, `XYT.local_bound_three`: another proof, smaller constant | Theorem 7.2 with its constants |
| Theorems 2.2 and 2.3, Proposition 2.4, Sections 5 and 8 to 14 | | all of it |

## The proof

The formal proof is not the proof of the paper. Let Delta_A be the operator with <f, Delta_A f> = sum over bonds of |f_x - e^{i A_b} f_y|^2.

1. *Flux forces a gradient.* In a plane torus with flux 2 pi k there are numbers W_x >= 0 with W <= Delta_A as operators and sqrt(|k|) <= sqrt(sum W/2) + (sum B^2)^(1/2)/(2 pi). Idea: go around a plaquette and
   turn the phase at constant speed, in total by pi - B_p. The curve then leads on the unit sphere from a vector psi to -psi, so its length is at least pi. Add up over the plaquettes. W is read
   off from a configuration of unit vectors of least energy, in one dimension more than there are sites. (`Flux/Arc`, `Flux/Main`, `Flux/Dual`)
2. *Three dimensions.* The weights of the planes orthogonal to direction 3 together are a weight W <= Delta_A; without monopoles k is the same in all planes. (`Flux/Slice`)
3. *A gradient costs energy.* For every gauge field A, all W_x >= 0 with W <= Delta_A and 0 < s < 1, with j = sqrt(12), kappa = sqrt(6)/(2 sqrt(j)), phi = ((Delta_A^{-1} + (12 - Delta_A)^{-1})/2)^{1/2}:

       E(A) - E(0) >= (s/2) [ sum W/(1 + kappa s) - (j/(1-s))^{1/2} Tr W phi ].

   Let Q be a matrix with 0 < Q <= Delta_A and take a unit vector that minimises <H_A> - <m, Q m>, where m_x = <a_x>. The second variation at the minimiser is not negative. Summed over suitable directions
   it gives, with numbers Lambda_x >= 0 and w_x and vectors t_j that belong to these directions,

       (2)   sum_x w_x <= 2 sum_x w_x |m_x|^2 + 2 Re sum_x Lambda_x conj((Q m)_x) m_x + sum over bonds of (Lambda_x + Lambda_y) <hop_b> + sum_j <t_j, Q t_j>.

   The left side is where the hard core enters: a a* + a* a = 1. So m is large, and Gaussian domination, <H_A> >= E(0) + <m, Delta_A m>, turns this into energy. (`XYLocal/Var` to `XYLocal/Local`)
4. *The trace.* Tr W phi <= 0.5063 sum W + 152 for even L >= 10^10. The powers of the hopping matrix with phases are bounded entry by entry by those without phases; what remains are return probabilities of the
   simple random walk and a lattice sum. (`XYLocal/Kernel`, `XYLocal/Three`, `LatticeSum/`)
5. With s = 1/40: E(A) - E(0) >= sum W/3000 - 4. Steps 2 and 5 give the price of a flux quantum, and E(A) >= E(0) settles k = 0. (`Flux/Expel`, `Flux/Final`)

## Credit

Reflection positivity and Gaussian domination: J. Froehlich, B. Simon and T. Spencer, Commun. Math. Phys. 50, 79 (1976); for quantum spins F. J. Dyson, E. H. Lieb and B. Simon,
J. Stat. Phys. 18, 335 (1978). The matrix |Psi| of a ground state: E. H. Lieb, Phys. Rev. Lett. 62, 1201 (1989). The kernel bound in step 4 uses the diamagnetic inequality.

## Where to begin

1. `MeissnerStatement.lean`: the lattice, the matrix that removes a boson, H_A, the lowest eigenvalue, the curl, the fields, the energy G, H_0, and the statements `NoFluxBelow`, `FluxCosts`, `FluxAbove`.
2. The end of `Meissner.lean`: `noFluxBelow : NoFluxBelow`, `fluxCosts : FluxCosts`, `fluxAbove : FluxAbove`; before it the checks of the definitions `E_isLeast`, `H₀_range` (0 < H_0 < pi) and `exists_flux`.
3. `axioms.txt`: the definitions, the statements and the axioms as Lean prints them. `QFlux.no_flux_plain` is the main theorem once more, written with the definitions used in the proof.

What follows `:= by` is proof and need not be read. Lean checks that the proofs prove the statements. That the statements say what the words above say has to be checked by a reader.

## How to compile

Lean 4.35.0 and Mathlib v4.35.0, commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (fixed in `lean-toolchain` and `lake-manifest.json`).
With [elan](https://github.com/leanprover/elan) installed, in a new terminal and in this folder:

    lake exe cache get        # downloads the compiled Mathlib, several GB
    sh build.sh               # compiles the files, compares the output with axioms.txt, runs the control; last line: DONE

If you already have a Lean project with exactly this Mathlib, `sh build.sh PATH_TO_THE_PROJECT` uses it and writes nothing there. Measured on a laptop: 21 minutes for the 42 files, the comparison and the
control, one after the other, with two threads and other programs running; at most 6.6 GB of memory (with `LEAN_OPTS="-j2 -M6000"` the control stops for lack of memory, with `-M7500` it passes). `lake build` compiles the same 42 files;
that it finds all of them was tested with files that contain only the import lines.
The compiler prints warnings about style; they do not matter.

## Axioms

`Check.lean` prints the definitions, the statements and the axioms; `axioms.txt` is its output. The theorems named above depend on `propext`, `Classical.choice` and `Quot.sound` only,
the three standard axioms of Lean and Mathlib. There is no `sorry` and no `native_decide`. A finite sum over closed walks (`wgo_le` in `LatticeSum/PT2Walk.lean`) and some tables of whole numbers in
`LatticeSum/PTNumber.lean` are evaluated by the kernel of Lean itself; no compiled code is trusted.

## Control

`Control.lean` gives theorems with their proofs directly to the kernel, unchanged and with a changed number: the main theorem with 1/100 in the place of 3000 (false by Theorem 2.1(ii) of the paper), the bound
of step 5 with 3 in the place of 1/3000 (false, Remark 2.6 of the paper), the inequality of step 1 with 3 pi in the place of 2 pi (false, `QFlux.example_dirac`), and the finite sum `wgo_le` with the exact value of the
sum as the bound and with that value minus one. The kernel has to refuse the four false statements and to accept the other five; `build.sh` checks this.

## Second check

    sh recheck.sh             # after build.sh; with PATH_TO_THE_PROJECT as above; last line: DONE

replays all declarations of these files with `leanchecker`, one module per run, and checks the main theorems with everything they depend on, Mathlib included, with
`nanoda`, a proof checker written in Rust independently of Lean's kernel. Both programs come with the Lean toolchain. For these files `leanchecker` accepted
all 42 modules, and `nanoda` reports: `Checked 72057 declarations with no typechecker errors`. (It adds that it cannot print the list of axioms. If `Classical.choice` is taken out of the
permitted axioms, it refuses the main theorem, as it must.) Both together took 16 minutes on the same laptop; at most 6.3 GB of memory.
Mathlib itself is not replayed with `leanchecker`; `nanoda` checks the part of it that the theorems use.

## How it was checked

All 42 modules were rebuilt from nothing, from the sources in an empty folder, and then checked with two kernels: `leanchecker`, that is Lean's own kernel, accepted all 42 modules, and `nanoda`
checked the three theorems and the three checks of the definitions with everything below them, Mathlib included: 72038 declarations, no error. This was done before the modules got the names they have
here; the files of this folder differ from the files checked then only in headers, `import` lines and comments. The two sections above are about a separate build of this folder.

The definitions were compared line by line with the model of the paper, and further facts about them were proved in Lean: for L >= 3 the Hamiltonian contains every bond once, H_A is Hermitian, energy and
curl do not change under gauge transformations, and fields of least energy exist for every even L, every g > 0 and every h (these additional files are not in this folder). The proof was also given to the kernel
with 2999 in the place of 3000, with 10^9 in the place of 10^10, and with a weaker condition on L: refused each time. That shows that the proof needs these numbers, not that the statements are false without them.

This was an automatic check, together with a check by an AI system that had not taken part in the proof. No human expert has reviewed these files.

## Files

| folder or file | content |
|---|---|
| `MeissnerStatement.lean`, `Meissner.lean` | the definitions and the statements; the proofs and checks of the definitions |
| `Flux/Def`, `Arc`, `Main`, `Dual`, `Examples` | the plane torus: definitions; one bond and one plaquette; the flux inequality; the duality; no field, one flux quantum on one plaquette, the uniform field |
| `Flux/Slice`, `Expel`, `Bridge`, `Final` | the planes of the cubic torus; expulsion from a local inequality; the link to `XYLocal`; the theorem |
| `XYLocal/Var`, `Diss`, `Master` | the minimiser and its second variation; double commutators; inequality (2) |
| `XYLocal/Mat`, `Star`, `Step`, `Local` | the matrices of the construction; the energy of the bonds at one site; one step; the local inequality in every dimension |
| `XYLocal/Kernel`, `Three` | the bound of the trace; the numbers for d = 3 |
| `XYTwist/` | eight files of `finite-twist/lean` of the same author, unchanged: the spin matrices, reflections, Gaussian domination on (Z/L)^d, the diamagnetic inequality, plane waves. "The paper" in their comments is "The free energy cost of a finite twist for hard-core bosons at half filling". `XYLocal/Kernel` needs `Plane`, which imports `Measure`, `Master` and `Final` |
| `LatticeSum/` | 14 files of `finite-twist/lean`, unchanged; they come from `potts3d-jump/lean` of the same author. Used here is one inequality about numbers, `Potts.LS.green_le_sharp`: for even L >= 10^10 the sum over all momenta q except 0 of 1/eps_q is at most 0.25287 L^3, eps_q = 2 sum_j (1 - cos(2 pi q_j/L)). The files also contain definitions and theorems about the Potts model, which are not used |
| `Check.lean`, `axioms.txt`, `Control.lean`, `build.sh`, `recheck.sh` | see above |
| `logs/` | the output of `build.sh`, of the control and of `recheck.sh` for the files in this folder |

## Licence

Copyright (c) 2026 Arhan Canli. The files in this folder are released under the Apache License 2.0, the licence of Mathlib; see `LICENSE`.
