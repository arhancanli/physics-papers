# Formal proof of Gaussian domination in discrete and in continuous time

* `GD.theorem_F` in `GDTorus.lean` is Theorem 4.1 of the paper for `P_* = 1`: Gaussian domination for two-electron words in discrete time, for every dimension d >= 1, all even
  side lengths, every finite set of modes, every finite number of time steps and any even operators of one block.
* `GD.theorem_GD_model` in `GDTrotterSymm.lean` is inequality (5.4) of Theorem 5.1 for `P_* = 1`, at every positive temperature, for every dimension, all even side lengths,
  every finite nonempty set of modes, all non-negative hopping weights and any real symmetric even operator of one block. The convergence of the
  time slicing is proved, not assumed. The weight w is bounded and continuous at almost every pair of times.

Both statements allow in addition a sign for each mode in the particle-hole map. Their letters belong to orthonormal modes.

Not covered: the projected cases of Theorems 4.1 and 5.1, Lemma 4.2, the statement E(N) >= E(V) of Theorem 5.1, the change of modes at the beginning of
Section 5, the limit of temperature zero, and Sections 6 to 10. So the theorems on pair order (Section 3) are not verified in Lean, and neither are the certified numbers.

Theorem 5.1 for the Hamiltonian (2.5) itself, in both cases of P_*, with E(N) >= E(V) and with the inequality for the ground states at half filling, is proved in the Lean files in the folder
`explicit-pair-order/lean` (`Paper.tri_GD`, `Paper.tri_ground`). They use the files of this folder unchanged.

Versions: Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679). They are fixed in `lean-toolchain` and `lake-manifest.json`.

Build (needs the Lean version manager elan):

    lake exe cache get
    lake build

The files contain no `sorry`, no added axiom and no `native_decide`. `GDAxioms.lean` and `GDTrotterAxioms.lean` print the axioms of the main statements during the build;
every line must read `[propext, Classical.choice, Quot.sound]`.
A single file needs up to 4 GB of memory. To compile one file at a time: `lake build GDMax`, `lake build GDSquare`, and so on.

| file | content |
|---|---|
| `GDMax`, `GDSquare`, `GDTheorem` | the maximum argument and the square (4.20) |
| `GDFock` | fermion operators and Lemma 4.6 |
| `GDTrace`, `GDLimit` | traces of two mirror halves, formulas (4.14) to (4.16) |
| `GDCar`, `GDElectron` | the mirror map (Lemma 4.4) for electrons |
| `GDWords`, `GDBlocks`, `GDFinite`, `GDTheoremF` | words of blocks, Lemma 4.5, the bound for a system with mirror planes |
| `GDTorus` | the torus, the signs (2.4), Lemma 4.3, and `theorem_F` |
| `GDTrotterExp`, `GDTrotterSum`, `GDTrotterCube` | Lie-Trotter formula, sums over slices as integrals |
| `GDTrotterOrd`, `GDTrotterLim`, `GDTrotterSys`, `GDTrotterWords`, `GDTrotterPos`, `GDTrotterModel`, `GDTrotterTK` | time-ordered products of four letters, the Hamiltonian (5.1), convergence of all terms |
| `GDTrotter`, `GDTrotterSymm` | `theorem_GD`, `theorem_GD_model` |
| `GDContinuum` | the bound passes to a limit when convergence is assumed (not used by the later files) |
| `GDAxioms`, `GDTrotterAxioms` | lists of axioms |
