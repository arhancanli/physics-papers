# Formal proof of Gaussian domination in discrete and in continuous time

* `GD.theorem_F` in `GDTorus.lean` is inequality (4.7) of Theorem 4.1 of the paper, with Z >= 0: Gaussian domination for two-electron words in discrete time, for every dimension d >= 1, all even
  side lengths, every finite set of modes with a sign for each mode, every finite number of time steps and any even operators of one block.
* `GD.theorem_GD_model` in `GDTrotterSymm.lean` is inequality (4.12) of Theorem 4.2, at every positive temperature, for every dimension, all even side lengths,
  every finite nonempty set of modes, all non-negative hopping weights and any real symmetric even operator of one block. The convergence of the
  time slicing is proved, not assumed. The weight w is bounded and continuous at almost every pair of times.

Not covered: the last statements of the two theorems (on Z^(j) and on E(N)), the limit of temperature zero, and Sections 5 to 11. So pair order (Theorem 2.3), Néel order (Theorem 9.1)
and the certified numbers are not verified in Lean.

The numbers of formulas and lemmas in the table below and in the comments of the files are those of the companion paper, folder `pair-order-triangles` of
<https://github.com/arhancanli/physics-papers>, where the discrete theorem is proved on paper. The files up to `GDAxioms` are the same as there.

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
