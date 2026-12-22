# Formal proof of Gaussian domination in discrete time

`GD.theorem_F` in `GDTorus.lean` is Theorem 4.1 of the paper for `P_* = 1`: Gaussian domination for two-electron words in discrete time, for every dimension d >= 1, all even
side lengths, every finite set of modes, every finite number of time steps and any even operators of one block. It allows in addition a sign for each mode in the particle-hole map.

Not covered: the projected case of Theorem 4.1, Lemma 4.2, the passage to continuous time (Theorem 5.1), and everything after Section 4. The file `GDContinuum.lean` contains only
the remark that the bound passes to a limit when convergence is assumed.

Versions: Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679). They are fixed in `lean-toolchain` and `lake-manifest.json`.

Build (needs the Lean version manager elan):

    lake exe cache get
    lake build

The files contain no `sorry`, no added axiom and no `native_decide`. `GDAxioms.lean` prints the axioms of the main statements during the build;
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
| `GDContinuum`, `GDAxioms` | the remark on limits; list of axioms |
