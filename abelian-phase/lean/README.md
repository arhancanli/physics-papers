# Two steps of the proof, checked in Lean 4

These files check two elementary steps of the paper. The rest of the proof is not checked in Lean.

| file | statement | place in the paper |
|---|---|---|
| `PLTrace.lean` | `traceNorm_sq_le`: Tr\|R^2\| <= Tr R\*R for every complex square matrix R. `traceNorm_sq_eq`: equality if R is normal. `traceNorm_eq_trace`: the definition of the trace norm used here (sum of the square roots of the eigenvalues of M\*M) is the usual Tr\|M\|. | first step in the proof of Lemma 3.1 |
| `PLPaths.lean` | `Np_add_Nm`: P+ + P- = binom(i+k, i). `four_Np_Nm`: 4 P+ P- >= 4 (binom(i+k, i) - 1) if the rectangle contains a vortex. `Np_mul_Nm_eq_zero`: P+ P- = 0 if it contains none. Here P+ and P- count the directed paths with sign + and -; they are called `Np` and `Nm` in the file, and k is called j. | proof of Lemma 4.1 |

Not covered:

- the improved bound (3.2) with the term Tr C^2, the square root R of 1+K as a power series, and the fact that K is normal without vortices;
- the expansion of Tr R\*R into paths, the average over the boundary twists, the count of the n starting points, and the sum S;
- everything else: the reduction of the spin model to hopping matrices, Sections 5 to 7, and Theorem 1.1.

## Build

Versions: Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679). They are fixed in `lean-toolchain` and `lake-manifest.json`. With the Lean version manager elan, in this folder:

    lake exe cache get
    lake build

The files contain no `sorry`, no added axiom and no `native_decide`. At its end each file prints the axioms of its theorems; every line must read `[propext, Classical.choice, Quot.sound]`.
