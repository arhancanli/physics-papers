# Coherence from a finite store: the proof in Lean 4

Lean 4.35.0 and Mathlib v4.35.0 (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json` fix the exact versions). Nine files, about 2200 lines.

**Read first:** `Handover/Statement.lean`. It has all definitions and all statements with comments, and no proofs. `Check.lean` sets each statement next to its proof.

| Statement | Paper | In words |
|---|---|---|
| `OneCut` | Theorem 2, upper bound | every complex Hilbert space, unbounded modes A and B, every state without coherence between different charges of the inputs |
| `Device`, `BestConstant`, `OneQuantum` | Theorem 2, device | the explicit device for every n >= 1; no smaller constant; equality for n = 1 |
| `Growth` | Theorem 4 | the law for filters, from the law for one cut |
| `LorentzAlgebra`, `LorentzBeam` | Corollary 5(a) | the bound for a Lorentzian line |
| `OneCutStore`, `MapLemma` | remark after Theorem 2 | the form with two bounded operators on the store |
| `Control` | | with one more quantum in the store the bound with the constant of n is false |
| `LargeStores` | | the constant grows strictly with n and tends to 1 |

**Not proved here:** that a wave packet of a real beam is a mode, that the earlier mode commutes with everything on the side of the device, and that the evolution after the cut conserves the charge (hypotheses in `Cut`); that a density operator which commutes with the charge of the inputs is a sum of pure states with a definite charge (spectral theorem); the photon number and the coherence of the exponential modes of a stationary beam (hypothesis `cut` in `Beam`); the remark after Theorem 2 for unbounded operators; Theorems 3, 6, 7, 8, Corollary 5(b) and (c), the formula for large n.

**Build**

    lake exe cache get                     # compiled Mathlib, several GB
    lake build                             # all nine files
    lake env lean Check.lean               # the axioms of 14 statements; expected output: logs/axioms.txt
    lake env leanchecker Handover.OneCut   # second check by the kernel alone, for each file

`lake` may compile several files at once; each needs less than 0.5 GB of memory of its own. Our run (`logs/clean.log`) compiled one file after the other with `lake build Handover.NAME`, then replayed each file in the kernel. Our compiled Mathlib was already there, so `lake exe cache get` was not tried for this folder.

**Order of the files.** `Numbers` (the inequality between numbers), `OneCut` (Theorem 2, upper bound), `Ladder` (ladder operators on square summable functions), `Device`, `Stationary` (beams), `Best`, `Store`, `Example` (the hypotheses of the other statements are not empty).

The files were written by AI systems. An AI system that had not written them compared the definitions and statements with the paper; after that `Statement.lean` was changed only by `LargeStores` and by comments.
