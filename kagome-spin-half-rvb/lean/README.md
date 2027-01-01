# The part of the proof that is written in Lean 4

Section 11 of the paper describes this part, its premise and the state of its compilation. The theorem here is an implication:

    theorem KagomeGap.Join.gap_of_certificate (cert : Certificate) : Kagome.GapOnParallelograms

`Certificate` says that the seven inequalities of line A of Theorem 2.1 hold. They are **not proved in Lean**; the two chains of programs in `../programs` prove them, with bounds for all rounding errors. `GapOnParallelograms` is Theorem 2.1 (i): one positive lower bound for the gap on all parallelograms with open boundary.

Not in Lean: the seven inequalities, tori, the infinite system, Proposition 2.2 (ii), Corollary 2.3 (no magnetic order), the lines B and C.

## Which file holds which statement

| paper | name in Lean | file |
|---|---|---|
| Section 2: triangles, parallelograms, coverings, Hamiltonian; Theorem 2.1 (i) as a statement | `Tri`, `para`, `V`, `ham`, `GapOnParallelograms` | `KagomeGap/Model.lean` |
| Section 2.3: cut steps, windows, the forms, formula (2.4), line A of (2.5) | `om`, `form`, `IsWin`, `Cert`, `Certificate` | `KagomeFront/Certificate.lean` |
| Proposition 2.2 (i): kernel of the Hamiltonian on parallelograms | `kern_all` | `KagomeGap/KernAll.lean` |
| Lemma 3.1 with the symmetries of the lattice, for the seven windows | `local_C` | `KagomeGap/WinAll.lean` |
| Lemma 3.3 (i) for parallelograms: coverings are linearly independent | `V_inj` | `KagomeGap/TileInj.lean` |
| Proposition 4.2 for parallelograms: (4.1) implies the gap | `gap_of_LT_tensors` | `KagomeGap/GapLT.lean` |
| Lemma 5.1, the linear algebra | `step_split` | `KagomeFront/Certificate.lean` |
| (P1): the reduction to 911 beginnings; their evaluation by the kernel | `beginnings_line_A`; `Pic.beginningsK` | `KagomeFront/ReduceBegs.lean`; `KagomeFront/ReduceAll.lean` |
| (P2): the premise | `Certificate` | `KagomeFront/Certificate.lean` |
| (P3): Lemma 9.2 for the windows with a second cut line | `Ears`; `Ear.ears` | `KagomeFront/Ears.lean`; `KagomeFront/EarsDone.lean` |
| (P4): Section 7, a legal plan after every loss | `legalises_lA` | `KagomeFront/LegalAll.lean` |
| (P5): Section 9, the single moves of the walk | `leftW_lA` | `KagomeFront/TurnAll.lean` |
| Section 9: no circuit has an exponentially small probability | `circuit_real` | `KagomeFront/RealCircuit.lean` |
| Section 9, order of the constants | `constants_together` | `KagomeFront/TurnAll.lean` |
| the theorem with the premises (P1) and (P2) | `gap_of_certificateK` | `KagomeGap/GapEars.lean` |
| **the theorem with the premise (P2) only** | `gap_of_certificate` | `KagomeGap/GapCertificate.lean` |

The comments were written while the files were made. Where a comment calls something open that this table gives to a file, the table counts.

## Build

Lean 4.35.0, Mathlib v4.35.0 (commit 56a005855ea17e0b0958f73ec801ae140b0a1679), fixed in `lean-toolchain` and `lake-manifest.json`. 554 files, 12 MB. With the version manager elan, in this folder:

    lake exe cache get
    lake build KagomeGap.GapEars          # everything except the trees of pictures
    lake build                            # all files

We estimate about 35 hours on one processor core for all files; most of this time goes into the trees of (P1). The command `#print axioms` at the end of `KagomeGap/GapCertificate.lean` must name `propext`, `Classical.choice` and `Quot.sound` and nothing else. No file contains `sorry`, `native_decide` or an added axiom.

Licence: Apache 2.0 (file `LICENSE` in this folder).
