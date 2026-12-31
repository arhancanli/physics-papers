# Exchange integrals and the thermal Woodward-Hoffmann ordering in ring models of interacting pi electrons

Paper: `reaction-rules-exchange.pdf` (source `reaction-rules-exchange.tex`), 31 December 2026.

**The question.** On heating, butadiene closes to a ring by turning its ends in the same sense, hexatriene by turning them in opposite senses; two ethenes do not add face to face, a diene and an ethene do. The rules of Woodward and Hoffmann order such reactions by the number of electrons in the ring of the transition state. What remains of this ordering when the pi electrons interact?

**The answer**, for ring models with one orbital per atom:
- *Repulsion that depends on the occupation of the atoms only:* the thermally favoured ring has the lower energy, for all hopping amplitudes, for every total spin (reversed for triplets) and at every temperature at fixed total spin. **This is mostly known mathematics** (Leggett 1991, Fye and others 1991, Loss 1992, Lieb and Loss 1993, Nakano 2000, Waintal and others 2008; in chemistry Mulder and Oosterhoff 1970; Hubbard rings related to the rules: Muechler and others 2014).
- *Exchange integrals, pair hopping, correlated hopping (new):* the ordering survives them below an explicit threshold (Theorem 2, by a criterion of Lorenz 1977), and it can fail beyond (exact example, ring of four atoms).
- *Four reactions of the textbooks (new):* in the Pariser-Parr-Pople model with exchange integrals of the size that we compute for carbon the threshold is missed by a factor of up to 6.5 (floating point), but the order of the barriers is proved by a computation with exact error bounds (Theorem 3, 16 cases).
- *Light:* the corresponding rule for the first excited singlet fails in the Hubbard model (exact example). In the Pariser-Parr-Pople model it held in our runs at the bond length 1.40 Angstrom and failed at some points at 1.80 Angstrom (floating point).

**What it does not say.** It is not a proof of the Woodward-Hoffmann rules. Only the pi electrons are treated, on given geometries that are the same for both rings; the sense of the turning enters as a sign; the sigma frame, strain and the motion of the nuclei are left out. The exchange integrals were computed by us in a small basis, without screening; for the Diels-Alder triplet the ordering fails already if they are doubled (floating point). The reaction path of the model is our choice.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. Nothing is verified in a proof assistant.

## How to run the programs

    bash programs/verify.sh python3 OUTFOLDER

A few minutes, one thread, below 280 MB; numpy and scipy are needed. The last line must be `RESULT ALL PASSED`.

| file in `programs` | content |
|---|---|
| `certificate.py` | part of the proof of Theorem 3: the 16 cases, with exact residuals in 64-bit integers; six controls that must be refused |
| `exact.py` | the two counterexamples in rational arithmetic; two controls |
| `checks.py` | random tests of the matrices and of Theorems 1 and 2 (floating point); three controls |
| `integrals.py` | the exchange integrals of Table 1 (floating point); one control |
| `paths.py` | the thresholds and the last column of Table 2, Table 3, Figure 1 and the numbers of Section 5 (floating point) |
| `ring.py` | the matrices of the model |
| `verify.sh` | runs everything and counts the controls |
| `logs` | outputs of a complete run (31 December 2026), the source of the numbers in the paper |

Theorems 1 and 2 are proved in the paper, not by the programs.

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
