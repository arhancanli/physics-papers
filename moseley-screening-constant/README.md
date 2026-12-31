# The screening constant in Moseley's law for large atoms without relativity is 1.597, not 1

Paper: `moseley-screening-constant.pdf` (source `moseley-screening-constant.tex`), 1 January 2027.

**The question.** In 1913 Moseley found that the strongest X-ray line of an element has an energy close to (3/4)(Z-1)^2 Rydberg. This gave the elements their true numbers Z. Textbooks explain the 1 by the one electron that is left in the innermost shell. What does the Schrödinger equation of all the electrons say?

**The result**, for neutral atoms with the full many-electron Schrödinger operator, without relativity, Z to infinity:
- The line energy is (3/4)(Z^2 - 2 s Z) + o(Z) Rydberg, with s = 1.596725619311291...
- The line energy is defined as a difference of two lowest energies: one with a hydrogen 1s function forbidden, one with a hydrogen 2p function forbidden.
- The number s is a sum over all closed hydrogen shells. The K shell gives 0.209 of it, the L shell 0.847.

**Why measured atoms look like 1** (a model calculation, not a theorem). In Hartree-Fock theory without relativity the constant grows with Z and passes 1 near argon. Relativity lowers the measured value. From neon to copper the growth adds about 0.2 and relativity takes away up to 0.19, so the measured value stays between 0.88 and 0.98.

**What it does not say.**
- Relativity is left out, although in heavy atoms it is larger than the whole effect of screening.
- The hole states are defined by a constraint. Life time, width and satellites of the line are not treated.
- The theorem is about the limit Z to infinity. There is no error bound for a given atom, and no real atom is near the limit.

**Whose work this rests on.** The energy of large atoms up to the term Z^2 (Solovej and Spitzer 2003) and standard inequalities (Lieb and Oxford; Lieb and Thirring). That the inner density of a large atom looks like hydrogen shells is a theorem of Iantchenko, Lieb and Siedentop. The textbook reason for the 1 was doubted before (Whitaker 1999, abstract read; Lesk 1980 and Razi Naqvi 1996 discuss the constant, only the titles could be read). The measured lines are from the NIST X-ray transition energies database.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. Nothing is verified in a proof assistant.

## How to run the programs (this does not verify the proofs, which are in the paper)

    bash programs/verify.sh python3 OUTFOLDER

About three minutes, one thread, below 280 MB; numpy, scipy and python-flint are needed. The last line must be `RESULT ALL PASSED`.

| file in `programs` | content |
|---|---|
| `cert_b.py` | s with error bounds, exact rational numbers, closed form of the shells; two damaged runs must be refused |
| `cert_a.py` | s with error bounds, sums over angular momentum; one damaged run must be refused |
| `shells.py` | s in floating point, by quadrature |
| `atoms.py` | Hartree-Fock energies of eleven atoms with a 1s hole and with a 2p hole, without relativity (floating point) |
| `shift.py` | relativistic shift of the line, Dirac minus Schrödinger in a self-consistent local potential (floating point) |
| `crosscheck.py` | second program for five atoms: other method for the Hartree-Fock numbers and for the relativistic shift (floating point) |
| `tfmodel.py` | the cruder Thomas-Fermi model up to Z = 100000 (floating point) |
| `measured.txt` | measured K alpha 1 energies used in the paper |
| `check.py` | tests all logs, five controls, compares `crosscheck.py` with `atoms.py` and `shift.py`, prints the table and the points of the figure |
| `verify.sh` | runs everything |
| `logs` | outputs of a complete run (1 January 2027), the source of the numbers in the paper |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
