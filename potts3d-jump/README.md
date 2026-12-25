# Jumps of the magnetisation and the energy in the three-dimensional Potts model with at least six states

| file | content |
|---|---|
| `potts3d-jump.pdf`, `potts3d-jump.tex` | the paper (version 3) and its source |
| `certificates/cert_q7.txt` ... `cert_q24.txt` | the certificates (format: Section 7 of the paper); 18 to 24 are not needed for the theorem |
| `certificates/cert_q6.txt` | the certificate for six colours (format and proof: Appendix A of the paper) |
| `programs/` | the programs and `verify_all.sh`; for six colours `prog3.py`, `prog4.cpp`, `controls6.py`, `verify_q6.sh`, and `make_cert6.py`, which found the certificate (floating point, not part of the proof; needs `clarabel` as well) |
| `logs/` | reference logs of all runs |
| `lean/` | a formal proof in Lean 4 of Theorem 1.1 for every q >= 7, both parts (not q = 6), with a README and a licence (Apache 2.0) of its own |
| `LICENSE` | CC BY 4.0, for everything except `lean/` |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

For the nearest-neighbour ferromagnetic q-state Potts model on the cubic lattice and every integer **q >= 6** there is an inverse temperature **beta_\* >= beta_c** at which the spontaneous magnetisation and the energy density jump (not peer reviewed).

- The share of the favoured colour can never be 1/2, so it jumps over 1/2. The infrared bound for the indicator of one colour forbids 1/2 at low temperature, an entropy bound forbids it at high temperature.
- q >= 18: closed formula. q = 7 to 17: certificates, checked by two programs with rigorous error control. q = 6: a certificate with more inequalities (Appendix A), checked by two other programs.
- For q >= 18 the jump of the magnetisation is at least 0.258 (scale: share of the favoured colour, between 0 and 1).
- For every q >= 7 Theorem 1.1, both parts, has also been checked with Lean 4 and Mathlib (`lean/`). Lean proves part (2) by a different route than Section 6 of the paper (Section 8 describes it); it does not check the proofs in the text. **Lean covers q >= 7 only; the case q = 6 has not been checked in Lean.** The formal proof does not use the programs and certificates of this folder. Other AI systems, which had not written the files, compared the formal statement with the model, read the proof, rebuilt them in empty folders and had them replayed one by one by the kernel of Lean (in the last of three rounds, on part (2) and q = 7, 29 of 29 files passed). A second kernel, written in Rust, accepted the theorem with everything it uses, and false statements planted as controls were refused. Since then only comments in the files of the proof have been changed. This check does not cover Audit/Theorem7.lean, a later restatement of the theorem: Lean has compiled and replayed it, and another AI system has read its statement. No human specialist has checked the files.

## Limits

- **It is not proved that beta_\* = beta_c.** A weakly ordered phase between them is not excluded. So the paper does not prove that order first appears with a jump.
- We found no earlier proof of a first-order transition point on Z^3 with explicit q below 170; Pei (doi 10.5281/zenodo.25513787, December 2026) proves more for q >= 170, namely a jump at beta_c itself.
- The infrared bound for a single colour appears already in the preprints of Graham (doi 10.5281/zenodo.25306884, December 2026) and Pei.
- q = 5, 4 and 3 are not claimed. For q = 5 the method misses by about 0.012 (floating point); q = 3 needs new ideas.
- The proof in the text quotes standard theorems on the random-cluster model. For q = 6 nothing is formally verified. No human specialist has read the paper.

## How to verify

Needs a C++17 compiler, `python3` with `python-flint`, `numpy` and `scipy`, up to 900 MB of memory (program 3; all others less than 200 MB) and about five minutes for everything.

```
cd programs
./verify_all.sh                 # all parts, one after the other
./verify_all.sh sums build p2   # or single parts: sums build p1 p2 q6 controls small mc
```

`PY` and `CXX` choose the interpreter and the compiler, `OUT` the folder for the output (default `programs/out`).

| part | what it does | time |
|---|---|---|
| `sums`, `build` | checksums, compilation | seconds |
| `p1` | program 1 (ball arithmetic, Arb): lattice Green function, closed formula, all certificates | 15 s |
| `p2` | program 2 (own interval arithmetic in C++): the same, no common code | 5 s |
| `q6` | six colours: programs 3 (ball arithmetic) and 4 (intervals in C++, all colourings) and 17 altered files that both must refuse; also alone: `./verify_q6.sh` | 140 s |
| `controls` | 17 altered files and 3 wrong closed formulas must be refused by both programs, each for the stated reason (among them q = 2 and q = 6) | 50 s |
| `small` | exact tests of the inequalities in small systems (not part of the proof) | 2 s |
| `mc` | Monte Carlo illustration for q = 7 (not part of the proof) | 20 s |

The mathematics that connects the runs with the theorem is in Sections 2 to 6 and Appendix A of the paper and has to be read. The proof in `lean/` is separate from these runs.

## Changes

Version 3, 25 December 2026: reference added; no change of results. The paper now names L. Eriksson, https://github.com/lluiseriksson/potts-ising-simplex-ir-critical-bounds (10 December 2026): an infrared bound for all q colours together and an upper bound for beta_c that grows only like log q. We have read only the description of that repository.

Version 2, 23 December 2026: the theorem now includes q = 6 (Appendix A, programs 3 and 4, `cert_q6.txt`); the folder `lean/` (a formal proof of Theorem 1.1 for q >= 7) and Section 8 of the paper (with another proof of part (2)) are new; the lower bound for the jump of the magnetisation for q >= 18 is 0.258 in place of 0.147 (w = 1.63 in place of 1.55 for q >= 25 in the closed formula, checked by both programs). Certificates for q >= 7 unchanged. Version 1: 23 December 2026.

Correction, 23 December 2026, 22:15: `lean/lakefile.toml` now lists all 60 modules. Before, it listed 6, and `lake build` stopped with the message "unknown module prefix". `sh build.sh`, which was used for the results in this folder, does not use that list. No Lean file, program or statement was changed.
