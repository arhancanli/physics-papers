# Pair long-range order in a half-filled repulsive Hubbard model on a non-bipartite lattice: programs and formal proof

| folder or file | content |
|---|---|
| `main.tex`, `main.pdf` | the paper |
| `certificate/` | the two programs of the computer-assisted statement about one block (Proposition 3.2, Section 10.2, Table 1), with reference logs |
| `numbers/` | floating-point numbers quoted in the paper; not used in any proof |
| `lean/` | formal proof in Lean 4 of Gaussian domination in discrete time (Theorem 4.1) and in continuous time at positive temperature (inequality (5.4)), both without the projection. Theorem 5.1 for the model itself, with exactly half filling, is proved in the folder `explicit-pair-order/lean` |
| `SHA256SUMS` | checksums of all files |

Version 1.3, 23 December 2026: a hypothesis on k that the model fulfils is stated at the end of Section 5, and the paragraph on the formal verification is updated. The theorems, the proofs and the programs have not changed.

Check the copy: `shasum -a 256 -c SHA256SUMS` (or `sha256sum -c SHA256SUMS`).
Compile the paper: `pdflatex main.tex` three times, or `tectonic main.tex`.

The programs of the tests in Appendix B other than the ring of four sites are not included. No proof depends on them.
