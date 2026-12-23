# Density correlations and excitation gaps of lattice bosons with on-site repulsion

| file | content |
|---|---|
| `lattice-boson-laws.pdf`, `lattice-boson-laws.tex` | the paper (version 2) and its source |
| `programs/` | two test programs, `verify_all.sh`, reference logs and a README of its own |
| `lean/` | the formal proofs in Lean 4, with a README and a licence (Apache 2.0) of its own |
| `LICENSE` | CC BY 4.0, for everything except `lean/` |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

The model is the Bose-Hubbard model on any finite connected graph: hopping amplitudes >= 0, arbitrary real site energies, on-site repulsion U_x between 0 and infinity. The state is the ground state with N particles, and E(N) is its energy.

1. Density correlations need coherence. For x different from y, |<n_x n_y> - <n_x><n_y>| <= <a_x* a_y>^2. On tori it follows that there is no density order without a condensate.
2. The neutral gap is at least the charge gap. Every excitation at fixed N costs at least E(N+1) + E(N-1) - 2E(N).
3. A form of item 1 for four sites: <a_x* a_x'* a_y a_y'> lies between the absolute value of a determinant and a permanent of the matrix <a_x* a_y>. Items 1 and 3 also hold for grand canonical states at positive temperature, on every finite graph, if every U_x is positive or infinite. For item 2 there is an inequality between canonical partition functions at positive temperature.
4. In one dimension, with hopping between neighbours and all data periodic with period q, the charge gap is at most 4 pi^2 t N / V^2 unless qN/V is an integer. So the density has plateaus only at multiples of 1/q, for every strength of the repulsion.
5. Small examples with exact numbers in which the laws fail: repulsion between neighbours, frustrated hopping, attraction (item 1), canonical states at positive temperature (item 1).

Checked in Lean 4, for finite U_x and ground states (temperature zero): the inequality of item 1; item 2, with the eigenvalues counted with multiplicity and with strict inequality; the four-site form of item 3; and one example with repulsion between neighbours in which item 1 fails. Hard cores (U_x = infinity), positive temperature and all corollaries, among them the statements on tori and in one dimension, are not part of the formal proof. All files were compiled again from the published sources and replayed with leanchecker; the theorems named here, with everything they use, were also accepted by nanoda, a proof checker written in Rust independently of Lean's kernel.

## Limits

- Neither law proves condensation or a gap in any system. Both compare two unknown quantities.
- Item 2 has no converse: there are systems with neutral gap t and charge gap 2t/V.
- "Incompressible implies gapped" is proved only if incompressible means a lower bound on the charge gaps of finite systems.
- Nothing is proved about plateaus of the density in two or three dimensions, about longer-ranged repulsion, magnetic fields, or fermions. For attraction we do not know whether item 2 can fail.
- The two-copy fold is due to K. Misaki and, for soft bosons, general graphs and thermal states, to I. D'Ambrosio. The lower bound on the density correlations of hard cores is Misaki's. The twist argument is that of Lieb, Schultz and Mattis; in item 4 only the step to the charge gap is added. We have not found the upper bound, the comparison of the gaps or item 4 in the literature, but our search was short.
- The proof has not been reviewed by a human specialist.

## How to verify

Python 3.10 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3             # less than a minute; last line: ALL VERIFIED

The theorems are proved on paper; the programs test them and check the examples. The Lean proof is independent of the programs; `lean/README.md` says how to compile it. The paper compiles with `tectonic lattice-boson-laws.tex` or any recent LaTeX.

## Author, licence, use of AI

Arhan Canli, version 2, 23 December 2026. Paper and programs: CC BY 4.0, see `LICENSE`; Lean files: Apache 2.0, see `lean/LICENSE`.

Version 2 (23 December 2026): the folder `lean`, Section 9 of the paper (what has been checked in Lean), a direct argument for U_x = 0 and one more example with repulsion between neighbours are new. The theorems, the other proofs, the constants and the programs have not changed.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
