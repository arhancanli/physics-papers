# The dimer ground state of the Shastry-Sutherland model: a computer-assisted proof up to J'/J = 0.6335

| file | content |
|---|---|
| `shastry-sutherland-dimer.pdf`, `shastry-sutherland-dimer.tex` | the paper and its source |
| `certificates/` | the certificates for 0.6335 (16 sites) and 0.605 (12 sites) |
| `controls/` | wrong certificates that the programs must refuse |
| `programs/` | the programs, their reference output, and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

The Shastry-Sutherland model is the spin-1/2 Heisenberg antiferromagnet with coupling J on orthogonal dimers and J' on the edges of the
square lattice. On every torus with even sides of length at least 4 and for 0 <= J'/J <= 0.6335, the product of dimer singlets is the
unique ground state. For J'/J < 0.6335 the gap above it is at least J (1 - (J'/J)/0.6335), whatever the volume. The same bound holds for the
infinite system in the Hilbert space built on the dimer state. This is not the largest value known: certificates for
0.652235 (13 December 2026) and 0.6522791 (15 December 2026) had been posted before version 1 of this paper, which missed them
(https://github.com/lefttosolve2/open-math-agents/pull/278318 and /296541; not refereed, not checked by us). The best value in a journal
that we found is 0.5914 (Loew and Mueller-Hartmann, 2001).

## Limits

- Nothing is proved for J'/J > 0.6335. Numerically the dimer phase ends near 0.675. The number 0.6335 has no physical meaning.
- Nothing is said about the plaquette phase or about any transition.
- The bound proves that there is a gap; it is not an estimate of the gap. It is for J' >= 0 only (the paper gives J + J' for -J < J' <= 0).
- The theorem is about the model, not about a material. The interval contains the ratio 0.603 of one published fit for SrCu2(BO3)2 and
  ends just below the often quoted 0.635. Interlayer and Dzyaloshinskii-Moriya couplings are not included.
- The proof is computer-assisted. The programs check a finite certificate; that it implies the theorem is proved in the text, and this
  part has to be read.
- Semidefinite methods and terms that cancel in the sum over the lattice were used before, also for this model; see Section 1.3 of the paper.
- No human specialist has reviewed the proof or the programs.

## How to verify

Python 3.12 or newer and a C++17 compiler. In this folder:

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 2           # about three minutes; last line: ALL VERIFIED

The second argument is the number of parts that run at the same time. Each part needs less than 1 GB of memory. The paper compiles with
`tectonic shastry-sutherland-dimer.tex` or any recent LaTeX.

## Author, licence, use of AI

Arhan Canli, 23 December 2026. Paper, programs and certificates: CC BY 4.0, see `LICENSE`. Link: https://github.com/arhancanli/physics-papers

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
