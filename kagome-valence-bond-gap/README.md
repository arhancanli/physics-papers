# A uniform spectral gap for valence-bond states on the kagome lattice with a fixed bond pattern

Author: Arhan Canli. Version 1, December 2026.

| file | content |
|---|---|
| `kagome-valence-bond-gap.pdf`, `kagome-valence-bond-gap.tex` | the paper and its source |
| `programs/count_one.cpp`, `programs/count_two.cpp` | two separately written counts of self-avoiding walks and loops |
| `programs/conditions_exact.py`, `programs/conditions_interval.py` | the four numerical conditions of the proof, in rational and in interval arithmetic |
| `programs/small_overlap_exact.py`, `programs/small_overlap_numeric.py` | the explicit constants for small overlaps (rational), and a floating-point test |
| `programs/kagome_pattern.py`, `programs/lemma_tests.py`, `programs/column_test.py`, `programs/regions.py` | tests of the pattern and of the lemmas |
| `programs/correlation_tests.py`, `programs/cylinder_correlations.py` | spin correlations, two separately written programs |
| `programs/check_paper.py`, `programs/verify.sh` | comparison of the results with the paper, with a control |
| `programs/logs/` | reference outputs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

## In plain words

Two neighbouring electrons in a magnet can form a singlet, a pair whose magnetic moments cancel. In 1973 Anderson proposed that in some magnets the electrons are in a superposition of very many ways to pair up. The paper takes such sums of pairings on the kagome lattice, a net of triangles that share corners, but only with some of the bonds. It writes down a Hamiltonian that has these sums as its states of lowest energy, and proves that the energy gap above them does not close when the system becomes infinitely large.

## What the paper proves

The model: one spin 1/2 on every site of the kagome lattice. The up triangles are coloured with three colours a, b, c. Singlets are allowed on all bonds of the a- and b-triangles and, in each down triangle, on the two bonds at the site of the c-triangle. The pattern repeats after nine sites (sqrt3 x sqrt3). The Hamiltonian is invariant under all spin rotations and of finite range; each term is a projection on up to 36 spins.

1. There is a gap that does not depend on the size. On large tori of M1 x M2 unit cells (M1, M2 multiples of 3, M1 M2 even) there are exactly four ground states, the equal-weight sums of the allowed coverings in one topological class. The proof covers all models of this type in which the two states of an edge overlap by tau <= 1/2; the pattern has tau = 1/2.
2. For tau <= 1/9 the gap has an explicit lower bound: 0.030 for tau <= 1/9, 0.557 for tau <= 1/16, 0.903 for tau <= 1/64.
3. At tau = 1/2 the spin correlations obey |<S_i.S_j>| <= (81/8) (8/9)^d, where the down triangles are the edges of a honeycomb lattice and d >= 1 is the smallest distance between an end of the one and an end of the other.
4. A path of such Hamiltonians, all with a gap, leads to a model whose terms commute and whose ground states are toric-code states up to one layer of local gates. The four ground states cannot be distinguished by local operators, up to errors smaller than any power of the size.

## Limits

- The bond pattern is put into the Hamiltonian by hand. The Hamiltonian has the translations of the sqrt3 x sqrt3 lattice only, not all translations of the kagome lattice.
- The sum over all nearest-neighbour coverings of the kagome lattice (tau = 1) is not covered. Its gap is open.
- Nothing is said about the Heisenberg model or about a material such as herbertsmithite.
- The constant for tau = 1/2 is not explicit. The value 1/2 is not a natural threshold.
- For very small tau a gap follows already from Schuch, Perez-Garcia and Cirac (arXiv:1010.3732, 2011), and with it the existence of some patterned models on the kagome lattice, with several hundred sites per cell. New here, as far as our searches show, is the range tau <= 1/2, which allows nine sites per cell.
- The quasi-particles of the state were not computed.
- The proofs are on paper. They use two finite computations in exact arithmetic (the four conditions and the explicit constants); all other programs are floating-point tests.
- The search for earlier work was limited. No human specialist has reviewed the proofs.

## How to verify

    shasum -a 256 -c SHA256SUMS            # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # a second: reference logs against the paper
    sh programs/verify.sh python3          # a few minutes, below 400 MB, needs a C++ compiler: runs everything again; last line: ALL VERIFIED

The paper was compiled with tectonic (`tectonic kagome-valence-bond-gap.tex`).

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
