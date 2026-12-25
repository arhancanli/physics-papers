# An explicit spectral gap for valence-bond states of spins 1/2 on a decorated three-dimensional lattice

Author: Arhan Canli. Version 1, December 2026. Programs and paper: https://github.com/arhancanli/physics-papers/tree/main/three-dimensional-valence-bond-gap

The proofs, the programs and the text were made by AI systems; no human specialist has checked them.

## In plain words

Two neighbouring electrons in a magnet can form a singlet, a pair whose magnetic moments cancel. Some magnets may be in a superposition of all ways to pair up neighbours. The paper takes such sums of pairings on lattices in three dimensions: a net in which every vertex has three bonds, with a chain of l spins 1/2 on every bond. It writes down Hamiltonians that have these sums as their states of lowest energy, and proves that the energy gap above them stays open when the system becomes infinitely large.

## What the paper proves

1. For l >= 6 two Hamiltonians, invariant under all spin rotations and of finite range, have exactly eight ground states on a torus, and a gap with a lower bound that does not depend on the size (an even number of at least 6 cells in each direction):

| Hamiltonian | spins per term | l = 6 | l = 7 | l >= 8 |
|---|---|---|---|---|
| one term for each closed path with ten vertices of a certain kind | 20 l | 0.001 | 0.10 | 0.20 |
| one term for each box of 27 cells | 189 l | 0.08 | 0.65 | 0.85 |

2. If a two-level system is added to every chain, a path of such Hamiltonians, all with a gap, leads to the three-dimensional toric code, up to a product of commuting local unitaries.
3. For l >= 3 the eight states cannot be told apart by local measurements, up to exponentially small errors, and their correlations decay exponentially.

## Limits

- The Hamiltonians are made for these states. They are not exchange models such as the Heisenberg model, and not models of a material.
- One term acts on many spins: 140 or 1323 for l = 7, 120 or 1134 for l = 6.
- The lattice is decorated with long chains. The hyperkagome lattice (l = 1) and l = 2 are open. For l = 3, 4, 5 the gap is open.
- Positive temperature is not treated.
- A soluble model of spins 1/2 with the same symmetry and the same topological order can be written down at once. The content is that here the ground states are the sums of all valence-bond coverings.
- For very long chains a gap follows from earlier general results. The paper adds an explicit chain length and an explicit gap. No claim of priority is made.

## Files

| file | content |
|---|---|
| `three-dimensional-valence-bond-gap.pdf`, `.tex` | the paper and its source |
| `programs/angles_a.py`, `programs/angles_b.py` | the sum of the 26 angle bounds, two separately written programs |
| `programs/ring_order.txt` | the order in which rings are added to build a box |
| `programs/rings_a.py`, `programs/rings_b.py` | check of this list and the constants for the Hamiltonian with small terms |
| `programs/net_a.py`, `programs/net_b.py` | facts about the net, constants of the convergent expansion |
| `programs/small_tests.py` | exact angles for small trees and loop weights (a test, not part of the proof) |
| `programs/check_paper.py`, `programs/verify.sh` | comparison of the results with the paper, with a control |
| `programs/logs/` | reference outputs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## How to run the programs (this does not verify the proofs)

    shasum -a 256 -c SHA256SUMS            # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # a second: compares the reference logs with the paper
    sh programs/verify.sh python3          # about half a minute, up to 400 MB: runs everything again

The last line should be `ALL NUMBERS AGREE`. The programs check the finite computations that the proofs use. The proofs themselves are on paper. The PDF was made with `tectonic three-dimensional-valence-bond-gap.tex`.
