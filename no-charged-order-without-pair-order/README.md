# No charge-4e, triplet or d-wave order without on-site pair order in the attractive Hubbard model with equal spin populations

Paper: `no-charged-order-without-pair-order.pdf` (source `no-charged-order-without-pair-order.tex`), version 2, 31 December 2026. New in version 2: proofs in Lean 4 (folder `lean`, Section 7 of the paper); no theorem was changed. Version 1: 30 December 2026.

**The question.** Electrons that attract each other on each lattice site form pairs. Could such a system order in groups of four electrons (charge-4e superconductivity), or in triplet or d-wave pairs, while the simple on-site pairs do not order?

**The answer: no**, for the Hubbard model with on-site attraction on any lattice, at any filling and temperature, also with disorder, if
- up and down electrons have the same chemical potential (no field on the spins),
- no magnetic flux acts alike on both spins,
- at positive temperature the numbers of electrons fluctuate (grand canonical ensemble); with fixed numbers at positive temperature the bound for quartets can fail (Remark 5.2),
- electrons on different sites do not interact (hopping of on-site pairs with a favourable sign is allowed).

Let G(y,x) = <b*_y b_x> be the correlation of on-site pairs b_x = c_(x,down) c_(x,up).
- One electron: |<c*_y c_x>|^2 <= G(y,x).
- A pair on two sites x, x': |<c*_(y,up) c*_(y',down) c_(x',down) c_(x,up)>|^2 <= G(y,x) G(y',x').
- Quartets, k = 2 (and groups of k pairs): at most k^k/k! times the value for independent pairs.
- Every local operator that removes p up and q down electrons (also spin flips, also with extra density factors): correlations between two regions are at most a constant times the power (|p|+|q|)/2 of the largest G between them.

So long-range order of any charged local operator implies long-range order of on-site pairs. Order means here that the average of the two-point function over all pairs of sites does not tend to zero as the system grows, in a state without a source. The same holds for ground states with a fixed equal number of up and down electrons (in a degenerate level: for one of them, defined in the paper), and, in the language of spins, for the repulsive model at half filling on bipartite lattices in a field.

**Why.** Seen as a function of a pair field, the partition function of the model has zeros only on a line (known since September 2026: P. Sao; C. Rayudu, T. Misawa, A. Zhao, J. Takahashi). Therefore groups of pairs are bounded by single pairs, as C. M. Newman and F. Dunlop showed long ago for magnets. Spin reflection positivity (E. H. Lieb 1989; at positive temperature K. Kubo and T. Kishi 1990) reduces every other operator to on-site pairs.

**Earlier work.** For pairs of opposite spins of any shape Yue Ma proved on 29 December 2026 that they cannot order without on-site pairs (V/4 electrons of each spin on V sites, positive temperature, periodic cubic lattice; https://github.com/OpenRSI-Foundation/physics-commons/issues/13130). The bounds for quartets and for general local operators, other states and any graph are proved here. For the repulsive model at half filling and zero temperature see B. Fauseweh (arXiv:2612.34872) and X. Ma.

**What it does not say.**
- It does not prove that pairs order, and so not that the model is a superconductor.
- Nothing about the repulsive model away from half filling, about models with attraction between neighbours, or about a material.
- Waves of charge or of the third spin component, stiffness and currents are not covered.
- A single electron may decay with twice the length of the pairs.

**Each condition is needed.** In small systems with a field on the spins, a flux, a repulsion, or an attraction between neighbours the inequalities fail (Table 1 of the paper; programs below).

**Checked in Lean 4** (folder `lean`, begin with `lean/README.md`): Theorems 2.1 to 2.3, Corollaries 2.4 and 2.5, the inequalities (1.2) to (1.4) and (2.2), for every finite set of sites, at every positive temperature and for the ground states with fixed equal numbers of up and down electrons; also that these ground states exist. The electron operators are concrete matrices, and their anticommutation relations are proved. **Not in Lean:** Corollary 2.6 (repulsive model at half filling), the uniqueness of the ground state, that the factor two for single electrons cannot be lowered, the remarks, Table 1 and the figure.

**Status.** The proofs, on paper and in Lean, the programs and the text were made by AI systems. Lean checks the proofs; that its statements say the same as the paper was read by AI systems only. No human specialist has read the paper or the Lean statements. The programs test the theorems in floating point.

## How to run the programs

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 [OUTFOLDER]     # about one minute, one thread, below 300 MB

The last line must be `RESULT ALL PASSED`. Tested with Python 3.12, numpy 2.5.4, scipy 1.18.1, matplotlib 3.11.2 on macOS (arm64). The script waits while the computer is busy (`guard.py`).

| file in `programs` | content |
|---|---|
| `fock.py` | whole Fock space, 3 and 4 sites, any temperature, random complex hopping, disorder, imaginary times; controls with one condition dropped |
| `fields.py` | separate method without Fock space: sum over all Ising fields of a space-time lattice, free electrons in each field; control with a flux |
| `ground.py` | ground states with fixed numbers, 5 to 12 sites; control with attraction between neighbours; data of the figure |
| `figure.py`, `verify.sh`, `guard.py` | figure, script, test whether the computer is free |
| `logs` | outputs of the script |

The controls must violate the inequalities; the script fails if they do not.

Licence: CC BY 4.0 (see `LICENSE`); the folder `lean` is under the Apache License 2.0 (see `lean/LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
