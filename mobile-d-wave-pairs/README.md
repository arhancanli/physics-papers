# Mobile d-wave pairs of holes in an Ising antiferromagnet with second-neighbour hopping and Coulomb repulsion: a proof for up to four holes at strong exchange

Paper: `mobile-d-wave-pairs.pdf` (source `mobile-d-wave-pairs.tex`), 30 December 2026.

**The question.** In an antiferromagnet with a repulsion V/r between holes, pairs of holes can exist without clumping (folder `separate-hole-pairs` of this collection), but those pairs hardly move and are not d-wave pairs. What changes with a hopping t' to second neighbours?

**The result.** For the t-t'-J_z model on the square lattice (only the z parts of neighbouring spins are coupled), t' > 0 (the sign used for electron-doped copper oxides), J_z >= 9t, 0.035 <= t'/J_z <= 0.05, V/J_z in a window between 0.28 and 0.35, all spin states and even sides L >= 486 of the torus:
- two holes bind, with at least 0.231 J_z/9;
- at total momentum zero the lowest pair is unique and has d_{x2-y2} symmetry; the next level lies at least 0.231 J_z/9 higher;
- the pair moves: its energy rises by at least 0.23 J_z/9 for all momenta with |cos(k_1/2) cos(k_2/2)| <= 0.4, and all minima of the band have |k| <= 0.92;
- the energy of four holes is that of two pairs up to C/L; in the ground state the two pairs leave each other as L grows. So there is no bound cluster of four.
- At ten points of the region momentum zero is the only minimum, and the mass of the pair is enclosed: for example at most 1.68/t at J_z = 9.9t, t' = 0.458t (a free electron with hopping t has 0.5/t).

A second part treats a designed repulsion that forbids all distances between 1 and r_0: there any fixed number of pairs is exactly a gas of hard-core bosons and gathers in the d-wave state of momentum zero as the lattice grows.

**What it does not say.**
- It is far from the copper oxides: there J/t is about 0.3 to 0.4, a factor 22 to 30 below the range of the theorem, and the exchange is isotropic (Heisenberg, not Ising).
- Two to four holes, or a fixed number of pairs in a growing lattice: no density of holes, no long-range order, no superconductivity.
- For t' < 0, the sign used for hole-doped copper oxides, nothing is proved; in our numerical calculations at |t'|/J_z = 0.06 and 0.09 the window is empty for J_z = 3t and empty or about 0.01 J_z wide for J_z = 5t (for J_z = 9t there is one).
- That the minimum of the band is exactly at momentum zero is proved only at the ten points, not in the whole region.
- The pair is light because t' is put in, as a fixed part of J_z.

**Earlier work.** That t' > 0 favours a d-wave pair is due to R. M. Fye (1997) and R. M. Fye, G. B. Martins, E. Dagotto (Phys. Rev. B 69, 224507, 2004). K. Slagle (SciPost Phys. 7, 046, 2019) obtained a d-wave superconductor in the t'-J_z-V model at weak attraction by BCS theory. That holes clump at strong isotropic exchange without a repulsion was proved by Q. Qian and by JD AI Research Labs (both 23 December 2026) and by D. Goel (24 December 2026). Much stronger theorems on order of pairs exist for other, designed models: D. Goel (26 December 2026) and K. Misaki (19 and 29 December 2026); see Section 1.3 of the paper. We found no earlier proof that holes bind in pairs with t' and that the pairs do not cluster (searches of 30 December 2026).

**How it is proved.** (1) By hand: every hop is bounded by costs at its two ends. The diagonal hops do not touch the spins, and the squares that this bound throws away pay for the hops that the fermionic signs frustrate. This leaves a function B of the configuration that is a sum over clusters. (2) By computer: B > 0 for all clusters of up to four holes with all spins around them, at 36 corner points, by two separately written programs; concavity fills the region. (3) By hand, with a few numbers: a cut at a ring around each pair, and cuts in the distance of the pairs.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. The programs use double precision, not interval arithmetic. The minima, the bounds for the band and the ten points come from two separately written programs each; the closing arithmetic (`conditions.py`) is one program. Nothing is verified in a proof assistant.

## How to run the programs (this does not verify the parts proved by hand)

    bash programs/verify.sh python3 c++ OUTFOLDER        # the cell of parameters with the smallest margins, both programs, 3 controls: about a quarter of an hour
    bash programs/rebuild_all.sh python3 c++ OUTFOLDER   # everything: about one hour; writes 90 MB of tables to OUTFOLDER/v

One thread, below 300 MB, numpy and scipy needed. The last line must be `RESULT ALL PASSED`. The comparison functions (tables phi, Phi_3, Phi_4 for 36 corners) are made again by these scripts; they are not in this folder because of their size, and the proof does not depend on how they are found.

| file in `programs` | content |
|---|---|
| `labels_a.cpp`, `labels_b.cpp`, `compare_tables.py` | two programs for the minimum over all labels (Section 4.1), comparison of their tables |
| `corners.py`, `pair_function.py`, `make_phi.cpp` | corner points, comparison functions |
| `check_a.cpp`, `check_b.cpp` | two programs for the minima of B over all clusters |
| `trial_make.py`, `trial_states.txt` | trial states with two holes, integer coefficients and exact sums |
| `conditions.py` | sums of the trial states by a second method, weight of the d-wave type, Table 1, conditions (C1) to (C4) with Lemma 5.2 |
| `ring.cpp` | test of Lemma 5.1 for m = 5 to 20 |
| `band_a.py`, `band_b.cpp`, `band_check.py` | two programs for the bound e(c) of Section 6.1 |
| `pair_point.py`, `pair_point_b.py`, `compare_points.py` | two programs for Theorem 2 (mass, minimum of the band at momentum zero), comparison |
| `test_operator.py`, `controls.py`, `two_bosons.py` | tests and controls, not part of the proof |
| `energies.cpp`, `window_table.py` | numerical energies on selected configurations: basis for the trial states and controls; windows in V for both signs of t' (not proved) |
| `steps.sh`, `verify.sh`, `rebuild_all.sh` | the runs |
| `logs` | outputs of a complete run of `rebuild_all.sh` (30 December 2026, 49 minutes) and of `verify.sh`; `conditions.py`, `pair_point.py` and `pair_point_b.py` were corrected after the complete run, and `conditions_a.log`, `conditions_b.log`, `pair_points_a.log`, `pair_points_b.log`, `compare_points.log` come from a later run of these programs alone, with the same tables; `scan_both_signs.log` and `window_both_signs.log`: the numerical scan |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
