# Gaussian scaling limits of the four-dimensional plane rotator, uniformly up to the critical point from below

Paper: `rotator-gaussian-limits.pdf` (source `rotator-gaussian-limits.tex`), version 2, 31 December 2026. New in version 2: proofs in Lean 4 of the lemmas on finite graphs (folder `lean`, Section 11 of the paper); no theorem was changed. Version 1: 31 December 2026.

**The question.** Is any interaction left when a lattice model of a scalar field in four dimensions is viewed from further and further away? If not, the model is called trivial: every scaling limit is a Gaussian field. For one component this was proved by Aizenman and Duminil-Copin (2021), at and near the critical point. This paper is about two components, for spins of fixed length: the plane rotator, also called the XY model.

**The result.** Take the plane rotator on the lattice Z^4 with nearest-neighbour coupling b at most b_c, the point at which the susceptibility becomes infinite. Let b_n be any sequence of couplings with b_n <= b_c, and let the scale L_n tend to infinity in any way. Then every scaling limit of the spin field is Gaussian. In particular b_n may tend to b_c from below together with the scale. The core is a bound on the probability that two independent random walks attached to the spin correlations in a box of size L meet; it tends to zero uniformly in b <= b_c.

**A second, smaller result (Section 9).** For the phi^4 model with two components, at or below its critical coupling, all but M of the scales L = 2^j have an error in Wick's rule below eps, with one M(eps) for all couplings. Where the exceptional scales lie is not known. For two, three and four components one ratio of the field-strength function that tends to 1 is enough for a Gaussian limit. This section extends a theorem of D'Ambrosio by the method of that preprint and relies on it; the expected case of positive field strength is D'Ambrosio's theorem, for three and four components as well.

**What it does not say.**
- The main theorems are about the rotator only. The limits of the phi^4 field with two components at varying temperature, and so its massive limits, stay open. So does triviality in four dimensions for three or more components at arbitrary coupling; the Higgs field has four.
- The critical point is approached from below only.
- The limits are Gaussian, but their covariance is not identified, and there is no rate.
- It is not shown that a limit has a mass. The paper gives a condition under which the covariance is not zero and decays exponentially. It is also not shown that the susceptibility in a box of size L grows like L^2 at b_c; this is expected.

**What is new and what is not.**
- For one fixed critical state, in this model and in the phi^4 model with two components, the Gaussian limit was proved by I. D'Ambrosio (preprint, Zenodo, 24 December 2026, doi 10.5281/zenodo.25617752), by a different argument. By its abstract that work does not cover limits in which the temperature approaches its critical value together with the scale. This is the case treated here, for the rotator.
- The scheme, intersections of walks and mixing over many scales, is that of M. Aizenman and H. Duminil-Copin (Annals of Mathematics 194, 2021).
- Mixing for the random currents of the XY model, with the aim of proving triviality at criticality in four dimensions, was announced by P. Lammers for joint work with P. Dario, T. Gunaratnam and R. Panis (Oberwolfach Reports 21, 2024, pages 3036 to 3037). We know no text with their proof.
- J. Fröhlich (1982) treated five and more dimensions, R. Bauerschmidt, D. Brydges and G. Slade (2014) every number of components at weak coupling. Loop representations for one and for two currents of the XY model and the reversal of paths used here are due to D. van Engelenburg and M. Lis. R. Christie published a Lean proof for one component in December 2026, with a bound on the number of scales at which the limit is not identified. That slow variation of the field strength leads to a Coulomb kernel and to Wick's rule for four points was found by Y. Shmalo (December 2026) for the three-dimensional Ising model.
- New are the uniformity in the temperature and the tool behind it: the sum of two currents that share an end, with a reflection inequality, shows that a single walk is not thin on small scales if it is not thin on the large scale.

We found no earlier proof of the result; where we searched is written in Section 1.3 of the paper. HAL and OpenAlex were not searched.

**Checked in Lean 4** (folder `lean`, begin with `lean/README.md`): most of the lemmas of Sections 3 to 5, on every finite graph with couplings >= 0. Among them are the bound of the defect in Wick's rule by the probability that two walks meet, for any number of points (Lemma 3.6), Ginibre's inequality, the counts of Sections 4 and 5, and the reflections in planes through vertices (Lemma 2.1).

**Not in Lean:** the theorems on scaling limits (Theorems 1 and 2) and Section 9; the mixing of one current (Proposition 4.2) as a whole; closed walks; the pairing bound for coinciding points; reflections in planes between vertices; the infrared bound; the choice of scales; infinite volume and all other limits. These rest on the proofs on paper.

**Status.** The proofs, on paper and in Lean, the programs and the text were made by AI systems. Lean checks the proofs of the lemmas named above; that its statements say the same as the paper was read by AI systems only. No human specialist has read the paper or the statements in Lean.

## How to run the programs (this does not verify the proofs)

    bash programs/verify.sh python3 OUTFOLDER

A few minutes, one thread, below 100 MB; only numpy is needed. The last line must be `RESULT ALL PASSED`.

| file in `programs` | content |
|---|---|
| `counts.py` | the counting statements (Lemmas 3.2, 3.7, 4.1, 5.1, the maps in the proof of Proposition 4.2, the loops in Section 6) in exact integers, over all orientations and matchings of 20000 random multigraphs; 9 false variants that must fail |
| `series.py` | Lemmas 3.2 and 5.2 as identities and inequalities of power series in the coupling, exact rational numbers; 4 false variants |
| `laws.py` | the main step of Proposition 4.2 for one current and for two currents with a common end, exact rational numbers; Lemmas 3.6, 3.7, 3.8 in floating point; false variants |
| `reflection.py` | the reflection inequality (Lemma 5.3) and Lemma 3.9 in floating point; 3 false variants |
| `verify.sh` | runs everything and checks the controls |
| `logs` | outputs of a complete run (31 December 2026) |

Licence: CC BY 4.0 (see `LICENSE`); the folder `lean` is under the Apache License 2.0 (see `lean/LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
