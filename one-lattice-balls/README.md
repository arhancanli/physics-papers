# Low-temperature states of an isotropic finite-range pair force in three dimensions: one fcc lattice on balls of radius exp(c/T), with long-range order left open

Paper: `one-lattice-balls.pdf` (source `one-lattice-balls.tex`), Arhan Canli, 31 December 2026.

**The question.** Why do identical particles that act on each other through a simple force arrange themselves in a crystal, not only at temperature zero but also when they are warm?

**What this paper does not show.** Long-range order (broken translation or rotation symmetry) at a fixed temperature T > 0 is not proved here. So the paper does not prove that a solid phase exists. The theorem says that typical balls of radius up to exp(c/T) carry one lattice; the lattices seen in distant balls may have nothing to do with each other.

**Stronger statements by others came earlier, for other forces.** For pair forces of finite range that depend only on the distance and are infinite at some distances, long-range order in three dimensions at T > 0 is stated in public texts that we have not checked:
- SauersML, 18 December 2026: page `research/a-radial-force-gives-lattice-periodic-gibbs-states.md` in https://github.com/SauersML/group-approximation
- X. Sun, 27 December 2026: "A first-order gas-crystal transition for a radial pair potential in three dimensions", doi 10.5281/zenodo.25692425. It also classifies the translation-invariant and the lattice-periodic Gibbs states.

Lattice order on growing balls in dimensions 2, 8 and 24 is stated by S. Vaseghi (30 November 2026, doi 10.5281/zenodo.24694499), and close analogues of parts of our theorem for Lennard-Jones type forces in the plane by X. Sun and R. Hu (30 December 2026, doi 10.5281/zenodo.25780987). Section 1.5 of the paper compares.

**The result.** Take identical classical point particles in space with a pair force that is designed for the proof: isotropic, bounded, smooth and of finite range. At low temperature T, for chemical potentials in (-6, -5], every tempered translation-invariant Gibbs state has these properties:
1. The density of defects lies between exp(-C/T) and exp(-c/T).
2. With probability at least 1 - C R^3 exp(-c eta^2/T), all particles in a ball of radius R are within distance eta of one rotated and shifted fcc lattice, and each lattice site in the ball is occupied exactly once. This says something up to R = exp(c' eta^2/T). The rotation and the shift may depend on the ball.
3. On these balls the mean square distance to that lattice is at most C T, uniformly in R.
4. Lattice constant, particle density and pressure are those of a crystal without defects, up to exp(-c/T).

**What the paper offers** is an independent argument for a bounded force: exact log-concavity of the weight around pinned sites; a bound that says that a site at distance d from the nearest defect changes the free energy by at most a constant times (1+d)^(-3); and a count of the ways to fill the space between defects, paid by elastic energy.

**Limits.**
- The theorem is no evidence for long-range order: it describes balls without defects, and at fixed T larger balls contain defects.
- The force is designed. Hard spheres, Lennard-Jones forces and real solids are not covered.
- The constants, also the temperature below which the theorem holds, are not computed.
- The search for earlier work was limited; HAL was not searched.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. Nothing is verified in a proof assistant. The proofs are on paper; the places that deserve most attention are Lemmas 3.4, 5.2, 5.5 and 6.1.

## How to run the programs (this does not verify the proofs, which are in the paper)

    bash programs/verify.sh python3 OUTFOLDER

Less than half a minute, at most two threads, below 280 MB; Python 3.9 or later with numpy is needed. The last line must be `RESULT ALL PASSED`. On some machines numpy prints floating point warnings from its routine for determinants; they are kept in `OUTFOLDER/program_one.err`, and the numbers are compared with the paper and, for the smallest box, with the second program.

| file in `programs` | content |
|---|---|
| `program_one.py` | floating point: free energy of harmonic crystals with pinned sites (table in Section 9), two placements of a twisted crystal, stackings of close-packed layers |
| `program_two.py` | written separately, exact fractions for the finite facts, and a second computation of the constant f and of the smallest box |
| `check_paper.py` | compares the outputs with the numbers in the paper |
| `verify.sh` | runs everything, with one control that must fail |
| `logs` | outputs of a complete run |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
