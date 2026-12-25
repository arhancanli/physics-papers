# The size of regions in which the vacuum of a free field violates the CHSH inequality

Paper: `chsh-region-size.pdf` (source `chsh-region-size.tex`), 25 December 2026.

**Result.** Real free scalar field, any mass m >= 0, space dimension d >= 2. There is a constant R_* that depends only on d such that two double cones of radius R >= R_* r at distance r violate the CHSH inequality in the vacuum, for every distance r and every mass, with an excess of at least c exp(-K m r). For two wedges the same lower bound for the excess holds in every dimension d >= 1 (m > 0 if d = 1).

**What was known before, by others.**
- Summers and Werner (1985-1988): maximal violation for touching regions; the excess is at most 2 exp(-m r).
- Chen (19 December 2026): a better upper bound for wedges; maximal violation for regions whose points, but not whose causal completions, are far apart.
- Kuprel (public 23 December 2026, with a Lean proof): for d = 3 and m > 0 a violation for two wedges at every distance and for two double cones that are large enough. The existence of a violation at every distance is therefore Kuprel's result and not a result of this paper. The size of the violation and of the regions was left open there; that is the subject here.
- Turturean (22 October 2026): for d = 3 and m > 0 no violation if the radius is below a fixed multiple of the distance.
- Z. He (3 December 2026; the record was deleted later, we know only the abstract): for d = 3 and two fixed double cones the largest CHSH value is continuous as the mass goes to 0, so Turturean's statement holds for m = 0 too.

Together with Turturean's theorem: for d = 3 and every m >= 0 the smallest radius that allows a violation lies between two fixed multiples of the distance, and these do not depend on the mass.

**Limits.** Free field only. The constants are not computed. The violation that is constructed here is far too small to be measured (at one Compton wavelength our example for d = 1 has an excess of 1.3e-66). No signalling, no experiment.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing here is verified in a proof assistant.

## How to run the programs (this does not verify the proofs)

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # compares the stored logs with the numbers in the paper (a second)
    sh programs/verify.sh python3          # runs everything again (some minutes, one thread)

The last line must be `RESULT ALL PASSED`. Two controls must fail inside the script: a wrong constant in `formulas.py` and a changed digit in `check.py`. If one of them passes, the script reports an error.

| file | content |
|---|---|
| `programs/modes_a.py` | CHSH value of explicit modes for two wedges, d = 1: Bessel functions, characteristic functions |
| `programs/modes_b.py` | the same values, written separately: sums over the rapidity, generating function |
| `programs/chain.py` | lattice check: ring of 3000 coupled oscillators, no continuum formula (uses the probability routine of `modes_b.py`) |
| `programs/formulas.py` | tests of single formulas of Sections 4 to 6 at sample points |
| `programs/check.py`, `programs/verify.sh` | comparison and controls |
| `programs/logs` | stored outputs |

All numbers are floating point numbers with many digits. They are tests and examples; the proofs in the paper do not use them.

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
