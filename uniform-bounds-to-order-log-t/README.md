# Uniform bounds up to order |log T| for the renormalised perturbation series of a three-dimensional Fermi gas with spherical Fermi surface

Paper: `uniform-bounds-to-order-log-T.pdf` (source `uniform-bounds-to-order-log-T.tex`), 30 December 2026.

**The question.** Electrons in three dimensions attract or repel each other weakly (coupling g) at temperature T. One expands their self-energy in powers of g. The number of graphs grows like a factorial, and each graph can contain powers of log T. Up to which order are the terms under control at temperatures of the form T = exp(-K/|g|), as in the BCS formula, but with a very small K?

**The answer.** At least up to the order |log T|. Let J = |log T|. For n >= 2 the coefficient of order n of the two-point vertex function, with its first and second derivatives in momentum and frequency, is at most C J^2 (C(J+n))^(n-2), where C does not depend on n and T: the factorial and the logarithms do not multiply. So for |g| |log T| <= K the partial sums up to order |log T| satisfy uniform bounds, and the last terms are smaller than any prescribed power of T if K is small.

**What it does not say.**
- **Convergence of the series is not shown, and no Fermi liquid is proved.** A partial sum is not a state. That the exact theory is analytic for |g| |log T| <= K is open; it is the main difficulty.
- The constants are not computed, and they are bad: K is far below the constant of the BCS formula.
- One corollary (2.5) is about the exact functions. It is **conditional on two recent records of others** (Y. Chen, Y. Ma, see below), which nobody here has verified.
- The model has a cutoff and a local interaction; it is not a metal with Coulomb forces.

**Also shown.** If the exact vertex function and its first two derivatives are analytic in a disc |g| < r, r at most of the order 1/|log T|, and bounded there by a fixed power of 1/T, then they are bounded uniformly in T in a disc smaller by a constant factor. That they are analytic there is not shown. The argument (splitting the series at an order proportional to |log T|) is due to Y. Ma, 29 December 2026.

**Earlier work.** M. Salmhofer (1998) has better powers of the logarithm for each fixed order, with constants whose dependence on the order is not controlled. J. Feldman, M. Salmhofer and E. Trubowitz (1996) state the growth like n! at zero temperature. Yixiong Chen (24 December 2026, https://github.com/OpenRSI-Foundation/physics-commons/issues/6369) announced the exact theory for |g| < |log T|^(-a) with a large a, Yue Ma (29 December 2026, https://github.com/OpenRSI-Foundation/physics-commons/issues/13333) uniform second derivatives in a smaller disc. Some works could not be read (Feldman and Trubowitz 1990 and 1991; Benfatto and Gallavotti 1990; Salmhofer's book); so "new" in the paper means "as far as we could find". See Section 1.4.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing is verified in a proof assistant. The programs test the lemmas on finite cases and in floating point; the proofs are in the paper.

## How to run the programs

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 [OUTFOLDER]     # less than a minute, one thread, below 300 MB

The last line must be `RESULT ALL PASSED`. Tested with Python 3.12 and numpy 2.5 on macOS (arm64). The script waits while the computer is busy (`guard.py`).

| file in `programs` | content |
|---|---|
| `graphs_a.py` | random and all small graphs: clusters, exponents, lines across a cut, powers of the logarithm; control with insertions left in |
| `graphs_b.py` | separate program for the same statements and inequality (6.2); all pairings with 2 and 3 vertices against the recursion; control with a wrong rate |
| `geometry.py` | the gain from the curvature of the sphere, count of sectors; control on a circle |
| `sunset.py` | the graph of order two and its second derivatives, two methods; control in one dimension |
| `majorant.py` | the recursions (7.1), (7.2) |
| `figure.py`, `verify.sh`, `guard.py` | figure, script, test whether the computer is free |
| `logs` | outputs of the script |

In the controls one hypothesis is dropped and the statement must fail; the script fails if it does not.

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
