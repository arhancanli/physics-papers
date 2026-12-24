# Internal ideal-MHD stability of explicit toroidal equilibria

| file | content |
|---|---|
| `toroidal-plasma-stability.pdf`, `toroidal-plasma-stability.tex`, `figure.pdf` | the paper (version 1), its source and its figure |
| `programs/` | two certificate programs, tests, a control that must be refused, and `verify.sh` |
| `logs/` | output of these programs from our run |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. The proofs, the programs and the text were made by AI systems; no human specialist has checked them.

## What the paper proves

In ideal magnetohydrodynamics (MHD) an equilibrium is linearly stable if the potential energy of every small displacement is non-negative.

1. A sufficient condition for this, for toroidal equilibria with or without symmetry. It contains no mode number.
2. For three explicit axisymmetric equilibria with pressure and with a current on the magnetic axis the condition holds, so they are linearly stable
   in ideal MHD with a fixed boundary, against all displacements at once. Aspect ratios 3.07, 3.14, 1.61; beta 2.95, 2.21, 3.51 per cent; safety factor 1.50 to 2.12, 2.08 to 3.09, 1.97 to 3.85.
   The same holds for every stronger toroidal field and for every smaller boundary on a magnetic surface.
3. All axisymmetric equilibria close enough to these (in C^3) are stable in the same sense. The size of the neighbourhood is not computed.

## Limits

- Ideal MHD, linearised, FIXED boundary: a perfectly conducting wall lies on the plasma. A free boundary (external kinks, vertical displacement) is not treated; earlier
  numerical work finds closely related equilibria highly unstable without the wall.
- Special profiles: the toroidal current density does not fall off towards the edge, the pressure is linear in the poloidal flux (Solov'ev equilibria). Real tokamaks have a peaked current.
- The three equilibria are mathematical examples, not a machine. Nothing is shown about resistivity, tearing modes, kinetic effects, turbulence, large disturbances, or pressure limits of real machines.
- That such plasmas are stable with a wall on the plasma was indicated by numerical work of the 1970s (W. Kerner). What we add is a proof for explicit cases. We claim no
  priority for the sufficient condition: three older papers on such criteria (1971, 1973) were available to us only as abstracts, and the paper says what therefore cannot be excluded.

## How to run the programs (this does not verify the proofs)

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    sh programs/verify.sh python3 out    # about 5 minutes, about 100 MB
    sh programs/verify.sh python3 out all   # with the floating-point comparisons, about 40 minutes more

Python 3.10 or newer with `numpy` and `python-flint`; with `all` also `scipy`; `figure.py` needs `matplotlib`. The certificates `cert1.py` and `cert2.py` prove one inequality
(Proposition 4.4 of the paper). Everything else in the proof is on paper. The last line of a good run is `ALL PROGRAMS GAVE THE EXPECTED RESULT`; the two control
runs are expected to be refused. In the programs the constants alpha, k, N of the paper are called `al`, `k2`, `A`. The paper was compiled with `tectonic toroidal-plasma-stability.tex`.
