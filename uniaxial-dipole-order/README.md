# Long-range order of uniaxial dipoles in infinite body-centred crystals

Author: Arhan Canli. Version 1, December 2026. Programs and paper: https://github.com/arhancanli/physics-papers/tree/main/uniaxial-dipole-order

The proofs, the programs and the text were made by AI systems; no human specialist has checked them.

## In plain words

Two small magnets (or electric dipoles) attract each other when one stands above the other and repel each other when they stand side by side. The paper asks whether this force alone can line up all dipoles of a very large crystal. It takes a simplified model: every dipole can only point up or down along a fixed axis, and any two dipoles interact through the full dipole-dipole force, over all distances, with nothing else added. For body-centred tetragonal crystals (c/a at most 1.6; the body-centred and face-centred cubic lattice are included) and for crystals with the arrangement of the magnetic ions in dysprosium ethyl sulphate (c/a at most 1.42) it proves:

1. at low temperature the infinite crystal has two states of opposite polarisation, selected by the dipoles far away;
2. the free energy per dipole of a needle with free surfaces, in the limit in which first the length and then the thickness tends to infinity, has a corner at zero field: the polarisation jumps when the field passes zero;
3. the same holds for the simple cubic lattice if a sufficiently strong exchange coupling inside the layers is added. For the first two families the order survives a small transverse field: the mean polarisation stays at least one half in every sample that is periodic along the axis and surrounded by columns of fixed dipoles (without explicit constants).

The temperatures below which this is proved (unit p^2/a^3, p = dipole moment):

| crystal | proved below | transition (simulation or experiment, by others) |
|---|---|---|
| body-centred cubic | 0.32 | 5.8 |
| face-centred cubic (a = nearest distance) | 0.09 | 4.0 |
| dysprosium ethyl sulphate | 0.17 (1.1 mK) | 19 (127 mK) |

## Limits

- The temperatures are far too low: 18, 44 and 110 times below the transition.
- The dipoles are classical and cannot turn. Dipoles that can point in every direction are open.
- The sample is a long needle or is periodic along the axis. The two states of item 1 are obtained with fixed columns outside; for needles with free surfaces the corner of item 2 is proved. For a sphere one expects domains; this is not proved.
- LiHoF4 is NOT covered: its ions have no mirror plane perpendicular to the axis, only a glide plane.
- Dysprosium ethyl sulphate is covered as an Ising model with measured constants; its weak exchange coupling, the nuclear moments and the protons are neglected.
- Nothing is proved near the transition, and nothing about real ferroelectrics.
- Section 7 of the paper of Froehlich and Spencer (1981) could not be consulted. Nothing here depends on it.

## Files

| file | content |
|---|---|
| `uniaxial-dipole-order.pdf`, `.tex` | the paper and its source |
| `programs/cert_a.py` | certified constants e_0 and T_0: Bessel series, remainder in real space, ball arithmetic |
| `programs/cert_b.py` | the same constants, written separately with Ewald sums |
| `programs/small_tests.py` | tests in floating point (exact sums over small systems); not part of the proof |
| `programs/check_paper.py`, `programs/verify.sh` | comparison of the output with the numbers printed in the paper |
| `programs/logs/` | reference output |
| `programs/requirements.txt` | numpy, python-flint |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files |

## How to run the programs (this does not verify the proofs)

    shasum -a 256 -c SHA256SUMS            # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # a second: compares the reference output with the paper
    sh programs/verify.sh python3          # a few minutes, about 100 MB: runs everything again

The last line should be `ALL NUMBERS AGREE`. The programs compute the constants of Section 7, among them the condition e_0 > 0 on which all theorems rest. Both programs also contain controls: lattices and constants that must be rejected. The proofs themselves are on paper. The PDF was made with `tectonic uniaxial-dipole-order.tex`.
