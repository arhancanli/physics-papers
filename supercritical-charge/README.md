# Certified critical charges of an extended nucleus and the resonance beyond them

| file | content |
|---|---|
| `critical-charge-and-resonance.pdf`, `critical-charge-and-resonance.tex`, `level-and-pole.pdf` | the note, its source and its figure (compiled with tectonic; any recent LaTeX should do) |
| `programs/` | both programs, the controls and `verify_all.sh` |
| `programs/reference_logs/` | logs and box lists of a complete run |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The lowest level of an electron in the field of a nucleus sinks as the charge Z grows. At the critical charge it reaches the energy -mc^2.
Beyond it the level continues as a resonance with a finite lifetime. The note gives proofs with error bounds for one electron and a uniformly charged ball.

## Results (digits of the model, not of nature)

| radius of the ball | critical charge 1s1/2 | critical charge 2p1/2 |
|---|---|---|
| 1.2 (2.5 Z)^(1/3) fm | 169.70646057 +- 0.00001 | 182.62684647 +- 0.00001 |
| 9 fm | 169.68359565 +- 0.00001 | 182.15349379 +- 0.00001 |

- For every Z from the critical charge up to 181 (1s1/2) and 189 (2p1/2) there is a resonance pole in the radial channel. Its width lies between explicit constants times the tunnelling exponential.
- Bounds for the critical charge of any spherical charge density between two radii, and the index of the filled negative-energy sea (0, 2, 4).

## Limits

- **The digits belong to the model.** A change of the radius by 0.01 fm shifts the critical charges by 0.013 to 0.020.
- One electron in a fixed external field: no other electrons, no vacuum polarisation, no self-energy.
- Nothing is claimed about pair creation in time or about collisions of real nuclei.
- The critical charges, also those behind the bounds for any spherical density, are checked by two programs. The resonance for every Z is checked by two programs except just above the critical charge, where only program 1 covers the range:
  1s1/2 below Z = 169.74 (first radius) and 169.72 (9 fm), 2p1/2 below 182.66 and 182.19.
- For the resonance the two programs share the constants, the model, the power series of the inner solution and the library Arb. For the critical charges they share the constants and the model only.
- The statement on the resonance concerns one radial channel. It does not exclude other poles.
- The method and the critical charges are known. For another charge distribution, a thin charged shell of radius hbar/(32 m_e c), Q. Du published a certified interval of width 10^-27 for the critical coupling on 13 December 2026 (https://github.com/OpenRSI-Foundation/physics-commons/issues/674), before version 1. For the ball and for the resonance we found no earlier interval-certified enclosure in a limited search. The older original papers were not read.
- The proofs depend on the programs and on the libraries python-flint (Arb) and mpmath. No proof assistant was used.
- No human specialist has reviewed this work.

## How to verify

Python 3.12 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS             # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3

The run consists of about 90 small parts, takes about 35 minutes on one core of a laptop and needs less than 0.5 GB. It can be stopped and started again: parts that are finished are skipped, and a part that is stopped from outside is repeated.
Its last line must read `VERIFY RESULT: all parts passed and all controls were refused`. The new logs are in `programs/logs/`; compare them with `programs/reference_logs/`.

| program | content |
|---|---|
| `p1_zcr.py`, `core1.py` | program 1, critical charges: power series and Bessel functions of imaginary order (Arb) |
| `p2_zcr.py` | program 2, critical charges: Riccati equations with validated Taylor steps (mpmath intervals), no special functions |
| `p1_res.py`, `core2.py`, `newton1.py` | program 1, resonance for every Z: connection formula, uniform phase, Rouche |
| `p2_all.py` | program 2, resonance for every Z: transport from infinity, flux identity, interval Newton |
| `p2_pole.py` | program 2, single poles with 1000 bits |
| `p1_stirling_test.py` | test of the remainder bound of ln Gamma at extreme arguments, for both branches of program 1, with a control |
| `glue.py`, `controls.py` | the boxes cover the ranges without gaps; inputs that must be refused, each for a certified reason |
| `planted_errors.py` | plants 14 errors in temporary copies of the programs; the controls must then report a failure |
| `lit_compare.py`, `figure.py` | comparison with arXiv:2201.05925; the figure (`figure.py OUT.pdf`, not needed for the proofs) |

## Author, licence, use of AI, link

Arhan Canli, 23 December 2026. Paper, programs and logs: CC BY 4.0, see `LICENSE`.

## Changes

Version 3 (25 December 2026): references added and corrected; no change of results. The result of Q. Du for a charged shell is named; versions 1 and 2 missed it and said that we had found no earlier interval-certified enclosure. No theorem, proof, constant or program has changed.

Version 2 (23 December 2026): a preprint of C. A. S. Almeida on a point nucleus and an electron with an anomalous magnetic moment (arXiv:2612.25807) is cited. No theorem, proof, constant or program has changed.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.

Programs: https://github.com/arhancanli/physics-papers
