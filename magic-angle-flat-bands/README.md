# Certified isolation of the flat bands in the Bistritzer-MacDonald model at w_AA/w_AB = 0.7 and 0.8

Arhan Canli

| file | content |
|---|---|
| `magic-angle.pdf`, `magic-angle.tex` | the paper and its source |
| `programs/` | the programs, with a README of their own |
| `logs/` | reference logs of all runs used in the paper |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The programs are at https://github.com/arhancanli/physics-papers.

## What the paper proves

The model is the continuum model of twisted bilayer graphene of Bistritzer and MacDonald, one valley and one spin, with the Dirac matrices of the two sheets rotated by +-theta/2.

1. For the seven parameter sets below and every quasi-momentum k, exactly two bands lie within A of zero energy and all others at a distance of at least B from zero energy.
2. These two bands touch at both corners K and K' of the Brillouin zone and carry Euler number +-1. Except in the fourth line, they touch nowhere else, and both touching points are Dirac cones.
3. In units of hbar v k_theta: for 0.5 <= alpha <= 0.61, 0 <= w_AA/w_AB <= 0.82, 0 <= phi <= 0.011 the pair is isolated for every k, touches at K and K', and has Euler number +-1. For w_AB = 110 meV and hbar v = 5.944 eV A this includes all angles from 1.03 to 1.24 degrees.

| theta (degrees) | w_AA/w_AB | w_AB (meV) | hbar v (eV A) | A (meV) | B (meV) |
|---|---|---|---|---|---|
| 1.05 | 0.7 | 110 | 5.944 | 4.6 | 36.0 |
| 1.05 | 0.8 | 110 | 5.944 | 5.2 | 22.2 |
| 1.08 | 0.7 | 110 | 5.944 | 2.6 | 40.2 |
| 1.08 | 0.8 | 110 | 5.944 | 2.9 | 26.3 |
| 1.10 | 0.7 | 110 | 5.944 | 4.4 | 42.8 |
| 1.10 | 0.8 | 110 | 5.944 | 3.9 | 28.9 |
| 1.05 | 79.7/97.5 | 97.5 | 5.253 | 5.1 | 17.1 |

## Limits

- A theorem about one electron in a continuum model. Nothing about interactions; nothing about superconductivity follows.
- Nothing for w_AA/w_AB > 0.82. At ratio 1 there is no such window.
- The topology of an isolated pair was known (Becker, Quinn, Tao, Watson and Yang, arXiv:2407.06316, and the physics literature); the isolation is what is proved here.
- Strain that changes the moire vectors is not covered. The number of Dirac points is proved at six parameter sets, not in the range of item 3.
- Two AI systems that had not taken part in the work checked the proof, one an earlier version, one the final version; the paper says what they did. The second repeated only a part of the certificates. No human specialist has reviewed this work.

## How to verify

Python 3.10 or newer, a C++17 compiler and LAPACK (on macOS the system library is used). In this folder:

    shasum -a 256 -c SHA256SUMS                       # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3 quick           # logs against the paper, comparison with printed numbers, controls; about two minutes
    sh programs/verify_all.sh python3                 # everything, one thread; one to one and a half hours

The programs prove the finite part. The rest of the proof is in the text and has to be read.

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
