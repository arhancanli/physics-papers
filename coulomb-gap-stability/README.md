# Stability of a spectral gap under long-range repulsion for lattice systems near a product vacuum

| file | content |
|---|---|
| `gap-long-range-repulsion.pdf`, `gap-long-range-repulsion.tex` | the paper (one TeX file; compiled with tectonic, any recent LaTeX should do) |
| `programs/` | nine short programs, their logs, `verify_all.sh` and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Theorems on the stability of a spectral gap usually assume that the forces are summable. The Coulomb repulsion 1/r is not. The paper proves such a theorem in the simplest setting: a lattice of finite (or rotor) sites whose ground state without coupling is a product vacuum with on-site gap 1, neutral local terms of size mu (a weighted sum of matrix elements; they may differ from place to place), and a density repulsion lambda * w of positive type, w = |x|^(-alpha), **with its on-site term w(0) included in the Hamiltonian**.

## What is proved (all bounds hold for every finite box with free boundary, uniformly in its size)

1. No symmetry, alpha > d - 1: gap >= 1 - 3 mu - sqrt(r0 L lambda mu), where L is the l1-norm of the gradient of w.
2. Charge conjugation, alpha >= d - 2 (so the true 1/r in two and three dimensions): gap >= 1 - 3 mu - (r0/2) sqrt(M lambda mu), where M is the supremum over k of sum_i |e^(i k_i) - 1|^2 w^(k), w^ being the Fourier transform of w (4 pi for 1/r in three dimensions, at most 5.05 in two dimensions if w(0) <= 2).
3. If w(0) is larger than positive type requires, the bounds do not depend on lambda >= 0. Example, d = 2, 1/r, w(0) = 2: gap >= 1 - 2.9e4 |J| for spin-one models with strong single-ion anisotropy and gap >= 1 - 1.5e4 |t| for quantum rotors; for d = 3 the factors are 8.4e4 and 4.2e4.
4. Without a symmetry the condition alpha > d - 1 is sharp: for max(0, d/2 - 1) < alpha <= d - 1 a model with arbitrarily small mu loses the gap in large boxes.

## Limits

- **The on-site term matters.** For the bare repulsion between different sites the statement "for every lambda" is false. For 1/r in two dimensions the vacuum stops being the ground state at lambda = 1.238, even without hopping: a checkerboard of charges has lower energy. Below this value the bounds hold with a reduced on-site gap (Corollary 2.2(b)).
- **Bosons at density one with 1/r are not covered.** The Bose-Hubbard model at density one has no charge conjugation. It is covered only for alpha > d - 1.
- **Fermions are not covered.**
- **Nothing follows for fractional quantum Hall states.** The unperturbed ground state here is a product state, as in band and Mott insulators of a simple kind.
- The constants are crude. For 1/r in two dimensions the theorems apply only up to |J| < 3.4e-5 and |t| < 6.6e-5 in units of the on-site gap, about a factor 1e4 below the amplitudes where the gap is expected to close. The content is the uniformity in the volume and in lambda, not the numbers.
- The 1/r term of the spin-one model is not the dipolar force of real magnets.
- Nothing is proved about the decay of correlations in space.
- Free boundary conditions only. Whether a reflection symmetry can replace charge conjugation is open.
- No human specialist has reviewed this paper, and the proofs have not been checked by a proof assistant.
- The literature search was made with AI tools. No earlier theorem of this kind was found; this does not prove that there is none.
- The programs test definitions, signs and constants on small systems. The theorems rest on the written proofs.

## How to verify

Python 3.12 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS             # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3       # a few minutes, one thread, below 0.5 GB; add the word large for all clusters

The last line must read `VERIFY RESULT: all parts passed and all controls were refused`.

## Author, licence, use of AI, link

Arhan Canli, version 2, 23 December 2026. Paper, programs and logs: CC BY 4.0, see `LICENSE`.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.

Programs: https://github.com/arhancanli/physics-papers
