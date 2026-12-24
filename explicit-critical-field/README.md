# An explicit lower critical field for lattice bosons at densities between one quarter and three quarters

| file | content |
|---|---|
| `explicit-critical-field.pdf`, `explicit-critical-field.tex` | the paper (version 1, 24 December 2026) and its source |
| `programs/` | three separately written programs for the certificate, their input files, tests with controls, reference logs, and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

The model: charged hard-core bosons with nearest-neighbour hopping 1 on the periodic cubic lattice of side L, temperature zero, in a static classical
magnetic field B. The total energy is that of the bosons plus the field energy (1/2g^2) sum (B_p - H_p)^2, and it is minimised over the field. B and H are
fluxes per plaquette, flux quantum = 2 pi.

Theorem 2.1. For every L >= 10^6 and |H| < H_0 = c min(g^2, 1) every minimiser has B = 0 on every plaquette, and its gauge field is equivalent to zero.

| density N/V | c |
|---|---|
| every value in [1/4, 3/4] | 9.05e-11 |
| 1/4 and 3/4 (L even) | 1.98e-10 |
| 1/2 (L even), calibration only | 1.43e-10 |

The folder `critical-field-every-density` contains the same statement for every density strictly between empty and full, with thresholds H_0 and sizes that
have no numbers, because the proof uses compactness. The present proof has no compactness argument, and every constant is explicit. The other theorem
remains the more general one.

## What the number means

It is a lower bound for the critical field of the model, not an estimate of it, and it is tiny. At density 1/2 the folder `hard-core-critical-field` has much
better numbers (0.0690 at g = 1, about 5e8 times larger); there our row only shows how much the present method loses.

## Limits

- Densities outside [1/4, 3/4], L < 10^6, positive temperature, a field that fluctuates, a sample with a surface, forces between different sites: not covered.
- No electrons, no real material. Neutral atoms do not feel a magnetic field as charges do.
- Three statements come from earlier papers of this collection: condensation without a field with an explicit size (folder `condensation-every-density`, Theorem 11.1, checked in
  Lean 4), an inequality for two copies of the bosons (folder `critical-field-every-density`, version 2, Lemma 3.1, checked in Lean 4), and an elementary inequality for flux
  (folder `hard-core-critical-field`, Lemmas 6.1 and 6.2). Elementary lemmas are quoted as well: convexity in the particle number (folder `twist-every-density`, Lemma 4.2), the choice
  of a gauge (folder `critical-field-every-density`, Lemma 6.2), weak measurements (folder `hard-core-critical-field`, Lemmas 5.1 and 5.2). Nothing else in the present paper has been checked by a proof assistant.
- The proof is computer-assisted: Proposition 10.3 and the margins of Section 11 are checked by three programs, one of them with interval arithmetic.
- The search for earlier work was limited. No human specialist has reviewed the proofs.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 logs        # a second: reference logs against the paper
    sh verify_all.sh python3 quick       # about 12 minutes: interval and C programs, tests, controls
    sh verify_all.sh python3             # about 40 minutes: the same and the Python program; last line: ALL VERIFIED

A C compiler and Python 3.9 or later with numpy 2 and scipy are needed; each program needs less than 250 MB and one thread. The paper was compiled with tectonic
(`tectonic explicit-critical-field.tex`).
