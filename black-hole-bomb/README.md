# Certified growth rates of the l = m = 1 bound state of a massive scalar field on Kerr

Arhan Canli

| file | content |
|---|---|
| `black-hole-bomb.pdf`, `black-hole-bomb.tex` | the paper and its source |
| `programs/` | the programs and their data, with a README of their own |
| `logs/` | reference logs of all runs used in the paper |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The programs are at https://github.com/arhancanli/physics-papers.

## What the paper proves

A massive scalar field around a rotating black hole can grow by taking energy from the rotation ("black-hole bomb"). For the Klein-Gordon equation on a fixed Kerr background (units G = c = M = 1, spin a, field mass mu, Om = angular velocity of the horizon) the paper gives error bounds:

1. Nine growing modes, each located within 1e-33. Example: a = 0.99, mu = 0.42, l = m = 1: Im w = 1.5038646925499087717e-7. The largest certified rate is 1.7227542681190702834e-7 (a = 0.997, mu = 0.4505).
2. The critical mass mu_c(a), where the mode neither grows nor decays, within 1e-28 for eight spins.
3. For all spins 0.5275 <= a <= 0.9950 and all masses 0.7 Om <= mu <= 1.05 Om: one followed mode with l = m = 1 grows below mu_c(a), has w = Om at mu_c(a) and decays above it. Three programs, two methods.
4. The same for 0.1981 <= a <= 0.9989 and 0.05 Om <= mu <= 1.05 Om. One program.
5. Enclosures of the largest rate of this mode over 0.8 Om <= mu <= 1.05 Om at five spins. Two pairs of programs.

## Limits

- One linear test field on a fixed background: no back-reaction, no self-interaction, no statement about real black holes or about the existence of such particles.
- The followed mode is one of infinitely many. The paper does not prove that no other mode grows faster.
- The existence of growing modes just below a critical mass, for every spin, and the fact that a real bound mode has w = m Om are theorems of Y. Shlapentokh-Rothman (2014). Rates in floating point are due to S. Dolan and others, the numerical curve mu_c(a) to M. Richartz, J. L. Rosa and E. Berti. The paper adds the error bounds.
- An AI system that had not taken part in the work checked a first version; the paper says what it did and what it has not seen. No human specialist has reviewed this work.

## How to verify

Python 3.10 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS                       # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3 paper           # reference logs against the paper
    sh programs/verify_all.sh python3 identities points signs controls clouds    # two minutes
    sh programs/verify_all.sh python3                 # everything; about one hour, one thread

The programs prove the finite part: inequalities for finitely many points and boxes. The lemmas that turn them into theorems are in the paper and have to be read.

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
