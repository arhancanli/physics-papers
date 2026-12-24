# The recoil-free line of a nucleus in anharmonic quantum crystals with convex nearest-neighbour forces: at moderate momentum infinite-size limits have it for d >= 3 at every temperature and for d = 2 at T = 0, and, for a class of bounded stiffness, not for d = 1, 2 at T > 0

Author: Arhan Canli. Version 1, December 2026.

| file | content |
|---|---|
| `recoil-free-line.pdf`, `recoil-free-line.tex` | the paper and its source |
| `programs/program_one.py`, `programs/program_two.py` | two separately written test programs |
| `programs/check_paper.py`, `programs/verify.sh` | comparison of the results with the paper, with a control |
| `programs/logs/` | reference outputs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

## In plain words

A nucleus that is bound in a crystal can emit a gamma ray without recoil (Moessbauer 1958, Nobel Prize in Physics 1961; the best known nucleus is iron-57). These events form a very sharp line. For harmonic crystals the weight of the line is known from a formula. The paper treats a model crystal whose springs are not harmonic, and asks whether the line survives when the crystal becomes infinitely large.

## What the paper proves

The model: atoms attached to the sites of Z^d, nearest-neighbour potentials V of the displacement differences, quantum mechanics, boxes held at the walls. k is the momentum given to the crystal (in units of hbar). sigma is the root mean square displacement, in one direction, of an atom in the infinite harmonic crystal with spring constant m and the smallest of the masses, an explicit integral. All statements hold for every infinite-size limit of the spectrum along a sequence of boxes.

1. V'' >= m > 0, |k| sigma < pi/2, and d >= 3 (every temperature) or d = 2 (T = 0): there is a sharp line at zero energy with a weight of at least cos^2(|k| sigma). For mixtures of springs: at least exp(-k^2 sigma^2), for every k.
2. V'' >= m > 0: for d >= 2 and T = 0 the weight equals the limit of the squared static average |<exp(i k.q)>|^2. For d >= 3 and T > 0 the difference is bounded.
3. d = 1 or 2, T > 0, V'' a constant plus the Fourier transform of a finite measure: there is no sharp line at any energy. Convexity is not needed.
4. d = 1, T = 0, V'' bounded: there is no sharp line at zero energy.

## Limits

- Why crystals exist is not touched: each atom belongs to a lattice site from the start, and the springs do not break.
- V'' >= m holds for transverse displacements too, so the forces are not invariant under rotations. No electrons, no vacancies, no diffusion.
- A finite box has a sharp line in every dimension (for almost every k). Points 3 and 4 concern the limit of large size only. They do not exclude a narrow peak.
- It is open whether the weight equals the squared static average for T > 0.
- Quartic and stiffer potentials are covered by points 1 and 2, not by points 3 and 4.
- The table with the mass and wave length of iron-57 uses one assumed spring constant. It is an illustration and not a prediction for iron.
- The proofs are on paper. The programs work in floating point; they look for counterexamples and prove nothing. The argument for d = 2, T > 0 has no numerical test beyond its lemmas.
- The search for earlier work was limited. One related paper (Brascamp, Lieb, Lebowitz 1975) could not be obtained. No human specialist has reviewed the proofs.

## How to verify

    shasum -a 256 -c SHA256SUMS            # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # a second: reference logs against the paper
    sh programs/verify.sh python3          # about half a minute, below 100 MB: runs both programs again; last line: ALL VERIFIED

The paper was compiled with tectonic (`tectonic recoil-free-line.tex`).

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
