# Quantum rotors coupled to a non-compact lattice electromagnetic field: a volume-uniform spectral gap at large plasma frequency and its absence at small Josephson coupling

| file | content |
|---|---|
| `rotor-field-gap.pdf`, `rotor-field-gap.tex` | the paper (version 1) and its source |
| `programs/` | three programs for the constants, tests, controls, reference logs, `verify_all.sh` and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

## The question

A condensate with an ordered phase has a massless mode, the Goldstone mode; light is massless too. If the condensate is charged and coupled to
light, both massless modes are expected to disappear (Anderson 1963, for superconductors; the Higgs effect in particle physics). The paper
proves statements of this kind for one lattice Hamiltonian in which the phases and the electromagnetic field are quantum mechanical.

## What the paper proves

Rotors with charging energy U and Josephson energy J on the cubic lattice, coupled with strength e to a real-valued electromagnetic field, with
Gauss's law imposed. Lattice spacing 1, velocity of light 1. All statements hold for every volume.

1. No field (e = 0), 0 < U <= J/256, torus of even side L >= 4: neutral excitations with energy at most 8 pi sqrt(U J)/L.
2. With U' = U + e^2/24, J <= U'/10000 and e^2 U' <= 1, box of side N: an excitation with energy at most 5/N, in the channel of the lowest
   standing electromagnetic wave.
3. e^2 J >= 2 000 000, e^3 sqrt(J) <= 5 and U <= 5e-7 e^2: a gap of at least e sqrt(J)/4 above the ground state. Two further ranges are in the
   paper; one contains all large J for e <= 1/2 and U = 0. On the torus the gap is the one inside each flux sector.
4. For all couplings the gap in the box is at most sqrt(e^2 J + 8 sin^2(pi/2N)).

## Limits

- Statement 3 concerns the regime in which the plasma frequency e sqrt(J) is at least 1000 inverse lattice spacings. This is far from any
  continuum limit and from any material. Nothing is said about a light photon, or about e -> 0 at fixed J.
- That a gap exists in this regime is the Hamiltonian counterpart of known theorems for the Euclidean lattice theory (Osterwalder and Seiler
  1978; Balaban, Imbrie, Jaffe and Brydges 1984; Chatterjee and Yakir 2025, and others). Those reach small masses, this paper does not.
- The ranges of J in 2 and 3 are many orders of magnitude apart. Nothing is proved between them.
- Statement 2 gives a low state in the photon channel. It is not a proof that there is a photon as a particle, a velocity or a Coulomb law.
- We have not found the Hamiltonian statement with explicit couplings, or both regimes in one Hamiltonian, elsewhere. Our search was limited.
- No human specialist has reviewed the proofs. The programs check elementary inequalities between constants; everything else is proved in the
  text and has to be read.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3             # 38 short runs, about 5 minutes, at most 300 MB; last line: ALL VERIFIED
