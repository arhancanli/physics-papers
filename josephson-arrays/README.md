# Phase order at arbitrary offset charges and Coulomb blockade in Josephson junction arrays

| file | content |
|---|---|
| `josephson-arrays.pdf`, `josephson-arrays.tex` | the paper (version 1) and its source |
| `programs/` | the two programs for the constants, tests, controls, reference logs and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

Superconducting islands on a periodic lattice, charging energy E_C (n_x - q_x)^2 with arbitrary real offset charges q_x (also random),
Josephson energy E_J between neighbours. E_C is the energy of one Cooper pair, four times e^2/2C.

1. Offset charges never lower the phase correlations of the array without offsets.
2. In the ground state the phases have long-range order and a positive stiffness, uniformly in the volume and in all offset charges,
   for E_C/E_J < 2.41 (two dimensions) and E_C/E_J < 4.82 (three dimensions). In three dimensions this persists at low temperature.
3. If all offsets are within delta < 1/2 of integers and E_C (1 - 4 delta^2) > 2d E_J, the phase correlations of the Gibbs states and of
   their limit T -> 0 decay exponentially and there is a charge gap. This region is the insulating lobe of mean-field theory.
4. At zero offset there is one threshold for long-range order. It lies between 2.41 and 4 (d = 2) and between 4.82 and 6 (d = 3).
   Numerical values from the literature, converted, are 2.90 and 5.03.
5. In the region of item 3 the total charge has a plateau as a function of the gate charge whose width does not depend on the volume;
   below the threshold of item 4 all plateaus have width O(1/volume).

## Limits

- Nothing is proved inside the window, except that there is one threshold for long-range order. It is not proved that the charge gap or
  the exponential decay sets in at the same point. Nothing is proved about the order of the transition or its universality.
- Item 3 needs offsets bounded away from 1/2. It is false for an arbitrary fixed total charge (example in the paper). Nothing is said
  about a Bose glass.
- No dissipation, no magnetic field or vortices, no quasi-particles; no long-range Coulomb interaction, except that phase order also
  holds with mutual capacitances. Nothing is proved about conductivities or critical currents.
- At zero offset, long-range order was known before (Wojtkiewicz, Pusz and Stachura 2016 and references there); the explicit range here
  is four times larger. No novelty is claimed for the existence of the insulator, with or without disorder.
- We have not found a rigorous proof of phase order or stiffness with arbitrary offset charges. Our search was limited.
- No human specialist has reviewed the proofs. The programs check three constants; everything else is proved in the text and has to be read.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 4           # 44 short runs, a few minutes; last line: ALL VERIFIED
