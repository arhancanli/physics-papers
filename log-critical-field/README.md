# The logarithm in the lower critical field of quantum rotors coupled to a classical magnetic field

| file | content |
|---|---|
| `lower-critical-field-logarithm.pdf`, `.tex`, `fig-scales.tex`, `fig-constants.tex` | the paper (version 1) and its source |
| `programs/` | programs for the constants, the figures and the tests, controls, reference logs, and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

The model: islands on a periodic lattice of side L in d = 2 or 3 dimensions, charging energy (U/2) n^2 on each island, Josephson energy J between neighbours,
coupled to a static classical magnetic field with energy (1/2g^2) (B - H)^2 per plaquette, at temperature zero. The total energy is minimised over the field.
H_c(L) is the field H below which the minimiser contains no flux.

1. Lower bound. For U/J < 9.64 (d = 3) and U/J < 4.82 (d = 2), when first L goes to infinity and then g^2 J to zero, H_c is at least
   (1 - I_d (U/2J)^(1/2)) (g^2 J/2) ln(1/(g J^(1/2))), up to terms of lower order.
2. Upper bound, for all parameters. In the same limit it has the same form with the constant 1/(1 + U/(16 d J)), which is below 1.

So the logarithm of London theory is present in this quantum model, zero-point motion lowers its coefficient, and the two constants meet as U/J goes to zero.

## Limits

- The lower bound is asymptotic only. The proof as written needs ln(1/(g J^(1/2))) above 4000. It says nothing about real arrays; for the arrays considered in the
  companion paper this logarithm is below 6. For them only the upper bound and the companion's bound without the logarithm are of use.
- It is not proved that H_c(L) or the quotient with the logarithm converges. The exact coefficient is open; one expects the stiffness of the quantum model.
- Temperature zero, a classical static field, a torus without a surface, no offset charges, no electrons. For d = 2 the field energy is confined to the plane.
- The method of growing discs is due to Sandier (1998) and Jerrard (1999); the classical theory of the lower critical field is in the book of Sandier and Serfaty.
  Our search for earlier work was limited.
- No human specialist has reviewed the proof.

The companion paper is "A positive lower critical field for quantum rotors coupled to a classical magnetic field". What is needed from it is proved again here.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 logs        # seconds: reference logs against the paper
    sh verify_all.sh python3             # a few minutes: runs everything again; last line: ALL VERIFIED

The paper was compiled with tectonic (`tectonic lower-critical-field-logarithm.tex`).
