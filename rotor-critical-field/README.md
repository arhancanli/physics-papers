# A positive lower critical field for quantum rotors coupled to a classical magnetic field

Version 2, 24 December 2026. Version 1: 23 December 2026.

| file | content |
|---|---|
| `lower-critical-field.pdf`, `lower-critical-field.tex` | the paper (version 2) and its source; the list of changes is in Section 1.4 |
| `programs/` | programs for the constants, bounds and tables, four separate sets of tests, controls, reference logs, and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

The model: islands on a periodic lattice of side L in d = 2 or 3 dimensions, a charging energy, Josephson energy J between neighbours, no
offset charges. It is coupled to a static classical magnetic field that has its own energy (1/2g^2) (B - H)^2 per plaquette. The applied field
H acts on the net flux, which is quantised. The total energy is minimised over the field. lambda = 1/(g J^(1/2)) is the screening length in
lattice units.

New in version 2 (temperature zero, L to infinity):

1. For lambda >= 3, charging energy (U/2) n^2 on each island, U/J < 9.64 (d = 3) or U/J < 4.82 (d = 2): for |H| < c_* g^2 J/2 the state of
   lowest energy has no flux through any plaquette, for all large even L. c_* is explicit and tends to 1 - I_d (U/2J)^(1/2) for large lambda.
2. The same in d = 3 with capacitance C_J between neighbouring islands and any capacitance C_0 > 0 to ground, for (2e)^2/C_J < 31.3 J.
3. From above: the lower critical field is at most (g^2 J/2) (ln lambda + 1.435 + o(1)).
4. For the inequality used in 1, with one multiplication operator, no better constant than 1 - I_d (U/2J)^(1/2) is possible.

Example, d = 3, lattice spacing one micrometre, J = 1 K, U/J = 1: between 17.8 and 135.8 nT. Version 1 proved 3.86 nT from below and had no
upper bound with a proof.

Kept from version 1:

5. A smaller explicit lower bound H_0 for every g, also for finite L, and in three dimensions at low temperature.
6. For U/J > 48 (d = 3) and U/J > 32 (d = 2) the lower critical field is zero, and at every fixed H other than zero the flux density is, for
   large L, at least a fixed fraction of H. There is one threshold in U/J between the two behaviours. Its value is not determined.

## Limits

- The lattice is a torus. There is no surface. Nothing is said about surface currents, about the decay of the field inside a sample, or
  about metastable states. How large L has to be is not computed.
- The field is classical and static. No photons, no thermal motion of the field.
- The lower bound lacks the logarithm of the screening length that the upper bound has. In the examples of the paper the two differ by a
  factor between 3 and 13. A companion paper, to appear, treats the logarithm in the limit of very large screening length.
- No offset charges, which real arrays always have; equal junctions; capacitance between nearest neighbours only; no electrons. We found no
  three-dimensional array of tunnel junctions with known capacitance and coupling to compare with. The numbers are about the model.
- In two dimensions the field energy is confined to the plane. Real thin arrays have a stray field in space and are not described.
- That the bulk induction vanishes in some microscopic lattice model was proved before: Bru and de Siqueira Pedra (2013) for an attraction
  of infinite range without hopping. The paper compares. Our search for earlier work was limited.
- No human specialist has reviewed the proofs. The programs certify a few integrals and evaluate the bounds. Everything else is proved in the
  text and has to be read.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 logs        # seconds: reference logs against the paper
    sh verify_all.sh python3 new         # one to three minutes: runs the programs that are new in version 2
    sh verify_all.sh python3             # 15 to 30 minutes: runs everything again; last line: ALL VERIFIED

The paper was compiled with tectonic (`tectonic lower-critical-field.tex`).
