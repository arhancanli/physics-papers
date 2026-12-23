# A positive lower critical field for quantum rotors coupled to a classical magnetic field

| file | content |
|---|---|
| `lower-critical-field.pdf`, `lower-critical-field.tex` | the paper (version 1) and its source |
| `programs/` | programs for the constants and tables, three separate sets of tests, controls, reference logs, and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

The model: islands on a periodic lattice of side L in d = 2 or 3 dimensions, charging energy (U/2) n^2 on each island, Josephson energy J
between neighbours, no offset charges. It is coupled to a static classical magnetic field that has its own energy (1/2g^2) (B - H)^2 per
plaquette. The applied field H acts on the net flux, which is quantised. The total energy is minimised over the field.

1. For U/J < 9.64 (d = 3) and U/J < 4.82 (d = 2), and |H| below an explicit H_0 > 0 that does not depend on L, the state of lowest energy
   has no flux through any plaquette, for all large even L. 1/H_0 = 1/pi + 2 pi/(g^2 J nbar^2), nbar = 1 - I_d (U/2J)^(1/2).
   So the lower critical field is positive. In three dimensions this persists at low temperature, with a smaller constant.
2. For U/J > 48 (d = 3) and U/J > 32 (d = 2) the lower critical field is zero, and at every fixed H other than zero the flux density is, for
   large L, at least a fixed fraction of H.
3. There is one threshold in U/J between the two behaviours. It depends on the dimension only. Its value is not determined.
4. Two inequalities behind this: a local lower bound for the energy in an arbitrary gauge field, and an inequality between the net flux
   through a plane, a classical gradient energy and the field energy.

## Limits

- The lattice is a torus. There is no surface. Nothing is said about surface currents, about the decay of the field inside a sample, or
  about metastable states.
- The field is classical and static. No photons, no thermal motion of the field.
- H_0 is a lower bound for the critical field, not its value. For real arrays screening is weak, and H_0 is far too small: about 4 nT for a
  lattice spacing of one micrometre and J = 1 K, some 30 times below the London estimate, whose logarithm our bound does not reproduce.
- In two dimensions the field energy is confined to the plane. Real thin arrays have a stray field in space and are not described.
- No electrons, no offset charges, no capacitance between islands, equal junctions.
- That the bulk induction vanishes in some microscopic lattice model was proved before: Bru and de Siqueira Pedra (2013) for an attraction
  of infinite range without hopping. The paper compares. Our search for earlier work was limited.
- No human specialist has reviewed the proofs. The programs check three constants and compute the tables. Everything else is proved in the
  text and has to be read.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 logs        # seconds: reference logs against the paper
    sh verify_all.sh python3             # 15 to 30 minutes: runs everything again; last line: ALL VERIFIED

The paper was compiled with tectonic (`tectonic lower-critical-field.tex`).
