# Bounds for the depth to which a magnetic field enters a quantum rotor model with a surface

| file | content |
|---|---|
| `penetration-depth.pdf`, `penetration-depth.tex` | the paper (version 1) and its source |
| `programs/` | programs for the constants and the table, two separate sets of tests, controls, reference logs, and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

The model: a slab of islands with two free surfaces, charging energy (U/2) n^2 on each island, Josephson energy J between neighbours, no
offset charges, temperature zero. It is coupled to a static classical magnetic field that has its own energy (1/2g^2) (B - H)^2 per plaquette,
inside and outside the slab. The applied field H is parallel to the surfaces. The total energy is minimised over the field.

The integral penetration depth is lambda(H) = (flux inside the slab) / (H x area of the two surfaces), that is (1/H) times the integral of B
over the depth, for each surface.

1. Fields of finite size. For U/J < 2.41 (d = 3) and U/J < 1.20 (d = 2), and |H| below an explicit value, the depth of every minimiser lies
   between two explicit numbers for all thick slabs. The sum of B^2 is at most a constant times H^2 times the area.
2. Weak fields. For a thick slab of fixed size the limit H -> 0 lies between the depth of London's theory with stiffness J and the one with stiffness sigma J,
   sigma = 1 - 2 I_d (U/2J)^(1/2). The two meet as U/J -> 0.
3. A weak current sheet in the bulk, in linear response, for U/J < 9.64 (d = 3) and U/J < 4.82 (d = 2): the field is a positive mixture of
   exponentials, decreases, and is at most a constant divided by the square of the distance. It decays exponentially if and only if the
   zero-frequency response of the currents does.

## Limits

- Exponential decay is not proved. An argument (not a proof) suggests that it fails in this model, because of phonons without a gap.
- Where in the slab the flux sits is not proved.
- The field is classical and static. Temperature zero only.
- d = 2 means an infinitely tall stack of planes. A real thin array has a stray field in space and is not described.
- Rotors, no electrons. No offset charges, no disorder, no capacitance between islands.
- Our search for earlier work was limited. No human specialist has reviewed the proofs. The programs check two constants and compute the table.
  Everything else is proved in the text and has to be read.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 logs        # seconds: reference logs against the paper
    sh verify_all.sh python3             # about 5 minutes: runs everything again; last line: ALL VERIFIED

The paper was compiled with tectonic (`tectonic penetration-depth.tex`).
