# A positive lower critical field for hard-core lattice bosons at half filling

| file | content |
|---|---|
| `hard-core-field.pdf`, `hard-core-field.tex` | the paper (version 1) and its source |
| `programs/` | two programs for the constants, two separate sets of tests with controls, reference logs, and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

Charged hard-core bosons with nearest-neighbour hopping 1 on the periodic cubic lattice of even side L, zero temperature, half filling
(the spin-1/2 quantum XY model), in a static classical magnetic field B. The total energy is the ground state energy of the bosons plus
the field energy (1/2g^2) sum (B_p - H_p)^2, and it is minimised over the field. B and H are fluxes per plaquette, flux quantum = 2 pi.

1. For |H| < H_0 and all large even L (how large depends on g and H) the state of lowest total energy has B = 0 on every plaquette, and
   its gauge field is equivalent to zero. 1/H_0 = 1/pi + pi/(g^2 a_3) with a certified number a_3 >= 0.0034479.

   | g^2 | 0.01 | 0.1 | 1 | 10 | 100 | 1000 | 10^4 |
   |---|---|---|---|---|---|---|---|
   | H_0 at least | 0.0000109 | 0.000109 | 0.001097 | 0.01093 | 0.10604 | 0.8133 | 2.442 |

2. A lower bound on the energy in every gauge field, local in space, with explicit constants, for every even L >= 4 and every dimension.
   In three dimensions it gives item 1.
3. An inequality between the net flux through a plane torus, the field energy and a local gradient energy. It is also used in the companion
   paper "A positive lower critical field for quantum rotors coupled to a classical magnetic field".
4. For |H| > pi flux enters.

## Limits

- No force between charges on different sites. The field is static and classical, with no fluctuations. Zero temperature, half filling.
- A torus: no surface, nothing about currents, about the decay of the field inside a sample, or about states that are not of lowest energy.
- H_0 is very small and only a lower bound of the critical field. For small g the true value is expected to be hundreds of times larger.
- The size L from which item 1 holds is not computed.
- Two dimensions: the bound proved here is empty, because a constant that has to be below 1 is 1.09. This says nothing about the truth of the
  statement there.
- Not a model of electrons. Section 11 of the paper lists what is missing for them.
- Vanishing bulk induction in a microscopic lattice model was proved before, for a different model (Bru and de Siqueira Pedra, 2013);
  see Section 2.6. The search for earlier work was limited.
- No specialist from outside has reviewed the proofs. Programs certify the constants; everything else is proved in the text and has to be read.
  Gaussian domination (Proposition 3.1) has a Lean 4 proof in the folder `finite-twist` of the same collection, and is also proved in the text.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 2           # 12 runs, about 6 minutes; last line: ALL VERIFIED

Without a working Python with these packages the script prints FAILED and ends with exit status 1.
