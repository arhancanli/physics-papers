# A positive lower critical field for hard-core lattice bosons at half filling (version 2)

| file | content |
|---|---|
| `hard-core-field.pdf`, `hard-core-field.tex` | the paper (version 2, 24 December 2026) and its source |
| `programs/` | two programs for the constants, two separate sets of tests with controls, reference logs, and a README of its own |
| `lean/` | a Lean 4 proof of a weaker form of the first statement at T = 0 in three dimensions (much smaller H_0, even L >= 10^10), with a README of its own; begin with `MeissnerStatement.lean` |
| `LICENSE` | CC BY 4.0; the folder `lean/` is under the Apache License 2.0, see `lean/LICENSE` |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

Charged hard-core bosons with nearest-neighbour hopping 1 on the periodic square or cubic lattice of even side L, half filling (the spin-1/2
quantum XY model), in a static classical magnetic field B. The total free energy is that of the bosons plus the field energy
(1/2g^2) sum (B_p - H_p)^2, and it is minimised over the field. B and H are fluxes per plaquette, flux quantum = 2 pi. T is the temperature.

1. Three dimensions. For |H| < H_0 and all large even L every minimiser has B = 0 on every plaquette, and its gauge field is equivalent to
   zero. For |H| > H_1 flux enters. All numbers are certified by two programs.

   | g^2 | 1 | 10 | 100 |
   |---|---|---|---|
   | H_1: flux enters above, every T (even L >= 24) | 0.507 | 1.93 | 2.95 |
   | H_0: no flux below, T = 0 | 0.0690 | 0.422 | 1.63 |
   | T <= 0.2 | 0.0371 | 0.242 | 1.11 |
   | T <= 0.4 | 0.0215 | 0.136 | 0.673 |
   | T <= 0.6 | 0.0095 | 0.0596 | 0.303 |
   | T <= 0.8 | 0.00109 | 0.0063 | 0.0326 |

   For g^2 < 1 the first column times g^2 is a threshold, for example 0.0690 g^2 at T = 0.

2. Three dimensions, every g > 0 and every T <= 1.58 (the critical temperature is 2.017 according to Monte Carlo computations): there is a
   threshold H_0 > 0 that does not depend on L. For 0.8 < T <= 1.58 no number is given.
3. Two and three dimensions at T = 0, every g > 0: a threshold H_0(g) > 0. For small g it is at least (0.1174 - o(1)) g^2 in three and
   (0.0192 - o(1)) g^2 in two dimensions.
4. An explicit lower bound on the free energy in every gauge field, local in space, in three dimensions (Theorem 7.2).
5. An inequality between the net flux through a plane torus, the field energy and a local gradient energy, with the constant 2 pi.

## Limits

- No force between charges on different sites. The field is static and classical, with no fluctuations. Half filling.
- A torus: no surface, nothing about currents, about the decay of the field inside a sample, or about states away from equilibrium.
- The sizes L from which the lower bounds hold are not computed.
- H_0 is a lower bound of the critical field and not its value.
- Two dimensions: only T = 0, and no number for a fixed g. The field and its energy exist only in the plane; a thin film in space is a
  different problem.
- Not a model of electrons. The last section of the paper lists what is missing for them.
- Vanishing bulk induction in a microscopic lattice model was proved before, for a different model (Bru and de Siqueira Pedra, 2013);
  see Section 2.5. The search for earlier work was limited.
- No specialist from outside has reviewed the proofs. Programs certify the constants; everything else is proved in the text and has to be read.
  Gaussian domination (Proposition 4.1) has a Lean 4 proof for T = 0 in the folder `finite-twist` of the same collection, and is also proved in
  the text.

## Changes

- Version 2 (24 December 2026): positive temperatures; two dimensions; much larger constants in three dimensions by a new proof; upper bounds.
- Version 1 (23 December 2026): three dimensions, T = 0, thresholds 0.001097, 0.01093, 0.10604 for g^2 = 1, 10, 100. They were correct and are
  superseded.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 2           # 21 runs, about 10 minutes with one process; last line: ALL VERIFIED

Without a working Python with these packages the script prints FAILED and ends with exit status 1.
