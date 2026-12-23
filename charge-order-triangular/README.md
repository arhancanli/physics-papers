# Charge order of strongly repelling electrons on the triangular lattice near filling 1/3, with explicit constants

| file | content |
|---|---|
| `charge-order-triangular.pdf`, `charge-order-triangular.tex` | the paper (21 pages) and its source |
| `programs/` | the programs and certificates for the computer-assisted steps, tests, reference logs and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

Electrons (or spinless fermions, or hard-core bosons) hop with amplitude at most t between neighbouring sites of the triangular lattice and repel
each other. There is at most one particle per site and the chemical potential is fixed. The spin is free and the phases of the hopping are arbitrary.

1. Repulsion V between nearest neighbours: for t/V <= 1/55 at zero temperature, and at explicit positive temperatures, the particles form the
   sqrt3 x sqrt3 crystal in which every third site is occupied. The infinite system has at least three different ground states (or equilibrium states).
2. Without hopping, at one explicit chemical potential, the three crystals minimise the energy for every repulsion that is a completely monotone
   function of the squared distance. This is new only in part, see "Credit" below.
3. The full Coulomb repulsion between two metal gates at distance d above and below: the same order for t/V <= 1/283 (d = 1 lattice constant),
   1/472 (1.5), 1/647 (2), 1/964 (3), 1/1261 (4) and 1/1551 (5), and at explicit positive temperatures.

## Credit

- The classical statement at density 1/3 follows from the universal optimality of the triangular lattice, announced in the preprint "Universal optimality of the
  triangular lattice" (OpenAI, 23 September 2026, https://github.com/openai/math). By convexity the same theorem gives the minimality of the crystals among all
  densities at a chemical potential close to ours (2.352 V, ours is 2.753 V, for d = 1). What the paper adds is a short proof for particles on lattice sites, an
  explicit chemical potential, and for two gates an explicit window of chemical potentials. The paper does not use the preprint and does not vouch for its proof.
- A preprint of 1998 (arXiv:cond-mat/9808009) gives a rule for the ground states without hopping that leads to a line structure at density 1/3
  (for slowly decaying repulsions its authors leave open whether it holds there). As far as we can see this is not compatible with the
  classical theorem of the paper; see Section 1.3 there.
- We found no earlier theorem with an explicit t/V for sqrt3 x sqrt3 order near density 1/3, neither with nearest-neighbour repulsion nor with the Coulomb repulsion
  between two gates. The search was limited. Charge order at small t/V without numbers follows from known theory in the spinless nearest-neighbour case, and charge
  order with free spins at positive temperature was proved before for another lattice. The paper gives the references and says which of them we could not read.

## Limits

- These are electrons on a lattice with small hopping, not the electron crystal in the continuum that Wigner predicted in 1934. That problem is open.
- The chemical potential is fixed. The density is proved to be close to 1/3, within (4/27) eps, where eps is the error in the paper. It is not proved to be equal to 1/3.
- No double occupancy.
- For realistic gates the hopping in the theorem is 28 to 70 times smaller than in one published parameter set for WSe2/WS2 (Kumar, Lewandowski and Changlani,
  npj Quantum Materials 10, 95, Table 1), and 48 to 263 times smaller than in their fitted effective model. Published estimates differ by an order of magnitude.
- The magnetic order of the spins is not treated.
- No statement about an energy gap, about a torus, or about a single gate.
- No human specialist has reviewed the proofs. The programs check finite statements only; that these imply the theorems is proved in the text, and this part has to be read.

## How to verify

Python 3.12 or newer and a C compiler. In this folder:

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3             # about ten minutes; last line: ALL VERIFIED

Every finite statement is checked by two programs that share no code. Controls with wrong input must be refused, and for the
expected reason; a program that does not run does not count as a refusal. The paper compiles with
`tectonic charge-order-triangular.tex` or any recent LaTeX.

## Author, licence, use of AI

Arhan Canli, 23 December 2026. Paper and programs: CC BY 4.0, see `LICENSE`. Link: https://github.com/arhancanli/physics-papers

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
