# Liquid or solid: an elastic alternative and a positive shear modulus for random Gaussian networks with a matched soft repulsion

Arhan Canli

| file | content |
|---|---|
| `gaussian-network-liquid-or-solid.pdf`, `gaussian-network-liquid-or-solid.tex`, `figure1.pdf` | the paper (version 2, 25 December 2026), its source and its figure |
| `programs/` | an exact toy, a simulation of the shear modulus, a count of constants, the figure |
| `logs/` | reference output of the programs |
| `verify.sh` | runs the programs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Home of this folder: https://github.com/arhancanli/physics-papers/tree/main/gaussian-network-liquid-or-solid

The proofs were made by AI systems; no human specialist has checked them.

## The question

A liquid of long molecules turns into an elastic solid when enough permanent links are made between them. The links are frozen in at random
places. Most of the theory of the elastic energy of such a network rests on approximations that have not been justified by proof, above all
when molecules that are not linked repel each other.

## The model

Junctions sit at random points (a Poisson process of density lambda) in dimension d >= 2. A pair at displacement r is joined by a Gaussian
strand with probability p(r) = p0 exp(-r^2/2a^2), p0 < 1. At time zero the strands are made permanent. Afterwards joined junctions are held by
their springs, and junctions that are not joined repel with the bounded soft potential v(r) = -kT log(1 - p(r)). This repulsion is designed:
it is tied to the strand probability.

## What the paper proves

All statements are about averages over the random networks.

1. At every density the elastic free energy per volume is either zero for all volume-preserving linear deformations (liquid) or positive for
   every one that is not a rotation (solid). Liquid without an infinite cluster; solid above the percolation threshold of the network with
   strands of bounded length. The free energy equals kT times a relative entropy; this identity is standard for disorder frozen in equilibrium.
2. At every density the linear shear modulus G has a limit for large samples, and one number describes all small shears.
3. G > 0 when every junction carries very many strands (lambda a^d >= n0).

## What is not shown

- Nothing about real melts, hard cores, or a repulsion that is not tied to the strand probability.
- n0 is not computed. As the proof stands it is astronomical: if the constants that the paper does not compute are set to one, it means more
  than 10^42 strands at every junction in three dimensions (an order of magnitude, not a proved bound). Rubber, with three or four strands at a
  junction, is not covered by statement 3. Between the percolation threshold and n0 the sign of G is open.
- Entanglement of the strands is treated only on average.
- No quadratic lower bound for the energy of the infinite system at small strain; no proof of G = 0 without an infinite cluster.

## Changes

Version 2, 25 December 2026: reference added; no change of results. The section on earlier work now names O. Farago and Y. Kantor (Europhys. Lett. 57
(2002) 458) on phantom networks near the percolation threshold. Version 1: 25 December 2026.

## How to run the programs (this does not verify the proofs)

The proofs do not use a computer. The programs use floating point arithmetic. The numbers of Table 1 come from one simulation program; there is
no second, independently written program that confirms them.

| program | what it does |
|---|---|
| `exact_toy.py` | exact sums on toy networks with four junctions and on one strand that passes a pin: free energy = relative entropy, composition inequality, second derivative = Fisher information, frozen entanglement |
| `shear_modulus.c`, `shear_modulus_runs.sh` | Monte Carlo simulation of the shear modulus in d = 2 (Table 1, Figure 1) |
| `compare.py` | compares a short simulation (same program, other random numbers) with the reference log |
| `density_count.py` | order of magnitude of the density that the proof of Theorem 1.4 asks for, all constants that are not computed set to one |
| `figure.py` | Figure 1 and the numbers of Table 1 |

    shasum -a 256 -c SHA256SUMS               # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh verify.sh                              # about a minute; FULL=1 sh verify.sh repeats all simulations (about half an hour)

`PY=/path/to/python3` and `CC=clang` select the interpreter and the compiler. Expected last line:
`ALL PROGRAMS RAN AS EXPECTED (this does not verify the proofs)`. Running the programs rewrites the logs; other compilers give other random
paths, so the last digits and the checksums of the logs can change. The paper compiles with `tectonic gaussian-network-liquid-or-solid.tex` or
any recent LaTeX.
