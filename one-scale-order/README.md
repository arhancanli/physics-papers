# Order on one large scale gives long-range order in the presence of a weak power-law hopping

| file | content |
|---|---|
| `one-scale.pdf`, `one-scale.tex` | the paper (version 2, 30 December 2026) and its source |
| `programs/` | four programs, `requirements.txt`, `verify_all.sh` |
| `logs/` | reference logs of a complete run |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

Ground states of hard-core bosons, or of on-site pairs of electrons, on periodic boxes of side L, for Hamiltonians without a sign problem.

1. If particles (or pairs) can also hop over every distance r with an amplitude of at least kappa r^(-3d+sigma), sigma > 0, then order in the
   blocks of one sufficiently large side gives long-range order, uniformly in L (Theorem A).
2. Hard-core bosons on the cubic lattice with nearest-neighbour hopping 1, a tail K (1+r)^(-alpha), 3 < alpha < 9, 0 < K <= K_0, and a small
   density interaction of either sign or a small site-dependent potential of strength at most c K^(6/(9-alpha)): long-range order for every
   fixed number of particles with density strictly between 0 and 1, L large (Theorem B).
3. Electrons on the cubic lattice that hop one by one with amplitude t, on-site attraction U, attraction V_1 between neighbours, and a pair
   hopping K (2 t^2/U) (1+r)^(-alpha): if t/U + |V_1 U/t^2 - 1| <= c K^(6/(9-alpha)), on-site pairs have long-range order for M up and M down
   electrons, for every filling strictly between 0 and 2, L large (Theorem C).

## Limits

- The power-law tail and the value of V_1 are put in by hand. This is not the attractive Hubbard model. For that model, with
  nearest-neighbour hopping in three dimensions and away from half filling, K. Misaki published a proof of pair order at low density, large finite
  U/t and low positive temperature on 29 December 2026, after version 1 of this paper (24 December 2026):
  https://github.com/takkyu2/attractive-hubbard-pairing-lean, doi:10.5281/zenodo.25771615. We have not checked it. At intermediate densities
  we know of no proof, as of 30 December 2026.
- The parameters are astronomically small: if every constant that is not computed were 1, t/U would have to be about 10^(-85) at alpha = 6;
  the true constants are larger, and the true range is smaller still.
- Temperature zero, ground states with a fixed number of particles. Nothing on currents or magnetic fields.
- Without the additional interaction (epsilon = 0) the statement on bosons follows from an older argument and needs no decay condition.
- A theorem of similar form, with exact eta-paired ground states at momentum pi and a pair hopping above 2 t^2/U, is due to Montorsi and
  Campbell (Phys. Rev. B 53 (1996), 5153; arXiv:cond-mat/9502027), on bipartite lattices.
- Section 6 of the paper contains a conditional statement. Its hypotheses are not proved.
- The work has not been reviewed by a human specialist.

## Changes

- Version 2, 30 December 2026: references added, no theorem changed. Version 1: 24 December 2026.

## How to verify

Python 3.10 or newer with the modules of `programs/requirements.txt`.

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    PY=python3 sh programs/verify_all.sh all       # last line: PASSED

`all` took 56 s and at most 280 MB of memory on an Apple laptop that was busy with other work. `quick` uses fewer random models.
`logs` computes nothing and checks that the reference logs are complete and contain every control.

| program | role |
|---|---|
| `certificate_a.py` | proves the four inequalities (3.7) in exact rational arithmetic; prints the numbers of Section 7.1 |
| `certificate_b.py` | proves the same inequalities in ball arithmetic, written separately, with another method |
| `test_a.py`, `test_b.py` | floating-point tests on systems with up to 27 sites, two programs written separately; no part of the proof |

Both certificates must refuse the constant 1/55 in place of 1/80. Each test program contains controls in which a hypothesis is dropped; the
statement must then fail, and `verify_all.sh` counts these controls.
