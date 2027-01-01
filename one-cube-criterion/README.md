# Bose-Einstein condensation of hard-core lattice bosons: a criterion at one length, and certificates by finite computation

| file | content |
|---|---|
| `one-cube-criterion.pdf`, `one-cube-criterion.tex` | the paper (1 January 2027) and its source |
| `programs/` | four programs (Python 3, numpy, scipy) |
| `verify.sh` | runs all programs, less than a minute |
| `logs/` | logs of a complete run |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files |

Author: Arhan Canli. The proofs in this paper were made by AI systems; no human specialist has checked them.

## What the paper proves

Hard-core bosons on the cubic lattice at zero temperature, hopping 1 between neighbours, interaction 2D between neighbours with |D| <= 1, chemical potential |mu| <= 12.

1. If the pair function inside ONE cube of a sufficiently large side l is large and flat, in the ground states of a periodic box of V sites with a
   symmetry-breaking source of strength between 1/V and 1600 l^(-3.8), then there is long-range order at every distance in this box. The cube does not grow with the box.
2. Conversely, order with phase fluctuations O(r^(-1-theta)), theta > 0, makes every large cube pass.
3. A stronger condition without source (all translation invariant states with an energy per site within 1600 l^(-3.8) of the minimum pass)
   has certificates that are checked in rational arithmetic. A search for them stops exactly if the condition holds, and then there is order.

## Limits

- No new case of order is proved. The search is known to stop for D = 0 at every density strictly between 0 and 1, and near each of these points. If it does not stop, nothing follows.
- The cube is absurdly large: side about 2^(10^31) or more with the constants of the proof. Nobody can run the search.
- D = 1 at density 1/4, and realistic couplings in general, remain open.
- Where an infrared bound with its constant is known (mu = 0, 0 <= D <= 1, even L), the method of Kennedy, Lieb and Shastry with certified finite computations
  (Chadha et al., arXiv:2611.03241, for the square lattice) is far better: its computations can be carried out.
- Whether order alone implies the rate in 2 is open. Order does not imply that the search stops (example: D = 1, mu = 0).
- The programs test inequalities on small systems and show the format of a certificate for the smallest cube. They are not part of the proofs.

## Check

    PYTHON=python3 ./verify.sh
    shasum -a 256 -c SHA256SUMS
