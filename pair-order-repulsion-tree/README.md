# Zero-temperature long-range order of d-wave electron pairs away from half filling in a designed Hubbard lattice with hierarchical hopping

Arhan Canli

| file | content |
|---|---|
| `pair-order-repulsion-tree.pdf`, `pair-order-repulsion-tree.tex` | the paper (version 1, 24 December 2026) and its source |
| `programs/` | the programs for the computer-assisted steps and some tests; their output in `programs/logs/` |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The proofs were made by AI systems; no human specialist has checked them.

## What the paper proves

The lattice is designed for the proof. It is not the uniform Hubbard model, about which nothing is shown.

Electrons live on squares of four sites in the cubic lattice, with the same on-site repulsion U at every site (U = 1/2, 1, ..., 9/2) and real hopping of one sign.
The hopping is 1 inside a square. Between squares it is extremely weak, at most C/r^4 at distance r, and hierarchical: islands of squares, larger and larger, joined into a tree.
Nothing else is in the Hamiltonian: no flux, no field, no potential, only one chemical potential for all sites.

1. For one fixed infinite Hamiltonian of this kind and one exact value of the chemical potential, ground states have long-range order of electron pairs at all distances. The pairs are d-wave on each square.
2. With inert pairs of sites the density can be prescribed anywhere strictly between 2/3 and 1 electron per site, for example exactly 7/8, with one Hamiltonian for each density.
   (The inert pairs hold one electron per site. At 7/8 the electrons that form the order have a density of about 13/16 on the squares.)
3. The infinite system has ground states with a nonzero pair amplitude on every square.
4. For layers of squares with nearest-neighbour hopping only, at 3/4 electron per site and weak coupling lambda between squares: a pair field of order lambda^4, weaker than the pair hopping by lambda^2, gives a pair amplitude of order one in every large volume. Order without a field is open there.

## Limits

- No translation invariance; most neighbouring squares have no contact at all.
- There is no order at any positive temperature. This is proved.
- There is no stiffness. This is proved.
- The chemical potential must have one exact value. At every other value nearby the theorem is false for the same Hamiltonian. This is proved.
- The couplings between squares are of the order of 10^(-250) by estimate; the proof gives no value.
- In substance the model is a tree of large classical spins. The electrons add an energy gap against unpaired electrons, uniform in the volume, and an exact way to cut one link of the tree.
- Pair order from repulsion only, away from half filling and at a fixed coupling, is already in our earlier paper `pair-order-doped` (Theorem 7.1), there also at positive temperature and for intervals of densities, but on a graph that changes with the volume. New here is one fixed infinite Hamiltonian with summable hopping.
- The uniform energy gap for weakly coupled plaquettes on the square lattice was shown before in the public archive PROMETHEUS (21 December 2026).
- The search for earlier work was made on 24 December 2026 and was limited. No part of the proofs was checked by a proof assistant.

## How to run the programs (this does not verify the proofs)

The programs check finitely many inequalities about one square, one contact, one pair of extra sites and one magnet. That these imply the theorems is proved in the text, and this part has to be read.

| program | what it does | method |
|---|---|---|
| `plaquette_ball.py` | ground states, gap, and the second-order numbers X, v, a, w of one contact | ball arithmetic |
| `dimer_ball.py` | gap of the extra pair of sites and the sign of a' | ball arithmetic |
| `plaquette_integer.py` | part 1: ground states and both gaps again; part 2: X, v, a, w, a' again | part 1 exact integers; part 2 double precision only |
| `magnet_float.py`, `magnet_integer.py` | the bound 0.018 for the magnet in the section on layers | double precision with a margin; integers with directed rounding |
| `parameters.py` | arithmetic of the parameters of the tree; the estimate 10^(-250) | double precision, not part of the proof |
| `test_grains.py`, `test_electrons.py` | tests on small systems | double precision, not part of the proof |

The number a' has one certificate only, in ball arithmetic; the second program for it is in double precision.

    shasum -a 256 -c SHA256SUMS                          # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt  # numpy, scipy, python-flint; Python 3.12 or newer
    sh programs/verify_all.sh python3 /tmp/out           # two to five minutes, below 300 MB; last line: ALL PASSED

Controls with wrong data (U = 5, a bound for the magnet that is too large) must be refused; `verify_all.sh` checks this.
The logs were made with Python 3.12, numpy 2.5, scipy 1.18 and python-flint 0.9 on macOS (arm64). On another machine the last digits may differ. The paper compiles with `tectonic pair-order-repulsion-tree.tex`.

## Licence

Paper, programs and logs: CC BY 4.0, see `LICENSE`.
