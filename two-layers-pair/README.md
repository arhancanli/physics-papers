# Pairing of holes in two layers coupled by exchange only

Paper: `two-layers-pair.pdf` (source `two-layers-pair.tex`), version 2, 1 January 2027. Version 2: formal proof of Theorem 1 added (folder `lean`, Section 11 of the paper; for real hopping and on-site, exchange and density interactions in the layers); no theorem changed.

Two equal layers of interacting electrons are coupled by an antiferromagnetic exchange J S1.S2 on every rung, and no electron hops between them.

**Proved by hand**
1. Two extra holes, one in each layer, never cost more energy than twice one hole: 2E(N,N+1) >= E(N,N) + E(N+1,N+1), at every density, size and graph, for any time-reversal invariant interaction inside the layers, with explicit extra terms for spin and unequal filling, and in the same form at every temperature.
2. An exact formula for the difference as a sum of squares.
3. Among all pairs with one electron in each layer the singlet on a rung dominates.
4. For two holes in the undoped state (square lattice or ring, no exchange inside the layers) binding does not vanish as the size grows, for every J > 0.

**Proved with exact computer arithmetic.** For the same model on the square lattice the binding is at least 0.03 t for every J >= 0.6 t, and at least 0.30 t at J = t.

**Not proved.** Superconducting long-range order; a critical temperature; a size-independent binding at finite density of holes. Pairing inside one layer (for example d-wave) is not excluded. The theorems do not apply to the real nickelate La3Ni2O7, where charge crosses between the layers through a second orbital.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them.

## How to run the programs (this does not verify the proofs)

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3            # the checks, with controls that must fail, about one minute, up to 250 MB
    sh programs/verify.sh python3 limits     # also the small clusters of Section 8, less than a minute more

| program | what it does | arithmetic |
|---|---|---|
| `rules.py` | rules for pairing states (hop, repair, cost) | integers |
| `check_rules.py` | the rules against anticommuting electrons on 4, 6 and 8 rungs | integers |
| `one_hole.py` | lower bound for the energy of one hole; refuses an incomplete list of classes | exact fractions |
| `two_holes.py` | upper bound for the energy of two holes | exact integers; the weights come from floating point, any weights are allowed |
| `binding.py` | binding for every J >= 0.6 t, with two controls | exact fractions |
| `identities.py`, `uniform.py` | Theorems 1 to 3 and the steps of Theorem 5 on small systems | floating point |
| `sharp.py`, `limits.py` | one hole on 8 rungs; hopping and repulsion between the layers on 6 rungs | floating point |

Licence: CC BY 4.0, see `LICENSE`; the folder `lean` is under the Apache License 2.0, see `lean/LICENSE`.
