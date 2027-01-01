# Long-range order of electron pairs from exchange between two layers, at a small fixed hopping in a designed lattice model

Paper: `pairs-from-exchange-between-layers.pdf` (source `.tex`), 1 January 2027.

**The question.** Two layers of electrons lie on top of each other. Electrons hop inside the layers only. An antiferromagnetic exchange J ties the two sites above each other (a rung) and binds two electrons to a pair. Do the pairs move in step in the ground state, when the hopping t is fixed and the crystal becomes large?

**What is proved.**
- For one designed three-dimensional model of this kind: yes, with explicit numbers. Examples: every 0 < t <= J/2000 for an on-site repulsion 0 <= U <= J/4, every 0 < t <= J/3000 for 0 <= U <= 3J/4. The table in the paper has eight cases, each with a lower bound on the order; the largest hopping in it is J/1600 at U = 0, and this case has the least room.
- The order is off-diagonal long-range order of the singlet pairs on the rungs, as a mean over the whole volume, in the average over the ground states with one electron per site.
- For equal rungs without flux, one electron per rung and every U > -3J/4, in the limit t -> 0 at fixed volume: the pairs form a spin-1/2 magnet with the anisotropy D(U) = 1 - 3J/(8U+12J), between 1/2 and 1, and they have long-range order.

**What is designed.** Flux pi through every square of the lattice; rung energies that alternate and must lie in a given narrow window (an interval, not a point); an exchange thousands of times larger than the hopping; the pairing is put in through J.

**What is not shown.** Anything at positive temperature, at other densities, without flux or for equal rungs at fixed t; a bound for every single pair of rungs; a stiffness or a Meissner effect; the size from which on the bounds hold; anything about a real material.

The proofs in this paper were made by AI systems; no human specialist has checked them.

## Programs

| file | content | kind |
|---|---|---|
| `programs/chain_a.py` (uses `cube_energy.py`) | norms and all estimates of the first theorem | certified: exact rationals and interval arithmetic (mpmath) |
| `programs/chain_b.py proof` | the same, written separately from a second derivation, and the second theorem | certified: exact rationals and ball arithmetic (python-flint) |
| `programs/chain_b.py tables` | size of the errors, margins, largest windows | computed |
| `programs/small_lattices.py` | two rungs and a ring of four rungs, exact diagonalisation | computed (floating point), a test of the lemmas |
| `programs/chain_c.py` | a third evaluation of all cases, and how much larger every error may be | computed (ball arithmetic, one series tail estimated) |
| `programs/ring_of_four.py` | ring of four rungs with flux pi: every lemma on the dressed pair operator against exact diagonalisation | computed (floating point) |

`./verify.sh` runs `chain_b.py proof`, `chain_a.py` on the worst interval of U of every row, `chain_c.py`, `small_lattices.py` and `ring_of_four.py` (about two to three minutes). `./verify.sh --full` runs `chain_a.py` on all intervals (about four to six minutes, up to 300 MB of memory). Set `PYTHON` to an interpreter with numpy, scipy, mpmath and python-flint. `logs/` has the output of complete runs.

Controls that must fail, and do: t = J/1200; a window of 0.3 K; the plain pair operator without dressing; D > 1; every norm lowered by 0.002.

Quoted without proof: one theorem on reflection positivity (Gaussian domination), from the folder `pair-order-triangles` of the same repository.
