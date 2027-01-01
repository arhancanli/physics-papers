# Machine-checked part (Lean 4 with Mathlib)

Two theorems about projected pair states. No file contains `sorry`; the theorems use the axioms `propext`, `Classical.choice` and `Quot.sound` only (`Nodal/Axioms.lean` prints them). All 28 compiled files were also replayed in the kernel with `leanchecker`.

**1. The d-wave state with node lines, open number of electrons** (`PairOrder/Nodal/`, 15 files). For every mean doping 0 < delta < 1 and every lam > 0 there are eps, m > 0 and L_0 (the proof takes L_0 = 2000) such that for all even L >= L_0, every gap D > 0 and every real band energy with lam * max E <= D: a fugacity with mean number (1 - delta) L^2 exists, and for each such fugacity the projected state is not zero and has `Re <A+> >= m L^2` and `<A+ A> >= (m L^2)^2`. The L x L torus is periodic in one direction and antiperiodic in the other.

**2. Nearest-neighbour pairs, fixed number** (`PairOrder/`, 13 files). For nearest-neighbour singlet pairs with any fixed phase in each direction (s-wave, d-wave, s + id, ...), in every dimension d >= 1, at every doping 0 < delta < 1, on tori with sides 2^m for all large m, the projected pair state has `<B+ B> >= a V^2` with an explicit a > 0.

| file | content |
|---|---|
| `Nodal/Statement.lean` | statement 1, with every definition in plain words: start here |
| `Nodal/Final.lean` | the theorem `nodal_order` |
| `Nodal/Controls.lean` | `nodal_order_fock` (no premise); `number_lt` (no such state at delta = 0); `grid_polarised` (the grid lemma is false without the spin) |
| `Nodal/Singlet.lean`, `Nodal/Grid.lean`, `Nodal/Field.lean` | the singlet identity, the grid lemma, the bound in momentum space (`field_le`) |
| `Nodal/Waves.lean`, `Nodal/Modes.lean`, `Nodal/Bcs.lean`, `Nodal/Count.lean` | plane waves, momentum modes, the BCS product state, the number of momenta near the node lines |
| `Nodal/Order.lean`, `Nodal/Half.lean`, `Nodal/Number.lean` | order at a given fugacity (`order_at`), half filling, bound and existence of the fugacity |
| `Nodal/Kernel.lean` | `singlet_kernel`, a general form of the bound for other sets of momenta |
| `Statement.lean` | statement 2, with every definition in plain words |
| `Final.lean` | the theorem `order_at_every_doping` |
| `Controls.lean` | `d_wave_order` (the d-wave case in Fock space, no premise); no order at delta = 0 |
| `Model.lean`, `Projected.lean`, `Fock.lean` | electrons, projection, pair creator; a model of the relations |
| `Core.lean`, `Bounds.lean`, `Limit.lean`, `Local.lean`, `Blocks.lean`, `Compare.lean`, `Boxes.lean` | the steps of the proof of statement 2 |

Order of compilation: Core, Model, Bounds, Projected, Fock, Limit, Local, Blocks, Compare, Boxes, Statement, Final, Controls, then Nodal/ with Grid, Singlet, Statement, Waves, Bcs, Field, Modes, Count, Order, Half, Number, Final, Kernel, Controls, Axioms (toolchain in `lean-toolchain`, Mathlib v4.35.0). Each file is compiled with `lean --root=. -o OUT/PairOrder/NAME.olean PairOrder/NAME.lean`, with Mathlib and OUT on `LEAN_PATH`; none needs more than 1 GB.

Not in Lean: the nodal state at fixed number, pair functions of longer range at fixed number, other sides of the torus in statement 2, the limit function s(x), the numbers of the table, the capped state. The files were written by AI systems; no human specialist has read the statements.
