# Machine-checked part (Lean 4 with Mathlib)

The 13 files in `PairOrder/` prove: for nearest-neighbour singlet pairs with any fixed phase in each direction (s-wave, d-wave, s + id, ...), in every dimension d >= 1, at every doping 0 < delta < 1, on tori with sides 2^m for all large m, the projected pair state with a fixed number of pairs has `<B+ B> >= a V^2` with an explicit a > 0.

| file | content |
|---|---|
| `Statement.lean` | the statement, with every definition in plain words: start here |
| `Final.lean` | the theorem `order_at_every_doping` |
| `Controls.lean` | `d_wave_order` (the d-wave state in Fock space, without any premise); no order at delta = 0; `#print axioms` |
| `Model.lean`, `Projected.lean`, `Fock.lean` | electrons, projection, pair creator; a model of the relations |
| `Core.lean`, `Bounds.lean`, `Limit.lean`, `Local.lean`, `Blocks.lean`, `Compare.lean`, `Boxes.lean` | the steps of the proof |

Order of compilation: Core, Model, Bounds, Projected, Fock, Limit, Local, Blocks, Compare, Boxes, Statement, Final, Controls (toolchain in `lean-toolchain`, Mathlib v4.35.0). No file contains `sorry`; the theorems use the axioms `propext`, `Classical.choice` and `Quot.sound` only. All 13 compiled files were also replayed through the kernel with `leanchecker`.

Not in Lean: pair functions of longer range, other sides of the torus, the limit function s(x), the numbers of the table, the capped state and the state with node lines (Theorem 4). The files were written by AI systems; no human specialist has read the statement.
