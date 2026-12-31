# Currents of the plane rotator, checked in Lean 4

Formal proofs of lemmas on finite graphs from the paper "Gaussian scaling limits of the four-dimensional plane rotator, uniformly up to the critical point from below", version 2: most
of Section 3 (weights of walks, the defect of Wick's rule), Lemmas 2.1 and 5.3 (reflections), and the counts and probabilities of Sections 4 and 5, on every finite graph with couplings `>= 0`.

**The theorems of the paper on scaling limits are NOT proved here.** What is missing is listed below.

**Main theorem (`wick_defect`, Lemma 3.6).** For `2k` different vertices, `0 <= sum over pairings of products of G - <product of the 2k spins> <= sum over pairings,
sum over pairs i < j of P(the walks i and j have a common vertex) * product of G`.

Start with `Statements.lean`: the definitions in plain words and fifteen theorems. `axioms.txt` is its output: all definitions, statements and axioms.

| paper | theorem in Lean (file) | differences between the statements |
|---|---|---|
| means are ratios of sums over currents (Section 3.1) | `currents`, `spin_integral` (Summary, Spin) | multigraphs are sequences of `n` labelled edges of weight `prod (b/2)/n!`; the grouping by multiplicities is not formalised |
| (3.1) number of matchings | `matchings` (Count) | also for charges beyond 1 |
| (3.2) two orientations = two currents | `identity_three_one` (Product) | for `s - s'` even |
| (I0) Ginibre's inequality | `ginibre`, `corr_mono` (Ginibre, Mono) | none |
| Lemma 2.1 reflection, (i) and (ii) | `reflection` (Reflect) | weaker: only planes that no bond crosses, `y_j = c` and `y_j +- y_k = c` with an integer `c`, NOT the planes `c + 1/2` between vertices; more general: any finite graph with such a reflection. Another proof, by counting orientations |
| Lemma 3.1 (i) weight of a walk | `walk_split`, `walk_law` (Walk), `card_split` (Split) | weaker: summed over all walks whose set of vertices has a given property; the factor `k!/(m+k)!` itself, not its integral over `r`. A local time `K` may be given before, so several walks are covered one after the other |
| Lemma 3.2 visits | `lemma_two`, `lemma_two_count` (Series, Visit) | open walks only |
| Lemma 3.3 disjoint walks | `disjoint_walks` (LocalTime) | for local times with disjoint supports instead of walks. Proof without derivatives: `Z(b+c)Z(b+d) <= Z(b+c+d)Z(b)` |
| Lemma 3.4 (i) sum over the last walk | `second_walk`, `beside_a_walk` (LocalTime) | weaker: the bound, for all second walks together (and for every charge `s`); not the formula with reduced couplings |
| Lemma 3.4 (ii) first part of a walk | `cut_at_first` (First) | weaker: the bound, for all second parts together |
| Lemma 3.5 Gaussian bounds | `wick_upper`, `pairing_bound`; `V_le`, `V_le_same` (Tree, Pairings; Ginibre, Double) | first bound weaker: for distinct points only |
| **Lemma 3.6** defect in Wick's rule, `2k` points | **`wick_defect`** (Tree) | none |
| Lemma 3.6, `k = 2` | `tree_bound` (Tree), `tree_bound_visits` (Four) | none |
| Lemma 3.7 two visits | `two_visits` (After) | weaker: `u` different from `x` and `y`, `v` from `y`; stronger form `two_visits_V` with `V(u,y;v)` in place of `G(u,v)G(v,y)` |
| Lemma 3.8 first common vertex | `first_common_vertex` (First) | none |
| Lemma 3.9 moving a leg by Schwarz | `moving_leg` (Ginibre) | different: the six-point function itself, not its bound by three terms |
| Lemma 4.1 strand meets `p` before `x` | `lemma_nine_a` (Order, Twice) | the strand starts at a source of charge 1 |
| Section 4 (a), (b) | `second_visits`, `second_order`, `second_order_pairs` (Law, Wick) | none |
| Section 4 (d) | `flip_bijection`, `flip_good` (Mixing) | weaker: the bijection and what it does to each edge, not the formula for the means |
| Section 4 (e), strands of `x` and `0` | `strand_start`, `strand_end` (Ends) | stronger: factor 1 instead of 2 |
| Section 4 (e), loops and arcs | `proposition_eight_e` (Pieces) | weaker: the count only, with factor 1; the paper has 1/2 |
| Lemma 5.1 (a) | `card_through` (NineB) | stronger: a larger event, and `Q` any set without `v, x, X, O` |
| Lemma 5.1 (b) | `card_inside` (NineC) | none; `B` any set, `D` its inner boundary |
| Lemma 5.2 (i) to (vi) | `sum_visits`, `sum_visits_two`, `sum_through`, `sum_inside` (Law, Ten) | the law of the sum of the two currents is defined by (5.1) |
| Lemma 5.3 symmetric ends | `symmetric_ends` (Symmetric) | box `[-M,M]^d`, every `d`, centre `0` |

Some names of theorems and files (`lemma_two`, `lemma_nine_a`, `NineB`, `Ten`, `proposition_eight_e`, `identity_three_one`) come from the numbers in a draft. The table and the comments in the files
have the numbers of the paper.

**Not checked in Lean:** Theorems 1, 2 and 3 and everything in Sections 6 to 9; closed walks (Lemma 3.1 (ii), the last statement of Lemma 3.2, `u = y` in Lemma 3.7); coinciding points in the
pairing bound; reflections in planes between vertices, and so (I2) as a whole; reflection positivity; the infrared bound (I1); the sliding scale (I3); Lemmas 2.2, 2.3 and 3.10; Proposition 4.2
itself with its choice of scales; infinite volume and every other limit.

## How to read it

* `Half E = E × Bool`: the two halves of the labelled edges `E`; `pos` says at which vertex a half-edge lies. A multigraph is the function `pos`.
* An orientation is a function `a : E → Bool`; `div pos a v` is out minus in; `orient pos s` is the set of orientations with divergence `s`.
* `Matching pos U a π`: `π` is an involution of the half-edges that keeps the vertex and pairs outgoing with incoming ones; maximal at the vertices outside `U`,
  no pairs at the vertices of `U`. Fixed points are the half-edges that stay free.
* `Conn π h g`: `h` and `g` lie on the same strand, arc or loop. `Meets pos π x v`: the strand from `x` visits `v`. `MeetsBefore pos π i p x`: the strand from `i` visits
  `p` before its first visit of `x`, and visits `x`.
* A multigraph with `n` edges on a graph with edges `E₀` is a sequence `f : Fin n → E₀` of weight `∏ (b (f i) / 2) / n!`. The sequences with multiplicities `S_e` together
  have the weight `∏ (b_e / 2)^{S_e} / S_e!` of the paper; this grouping is not formalised.
* `half pos v` is half of the degree, rounded up; `ZK K s` is the sum over currents with charges `s` in which every vertex has the factor `k! / (k + K v)!`: the rest of the
  current beside a walk with `K v` visits of `v`. `walks pos U x y`: matched orientations that consist of one strand from `x` to `y`.
* `walkRange pos π x`: the set of vertices of the walk from `x`. `meet x y z t`: probability that independent walks `x → y`, `z → t` have a common vertex.
  `MeetsAfter pos π x u v`: the walk from `x` visits `u` and, after its first visit of `u`, `v`. `onlyAt x z v`: `Q_v(x,z)` of Lemma 3.8; the walk `x → v` stopped at its first visit of `v` is the
  strand from `x` when `v` is left unmatched.
* `prob` is a quotient of two sums. `prob_mem`: it lies between 0 and 1; `rangeLaw_sum`: the law of the walk from `x` to `y` has total mass 1 unless `G(x,y) = 0`.

## How to check it

`sh build.sh` compiles the files, compares all definitions, statements and axioms with `axioms.txt` and runs the control; `sh recheck.sh` replays every
declaration through the kernel and runs the second checker nanoda. Lean 4.35.0, Mathlib v4.35.0. In `Control.lean` seven changed statements must be refused; a refusal says that the proof does not fit, not
that the changed statement is false.

All proofs were written by AI. That the statements say the same as the paper was read by AI systems only; no human specialist has read them.
