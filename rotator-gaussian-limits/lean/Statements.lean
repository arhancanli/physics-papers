import RotatorCurrents.Summary

/-! # What is proved, for a human reader

A finite graph has vertices `V`, edges `E₀` with ends `src e`, `tgt e` and couplings `b e`. The plane rotator on it has an angle `θ_x` at each vertex and the
density `exp (∑_e b_e cos (θ_{src e} - θ_{tgt e}))`; `p_x = exp (i θ_x)`. For integers `s_x` let `⟨s⟩` be the mean of `∏_x p_x ^ s_x`. Part 1 says this with
integrals, and says what the walk of a current is. Part 2 has the main theorems, with the numbers of the paper "Gaussian scaling limits of the
four-dimensional plane rotator, uniformly up to the critical point from below" (Lemma 3.6 is the defect of Wick's rule). Part 3 lists all
definitions, all theorems of the project and their axioms; `build.sh` compares the output with `axioms.txt`. -/

open Finset RotatorCurrents
open scoped Classical Nat
set_option format.width 150
set_option linter.unusedSectionVars false

section
variable {V E₀ : Type*} [Fintype V] [Fintype E₀] {src tgt : E₀ → V} {b : E₀ → ℝ}

/-- `⟨s⟩ = <∏ p_x ^ s_x>`; `G x y = <p_x p*_y>`; `T x y v = <p_x p_y (p*_v)²>`. -/
local notation "⟪" s "⟫ₛ" => corr src tgt b s
local notation "G" => fun x y => corr src tgt b (pt x - pt y)
local notation "T" => fun x y v => corr src tgt b (pt x + pt y - (2 : ℤ) • pt v)

/-! ## Part 1: what the symbols mean -/

/-- `pt x` is the unit charge at `x`. -/
theorem meaning_pt (x v : V) : pt x v = if v = x then 1 else 0 := rfl

/-- `⟨s⟩` is the mean of `∏ p_x ^ s_x` in the rotator model: an integral over all angles in `(0, 2π]`, divided by the integral of the density. -/
theorem meaning_corr (s : V → ℤ) : ((⟪s⟫ₛ : ℝ) : ℂ)
    = (∫ θ : V → ℝ, (Real.exp (∑ e, b e * Real.cos (θ (src e) - θ (tgt e))) : ℂ) * Complex.exp (Complex.I * ∑ v, (s v : ℂ) * (θ v : ℂ))
        ∂MeasureTheory.Measure.pi fun _ => MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)))
      / ∫ θ : V → ℝ, (Real.exp (∑ e, b e * Real.cos (θ (src e) - θ (tgt e))) : ℂ) * Complex.exp (Complex.I * ∑ v, ((0 : V → ℤ) v : ℂ) * (θ v : ℂ))
        ∂MeasureTheory.Measure.pi fun _ => MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)) :=
  (currents s).1

/-- The probability of an event `P` for the current of divergence `s`: multigraphs are sequences `f` of `n` edges of weight `∏ (b / 2) / n!`; `cfg` is the set of
pairs (orientation with divergence `s`, matching at every vertex outside `U`); `choicesOff` is the number of matchings, the same for all orientations. -/
theorem meaning_prob (U : Set V) (s : V → ℤ) (P : ∀ n, (Half (Fin n) → V) → (Half (Fin n) → Half (Fin n)) → Prop) :
    prob src tgt b U s P = (∑' n, ∑ f : Fin n → E₀, (∏ i, b (f i) / 2) / n ! *
        ((((cfg (posOf src tgt f) U s).filter fun c => P n (posOf src tgt f) c.2).card : ℝ) / choicesOff (posOf src tgt f) U s))
      / ∑' n, ∑ f : Fin n → E₀, (∏ i, b (f i) / 2) / n ! * ((orient (posOf src tgt f) s).card : ℝ) := rfl

/-- A pair `c = (a, π)` in `cfg pos U s`: the orientation `a` has the divergence `s` (out minus in); `π` is an involution of the half-edges that stays at the
vertex, pairs outgoing with incoming half-edges, pairs nothing at the vertices of `U`, and leaves free only half-edges of one sign at every other vertex. -/
theorem meaning_cfg {E : Type*} [Fintype E] (pos : Half E → V) (U : Set V) (s : V → ℤ) (c : (E → Bool) × (Half E → Half E)) :
    c ∈ cfg pos U s ↔ ((∀ h, c.2 (c.2 h) = h) ∧ (∀ h, pos (c.2 h) = pos h) ∧ (∀ h, c.2 h ≠ h → out c.1 (c.2 h) = !out c.1 h) ∧
      (∀ h, pos h ∈ U → c.2 h = h) ∧ ∀ h g, pos h ∉ U → pos g = pos h → c.2 h = h → c.2 g = g → out c.1 h = out c.1 g) ∧
      ∀ v, ∑ h with pos h = v, (if out c.1 h = true then (1 : ℤ) else -1) = s v := by
  rw [mem_cfg]
  exact ⟨fun ⟨h, k⟩ => ⟨⟨h.invol, h.same, h.sign, h.cut, h.maximal⟩, fun v => congrFun k v⟩,
    fun ⟨⟨h1, h2, h3, h4, h5⟩, k⟩ => ⟨⟨⟨h1, h2, h3⟩, h4, h5⟩, funext k⟩⟩

/-- The walk from `x` is the strand of a free half-edge at `x`: from a half-edge one goes to the other half of its edge, or to its partner in the matching.
`Meets pos π x v`: the walk visits `v`; `walkRange pos π x` is the set of the vertices that it visits. -/
theorem meaning_walk {E : Type*} [Fintype E] (pos : Half E → V) (π : Half E → Half E) (x v : V) :
    (Meets pos π x v ↔ ∃ h g, pos h = x ∧ π h = h ∧ pos g = v ∧ Relation.ReflTransGen (fun h g => g = (h.1, !h.2) ∨ g = π h) h g) ∧
      (v ∈ walkRange pos π x ↔ Meets pos π x v) :=
  ⟨Iff.rfl, mem_walkRange⟩

/-- The probability that two independent walks `x → y` and `z → t` have a common vertex. -/
theorem meaning_meet (x y z t : V) : meet src tgt b x y z t = ∑ A : Finset V, ∑ B : Finset V, if Disjoint A B then 0 else
    prob src tgt b ∅ (pt x - pt y) (fun _ pos π => walkRange pos π x = A) * prob src tgt b ∅ (pt z - pt t) fun _ pos π => walkRange pos π z = B := rfl

/-! ## Part 2: the main theorems. All couplings are `≥ 0`; the graph is any finite graph. -/

/-- **1 (Lemma 3.6). The defect of Wick's rule.** For `2k` different points
`0 ≤ ∑_σ ∏ G(x_i, y_σ(i)) - <∏ p_{x_i} p*_{y_i}> ≤ ∑_σ ∑_{i<j} P(the walks x_i → y_σ(i) and x_j → y_σ(j) meet) ∏ G(x_l, y_σ(l))`. -/
theorem main_wick (hb : ∀ e, 0 ≤ b e) {k : ℕ} {x y : Fin k → V} (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) :
    0 ≤ ∑ σ : Equiv.Perm (Fin k), ∏ i, G (x i) (y (σ i)) - ⟪∑ i, pt (x i) - ∑ i, pt (y i)⟫ₛ ∧
    ∑ σ : Equiv.Perm (Fin k), ∏ i, G (x i) (y (σ i)) - ⟪∑ i, pt (x i) - ∑ i, pt (y i)⟫ₛ
      ≤ ∑ σ : Equiv.Perm (Fin k), (∑ i, ∑ j, if i < j then meet src tgt b (x i) (y (σ i)) (x j) (y (σ j)) else 0) * ∏ i, G (x i) (y (σ i)) :=
  wick_defect hb hx hy hxy

/-- **2 (Lemma 3.6, four points).** Without probabilities. -/
theorem main_four (hb : ∀ e, 0 ≤ b e) {x z y t : V} (hxz : x ≠ z) (hxy : x ≠ y) (hxt : x ≠ t) (hzy : z ≠ y) (hzt : z ≠ t) (hyt : y ≠ t) :
    0 ≤ G x y * G z t + G x t * G z y - ⟪pt x + pt z - pt y - pt t⟫ₛ ∧
    G x y * G z t + G x t * G z y - ⟪pt x + pt z - pt y - pt t⟫ₛ ≤ ∑ v, (T x y v * T z t v + T x t v * T z y v) :=
  tree_bound_visits hb hxz hxy hxt hzy hzt hyt

/-- **3 (Lemma 3.2). Visits.** `G(x,y) P(the walk visits v) = <p_x p_y (p*_v)²>`. -/
theorem main_visits (hb : ∀ e, 0 ≤ b e) {x y v : V} (hxy : x ≠ y) (hx : x ≠ v) (hy : y ≠ v) :
    G x y * prob src tgt b ∅ (pt x - pt y) (fun _ pos π => Meets pos π x v) = T x y v :=
  lemma_two hb hxy hx hy

/-- **4 (Lemma 3.1, summed). The weight of a walk.** `Z_{x-y} P(the range of the walk has the property Q)` is a sum over walks, that is over multigraphs `g` with
orientation and matching that consist of one strand from `x` to `y`; the weight is `∏ (b / 2) / n!` times the sum over the rest of the current, in which a
vertex with `m` visits has the factor `k! / (m + k)!`, `k` half of the degree of the rest. -/
theorem main_weight (hb : ∀ e, 0 ≤ b e) {x y : V} (hxy : x ≠ y) (Q : Finset V → Prop) :
    Zc src tgt b (pt x - pt y) * prob src tgt b ∅ (pt x - pt y) (fun _ pos π => Q (walkRange pos π x))
      = ∑' n, ∑ g : Fin n → E₀, (∏ i, b (g i) / 2) / n ! * ((if Q (univ.image (posOf src tgt g)) then ((walks (posOf src tgt g) ∅ x y).card : ℝ) else 0)
          * ∑' m, ∑ f : Fin m → E₀, (∏ i, b (f i) / 2) / m ! * (((orient (posOf src tgt f) (0 : V → ℤ)).card : ℝ)
            * ∏ v, ((half (posOf src tgt f) v)! : ℝ) / ((half (posOf src tgt f) v + time (posOf src tgt g) ∅ v)! : ℝ))) :=
  walk_law hb (by simp) hxy (by simp) Q

/-- **5 (Lemmas 3.3 and 3.4). The rest of the current beside given walks.** `ZK K s` is the sum over currents with charges `s` beside walks with `K v` visits of `v`.
Walks without a common vertex attract each other; the sum over a further walk (or with any charges `s`) is at most `⟨s⟩` times the one without charges. -/
theorem main_beside (hb : ∀ e, 0 ≤ b e) (K : V → ℕ) :
    (∀ K' : V → ℕ, (∀ v, K v = 0 ∨ K' v = 0) → ZK src tgt b K 0 * ZK src tgt b K' 0 ≤ Zc src tgt b 0 * ZK src tgt b (K + K') 0) ∧
      ∀ s : V → ℤ, ZK src tgt b K s ≤ ⟪s⟫ₛ * ZK src tgt b K 0 :=
  ⟨fun _ hK => disjoint_walks hb hK, fun s => second_walk hb s K⟩

/-- **6 (Lemma 3.4 (ii), used). Cutting at the first visit of `v`**: the first part of the walk is distributed as under `P^{xv}`, up to the factor `G(v,y)`. -/
theorem main_cut (hb : ∀ e, 0 ≤ b e) {x y v : V} (hxy : x ≠ y) (hx : x ≠ v) (A : Finset V) :
    G x y * prob src tgt b ∅ (pt x - pt y) (fun _ pos π => Meets pos π x v ∧ walkRange pos (cutAt pos {v} π) x = A)
      ≤ G x v * prob src tgt b {v} (pt x - pt v) (fun _ pos π => walkRange pos π x = A) * G v y :=
  cut_at_first hb hxy hx A

/-- **7 (Lemma 3.7). Two visits.** `G(x,y) P(the walk visits u and, after its first visit of u, v) ≤ G(x,u) G(u,v) G(v,y)`. -/
theorem main_two_visits (hb : ∀ e, 0 ≤ b e) {x y u v : V} (hxy : x ≠ y) (hx : x ≠ u) (hy : u ≠ y) (huv : u ≠ v) (hyv : y ≠ v) :
    G x y * prob src tgt b ∅ (pt x - pt y) (fun _ pos π => MeetsAfter pos π x u v) ≤ G x u * (G u v * G v y) :=
  two_visits hb hxy hx hy huv hyv

/-- **8 (Lemma 3.8). First common vertex.** `onlyAt x z v` is the probability that independent walks `x → v`, `z → v`, stopped at `v`, have only `v` in common. -/
theorem main_first (hb : ∀ e, 0 ≤ b e) {x y z t : V} (hxy : x ≠ y) (hzt : z ≠ t) :
    G x y * G z t * meet src tgt b x y z t ≤ ∑ v, G x v * G v y * (G z v * G v t) * onlyAt src tgt b x z v :=
  first_common_vertex hb hxy hzt

/-- **9 (3.5). Bound by pairings** for different points, and `<p_x p_y (p*_v)²> ≤ G(x,v) G(v,y)`. -/
theorem main_pairings (hb : ∀ e, 0 ≤ b e) {k : ℕ} {x y : Fin k → V} (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) :
    ⟪∑ i, pt (x i) - ∑ i, pt (y i)⟫ₛ ≤ ∑ σ : Equiv.Perm (Fin k), ∏ i, G (x i) (y (σ i)) ∧ ∀ u w v : V, u ≠ w → u ≠ v → w ≠ v → T u w v ≤ G u v * G v w :=
  ⟨wick_upper hb x y hx hy hxy, fun _ _ _ h1 h2 h3 => V_le hb h1 h2 h3⟩

/-- **10 (I0). Ginibre**: all means are `≥ 0`, two of them are positively correlated, and they do not decrease when couplings grow. -/
theorem main_ginibre (hb : ∀ e, 0 ≤ b e) (s r : V → ℤ) : 0 ≤ ⟪s⟫ₛ ∧ 2 * (⟪s⟫ₛ * ⟪r⟫ₛ) ≤ ⟪s + r⟫ₛ + ⟪s - r⟫ₛ ∧
    ∀ b' : E₀ → ℝ, (∀ e, b e ≤ b' e) → ⟪s⟫ₛ ≤ corr src tgt b' s :=
  ⟨corr_nonneg hb s, ginibre hb s r, fun _ h => corr_mono hb h s⟩

/-- **11 (3.2). Two orientations of one multigraph are two independent currents.** -/
theorem main_two_currents (s₁ s₂ : V → ℤ) : ∑' n, ∑ f : Fin n → E₀, (∏ i, b (f i) / 2) / n ! *
    (((orient (posOf src tgt f) (s₁ + s₂)).card : ℝ) * (orient (posOf src tgt f) (s₁ - s₂)).card) = Zc src tgt b s₁ * Zc src tgt b s₂ :=
  identity_three_one s₁ s₂

end

section
variable {V E : Type*} [Fintype V] [Fintype E] {pos : Half E → V}

/-- **12 (Lemma 4.1). The strand meets `p` before `x`, and `x`**, for every multigraph. -/
theorem main_order {U : Set V} {s : V → ℤ} {i p x : V} (hp : p ∉ U) (hx : x ∉ U) (hi : i ∉ U) (hpx : p ≠ x) (sp : s p = 0) (sx : s x = 0) (si : s i = 1) :
    ((cfg pos U s).filter fun c => MeetsBefore pos c.2 i p x).card ≤ (orient pos (s - (2 : ℤ) • pt p + (2 : ℤ) • pt x)).card * choicesOff pos U s :=
  lemma_nine_a hp hx hi hpx sp sx si

/-- **13 (Lemma 5.1 (b)). The walk `X → O` visits `x`, but only between its first and its last visit of `B`**; `D` is the inner boundary of `B`. -/
theorem main_inside {X O x : V} (B D : Finset V) (hDB : D ⊆ B) (hD : ∀ h, pos h ∈ B → pos (opp h) ∉ B → pos h ∈ D) (hXO : X ≠ O) (hX : X ∉ B) (hO : O ∉ B)
    (hx : x ∉ B) (hXx : X ≠ x) (hOx : O ≠ x) :
    ((cfg pos ∅ (pt X - pt O)).filter fun c => Inside pos c.2 X O x B).card
      ≤ (∑ q ∈ D, (∑ p ∈ D.erase q, (orient pos (pt X + pt O - (2 : ℤ) • pt q - (2 : ℤ) • pt p + (2 : ℤ) • pt x)).card
          + 2 * (orient pos (pt X + pt O - (2 : ℤ) • pt q - (2 : ℤ) • pt q + (2 : ℤ) • pt x)).card)) * choicesOff pos ∅ (pt X - pt O) :=
  card_inside B D hDB hD hXO hX hO hx hXx hOx

end

section
variable {V E₀ : Type*} [Fintype V] [Fintype E₀] {src tgt : E₀ → V} {b : E₀ → ℝ}

/-- **14 (Lemma 2.1, planes through vertices). Reflection.** `θ` is a reflection of the graph (`ε` maps the edges to their mirror images, with equal couplings); `L` are
the vertices strictly on one side of the plane, the vertices of the plane are fixed, no edge crosses the plane. For `v`, `y` on the same side: `<p_X p_O p*_v p*_y>` does not
decrease when `y` is reflected, if `X`, `O` lie on the plane or are mirror images; and `G(v, θ y) ≤ G(v, y)`. -/
theorem main_reflection (hb : ∀ e, 0 ≤ b e) {θ : V → V} (hθ : ∀ v, θ (θ v) = v) {L : Set V} (hL : ∀ v ∈ L, θ v ∉ L) (cover : ∀ v, θ v = v ∨ v ∈ L ∨ θ v ∈ L)
    (ε : E₀ ≃ E₀) (hε : ∀ e, b (ε e) = b e ∧ (src (ε e) = θ (src e) ∧ tgt (ε e) = θ (tgt e) ∨ src (ε e) = θ (tgt e) ∧ tgt (ε e) = θ (src e)))
    (side : ∀ e, (src e ∈ L ∨ θ (src e) = src e) ∧ (tgt e ∈ L ∨ θ (tgt e) = tgt e) ∨ (θ (src e) ∈ L ∨ θ (src e) = src e) ∧ (θ (tgt e) ∈ L ∨ θ (tgt e) = tgt e))
    {v y : V} (hv : v ∈ L) (hy : y ∈ L) :
    (∀ X O : V, (θ X = X ∧ θ O = O ∨ θ X = O) → corr src tgt b (pt X + pt O - pt v - pt y) ≤ corr src tgt b (pt X + pt O - pt v - pt (θ y))) ∧
      corr src tgt b (pt v - pt (θ y)) ≤ corr src tgt b (pt v - pt y) :=
  reflection hb hθ hL cover ε hε side hv hy

end

section
variable {d M : ℕ}

/-- The box `Box d M` is `[-M, M]^d`; `Bonds d M` are the pairs of nearest neighbours, both orders, with the coupling `β / 2` each, so `β` for each bond; `mirror S` changes
the sign of the coordinates in `S`. -/
theorem meaning_box (β : ℝ) (s : Box d M → ℤ) :
    boxMean d M β s = corr (fun q : Bonds d M => q.1.1) (fun q : Bonds d M => q.1.2) (fun _ => β / 2) s ∧
      (∀ u w : Box d M, Nb u w ↔ ∑ k, |(u k : ℤ) - (w k : ℤ)| = 1) ∧
      ∀ (S : Finset (Fin d)) (w : Box d M) (k : Fin d), (mirror S w k : ℤ) = if k ∈ S then -(w k : ℤ) else (w k : ℤ) :=
  ⟨rfl, fun _ _ => Iff.rfl, mirror_val⟩

/-- **15 (Lemma 5.3). Symmetric ends**, in the box `[-M, M]^d`, every `d`, `M` and `β ≥ 0`: if `X` lies on a coordinate axis and `O = -X`, then
`<p_X p_O (p*_v)²> ≤ <p_X p_O p*_v p*_{-v}>`. -/
theorem main_symmetric {β : ℝ} (hβ : 0 ≤ β) (j : Fin d) {X : Box d M} (hX : ∀ k, k ≠ j → (X k : ℤ) = 0) (v : Box d M) :
    boxMean d M β (pt X + pt (mirror univ X) - (2 : ℤ) • pt v) ≤ boxMean d M β (pt X + pt (mirror univ X) - pt v - pt (mirror univ v)) :=
  symmetric_ends hβ j hX v

end

/-! ## Part 3: all definitions, all theorems, axioms -/

#print RotatorCurrents.Half
#print RotatorCurrents.opp
#print RotatorCurrents.out
#print RotatorCurrents.sg
#print RotatorCurrents.div
#print RotatorCurrents.pt
#print RotatorCurrents.Pairing
#print RotatorCurrents.Matching
#print RotatorCurrents.Conn
#print RotatorCurrents.orient
#print RotatorCurrents.cfg
#print RotatorCurrents.deg
#print RotatorCurrents.choices
#print RotatorCurrents.choicesOff
#print RotatorCurrents.cutAt
#print RotatorCurrents.Meets
#print RotatorCurrents.strands
#print RotatorCurrents.MeetsBefore
#print RotatorCurrents.LoopThrough
#print RotatorCurrents.flipped
#print RotatorCurrents.rev
#print RotatorCurrents.Good
#print RotatorCurrents.Through
#print RotatorCurrents.Inside
#print RotatorCurrents.posOf
#print RotatorCurrents.wt
#print RotatorCurrents.total
#print RotatorCurrents.Zc
#print RotatorCurrents.corr
#print RotatorCurrents.prob
#print RotatorCurrents.prob₂
#print RotatorCurrents.angles
#print RotatorCurrents.spinZ
#print RotatorCurrents.pairings
#print RotatorCurrents.half
#print RotatorCurrents.loc
#print RotatorCurrents.ZK
#print RotatorCurrents.time
#print RotatorCurrents.lift
#print RotatorCurrents.IsWalk
#print RotatorCurrents.walks
#print RotatorCurrents.walkRange
#print RotatorCurrents.EndsAt
#print RotatorCurrents.rangeLaw
#print RotatorCurrents.meet
#print RotatorCurrents.firstLaw
#print RotatorCurrents.firstPart
#print RotatorCurrents.onlyAt
#print RotatorCurrents.free
#print RotatorCurrents.MeetsAfter
#print RotatorCurrents.free_orient
#print RotatorCurrents.sheet
#print RotatorCurrents.foldSum
#print RotatorCurrents.Box
#print RotatorCurrents.Nb
#print RotatorCurrents.Bonds
#print RotatorCurrents.boxMean
#print RotatorCurrents.mirror

#check @meaning_pt
#print axioms meaning_pt
#check @meaning_corr
#print axioms meaning_corr
#check @meaning_prob
#print axioms meaning_prob
#check @meaning_cfg
#print axioms meaning_cfg
#check @meaning_walk
#print axioms meaning_walk
#check @meaning_meet
#print axioms meaning_meet
#check @main_wick
#print axioms main_wick
#check @main_four
#print axioms main_four
#check @main_visits
#print axioms main_visits
#check @main_weight
#print axioms main_weight
#check @main_beside
#print axioms main_beside
#check @main_cut
#print axioms main_cut
#check @main_two_visits
#print axioms main_two_visits
#check @main_first
#print axioms main_first
#check @main_pairings
#print axioms main_pairings
#check @main_ginibre
#print axioms main_ginibre
#check @main_two_currents
#print axioms main_two_currents
#check @main_order
#print axioms main_order
#check @main_inside
#print axioms main_inside
#check @main_reflection
#print axioms main_reflection
#check @meaning_box
#print axioms meaning_box
#check @main_symmetric
#print axioms main_symmetric

#check @RotatorCurrents.matchings
#print axioms RotatorCurrents.matchings
#check @RotatorCurrents.lemma_two_count
#print axioms RotatorCurrents.lemma_two_count
#check @RotatorCurrents.lemma_nine_a
#print axioms RotatorCurrents.lemma_nine_a
#check @RotatorCurrents.card_through
#print axioms RotatorCurrents.card_through
#check @RotatorCurrents.card_inside
#print axioms RotatorCurrents.card_inside
#check @RotatorCurrents.flip_bijection
#print axioms RotatorCurrents.flip_bijection
#check @RotatorCurrents.flip_good
#print axioms RotatorCurrents.flip_good
#check @RotatorCurrents.proposition_eight_e
#print axioms RotatorCurrents.proposition_eight_e
#check @RotatorCurrents.currents
#print axioms RotatorCurrents.currents
#check @RotatorCurrents.spin_integral
#print axioms RotatorCurrents.spin_integral
#check @RotatorCurrents.identity_three_one
#print axioms RotatorCurrents.identity_three_one
#check @RotatorCurrents.lemma_two
#print axioms RotatorCurrents.lemma_two
#check @RotatorCurrents.walk_order
#print axioms RotatorCurrents.walk_order
#check @RotatorCurrents.second_visits
#print axioms RotatorCurrents.second_visits
#check @RotatorCurrents.second_order
#print axioms RotatorCurrents.second_order
#check @RotatorCurrents.strand_start
#print axioms RotatorCurrents.strand_start
#check @RotatorCurrents.strand_end
#print axioms RotatorCurrents.strand_end
#check @RotatorCurrents.sum_visits
#print axioms RotatorCurrents.sum_visits
#check @RotatorCurrents.sum_visits_two
#print axioms RotatorCurrents.sum_visits_two
#check @RotatorCurrents.sum_through
#print axioms RotatorCurrents.sum_through
#check @RotatorCurrents.sum_inside
#print axioms RotatorCurrents.sum_inside
#check @RotatorCurrents.exists_end
#print axioms RotatorCurrents.exists_end
#check @RotatorCurrents.prob_mem
#print axioms RotatorCurrents.prob_mem
#check @RotatorCurrents.corr_zero
#print axioms RotatorCurrents.corr_zero
#check @RotatorCurrents.V_le
#print axioms RotatorCurrents.V_le
#check @RotatorCurrents.ginibre
#print axioms RotatorCurrents.ginibre
#check @RotatorCurrents.moving_leg
#print axioms RotatorCurrents.moving_leg
#check @RotatorCurrents.added_couplings
#print axioms RotatorCurrents.added_couplings
#check @RotatorCurrents.corr_mono
#print axioms RotatorCurrents.corr_mono
#check @RotatorCurrents.pairing_step
#print axioms RotatorCurrents.pairing_step
#check @RotatorCurrents.pairing_bound
#print axioms RotatorCurrents.pairing_bound
#check @RotatorCurrents.four_points
#print axioms RotatorCurrents.four_points
#check @RotatorCurrents.second_order_pairs
#print axioms RotatorCurrents.second_order_pairs
#check @RotatorCurrents.card_split
#print axioms RotatorCurrents.card_split
#check @RotatorCurrents.card_walk_split
#print axioms RotatorCurrents.card_walk_split
#check @RotatorCurrents.convolution
#print axioms RotatorCurrents.convolution
#check @RotatorCurrents.local_time
#print axioms RotatorCurrents.local_time
#check @RotatorCurrents.beside_a_walk
#print axioms RotatorCurrents.beside_a_walk
#check @RotatorCurrents.disjoint_walks
#print axioms RotatorCurrents.disjoint_walks
#check @RotatorCurrents.second_walk
#print axioms RotatorCurrents.second_walk
#check @RotatorCurrents.walk_split
#print axioms RotatorCurrents.walk_split
#check @RotatorCurrents.walk_law
#print axioms RotatorCurrents.walk_law
#check @RotatorCurrents.rangeLaw_sum
#print axioms RotatorCurrents.rangeLaw_sum
#check @RotatorCurrents.disjoint_pairings
#print axioms RotatorCurrents.disjoint_pairings
#check @RotatorCurrents.wick_upper
#print axioms RotatorCurrents.wick_upper
#check @RotatorCurrents.wick_defect
#print axioms RotatorCurrents.wick_defect
#check @RotatorCurrents.tree_bound
#print axioms RotatorCurrents.tree_bound
#check @RotatorCurrents.cut_at_first
#print axioms RotatorCurrents.cut_at_first
#check @RotatorCurrents.first_vertex
#print axioms RotatorCurrents.first_vertex
#check @RotatorCurrents.first_common_vertex
#print axioms RotatorCurrents.first_common_vertex
#check @RotatorCurrents.card_after
#print axioms RotatorCurrents.card_after
#check @RotatorCurrents.two_visits_V
#print axioms RotatorCurrents.two_visits_V
#check @RotatorCurrents.two_visits
#print axioms RotatorCurrents.two_visits
#check @RotatorCurrents.meet_visits
#print axioms RotatorCurrents.meet_visits
#check @RotatorCurrents.tree_bound_visits
#print axioms RotatorCurrents.tree_bound_visits
#check @RotatorCurrents.orient_double_le
#print axioms RotatorCurrents.orient_double_le
#check @RotatorCurrents.V_le_same
#print axioms RotatorCurrents.V_le_same
#check @RotatorCurrents.free_le
#print axioms RotatorCurrents.free_le
#check @RotatorCurrents.fold_count
#print axioms RotatorCurrents.fold_count
#check @RotatorCurrents.reflection
#print axioms RotatorCurrents.reflection
#check @RotatorCurrents.symmetric_ends
#print axioms RotatorCurrents.symmetric_ends
