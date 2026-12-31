/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.First

/-! # Two visits: the walk visits `u` and, after its first visit of `u`, the vertex `v` -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped Classical Nat

namespace RotatorCurrents

noncomputable section

section one_multigraph
variable {V E : Type*} [Fintype E] {pos : Half E → V} {a : E → Bool} {π : Half E → Half E} {x y u v : V}

/-- The matching without the pair `g`, `π g`. -/
def free (π : Half E → Half E) (g : Half E) : Half E → Half E := fun k => if k = g ∨ k = π g then k else π k

/-- The strand from `x` visits `u`, and after its first visit of `u` it visits `v`: `g` is the half-edge by which the strand arrives at `u` for the first
time, it goes on with `π g`, and the piece that starts with `π g` visits `v`. -/
def MeetsAfter (pos : Half E → V) (π : Half E → Half E) (x u v : V) : Prop :=
  ∃ h g k, pos h = x ∧ π h = h ∧ pos g = u ∧ Conn (cutAt pos {u} π) h g ∧ pos k = v ∧ Conn (free π g) (π g) k

/-- Without one pair a pairing is a pairing. -/
lemma free_pairing (hπ : Pairing pos a π) (g : Half E) : Pairing pos a (free π g) :=
  { invol := fun k => by
      unfold free
      by_cases c : k = g ∨ k = π g
      · simp [c]
      · rw [ite_eq_right c, ite_eq_right, hπ.invol]
        rintro (K | K)
        · exact c (Or.inr (by rw [← K, hπ.invol]))
        · exact c (Or.inl (by rw [← hπ.invol k, K, hπ.invol]))
    same := fun k => by unfold free; split_ifs <;> [rfl; exact hπ.same k]
    sign := fun k hk => by
      unfold free at hk ⊢
      split_ifs at hk ⊢ with c
      · exact absurd rfl hk
      · exact hπ.sign k hk }

set_option maxHeartbeats 800000 in
/-- Facts about the first part `p` of the strand and the rest. -/
lemma after_facts (p : E → Prop) (hxy : x ≠ y) (hx : x ≠ u) (hy : u ≠ y) (hc : (a, π) ∈ cfg pos ∅ (pt x - pt y))
    (hp : ∀ e, p e ↔ e ∈ trace pos (cutAt pos {u} π) x) {h g : Half E} (p1 : pos h = x) (p2 : π h = h) (p3 : pos g = u) (p4 : Conn (cutAt pos {u} π) h g) :
    (∀ k : Half E, p k.1 ↔ Conn (cutAt pos {u} π) h k) ∧ (∀ k : Half E, p k.1 → pos k = u → k = g) ∧ ¬p (π g).1 ∧
      Under Subtype.val (res p (cutAt pos {u} π)) (cutAt pos {u} π) ∧ Under Subtype.val (res (fun e => ¬p e) π) (free π g) ∧
      ((a ∘ Subtype.val, res p (cutAt pos {u} π)) ∈ walks (pos ∘ lift (Subtype.val : {e // p e} → E)) {u} x u) ∧
      ((a ∘ Subtype.val, res (fun e => ¬p e) π) ∈ cfg (pos ∘ lift (Subtype.val : {e // ¬p e} → E)) ∅ (pt u - pt y)) := by
  obtain ⟨hπ, hs⟩ := mem_cfg.1 hc
  simp only at hπ hs
  have hσ : Matching pos {u} a (cutAt pos {u} π) := by simpa using hπ.cutAt {u}
  have sx : (pt x - pt y : V → ℤ) x = 1 := by simp [pt, hxy]
  have h0 : cutAt pos {u} π h = h := by rw [cutAt_of_not (by simpa [p1] using hx), p2]
  have g0 : cutAt pos {u} π g = g := hσ.cut g p3
  have gh : g ≠ h := fun K => hx (by rw [← p1, ← p3, K])
  obtain ⟨h', q1, q2, q3, q4⟩ := free_one hσ (v := x) (by simpa using hx) (Or.inl (by rw [hs, sx]))
  obtain rfl := q4 h p1 h0
  have st : ∀ k : Half E, p k.1 ↔ Conn (cutAt pos {u} π) h k := fun k => by
    rw [hp, trace, mem_filter, strands_eq p1 h0 q4, mem_cls_edge, mem_cls]; simp
  have only : ∀ k : Half E, p k.1 → pos k = u → k = g := fun k hk hu =>
    Conn.end_unique hσ.invol h0 (hσ.cut k hu) g0 ((st k).1 hk) p4 (fun K => hx (by rw [← p1, ← hu, K])) gh
  have nfree : ∀ k : Half E, pos k = u → π k ≠ k := fun k hk => free_none hπ (v := u) (by simp) (by rw [hs]; simp [pt, hx.symm, hy]) hk
  have ng : ¬p (π g).1 := fun K => nfree g p3 (only _ K (by rw [hπ.same, p3]))
  have k1 : ∀ k : Half E, p k.1 → p (cutAt pos {u} π k).1 := fun k hk => (st _).2 (((st _).1 hk).trans (Conn.pi k))
  have S1 := under_res k1
  have pg : p g.1 := (st g).2 p4
  -- outside the first part only `π g` is matched with it
  have back : ∀ k : Half E, ¬p k.1 → p (π k).1 → k = π g := fun k hk K => by
    by_cases hu : pos k = u
    · rw [← only _ K (by rw [hπ.same, hu]), hπ.invol]
    · refine absurd ?_ hk
      have hu' : pos (π k) ≠ u := by rw [hπ.same]; exact hu
      have := k1 _ K
      rwa [cutAt_of_not (by simpa using hu'), hπ.invol] at this
  have S2 : Under Subtype.val (res (fun e => ¬p e) π) (free π g) := fun k => by
    have kg : lift Subtype.val k ≠ g := fun K => k.1.2 (by have := pg; rw [← K] at this; exact this)
    by_cases H : ¬p (π (lift Subtype.val k)).1
    · have kg' : lift Subtype.val k ≠ π g := fun K => H (by rw [K, hπ.invol]; exact pg)
      rw [res, dite_eq_left H, free, ite_eq_right (by simp [kg, kg'])]; rfl
    · have kg' : lift Subtype.val k = π g := back _ k.1.2 (not_not.1 H)
      rw [res, dite_eq_right H, free, ite_eq_left (Or.inr kg')]
  have F : Pairing pos a (free π g) := free_pairing hπ.toPairing g
  have cs : (a, cutAt pos {u} π) ∈ (cfg pos {u} (pt x - pt y)).filter fun c => EndsAt pos c.2 x u ∧ ∀ e, p e ↔ e ∈ trace pos c.2 x :=
    mem_filter.2 ⟨mem_cfg.2 ⟨hσ, hs⟩, ⟨h, g, p1, h0, p3, g0, gh, p4⟩, hp⟩
  obtain ⟨w1, w2⟩ := split_mem (U := {u}) (y := u) p (by simpa using hx) sx (Or.inl rfl) cs
  have d2 : div (pos ∘ lift (Subtype.val : {e // ¬p e} → E)) (a ∘ Subtype.val) = pt u - pt y := by
    have := (mem_cfg.1 w2).2
    simp only at this
    rw [this]; abel
  refine ⟨st, only, ng, S1, S2, w1, mem_cfg.2 ⟨{ F.pull Subtype.val_injective S2 with cut := fun k hk => absurd hk (by simp), maximal := fun k j _ hkj hk hj => ?_ }, d2⟩⟩
  have hk' := (S2.fix Subtype.val_injective).2 hk
  have hj' := (S2.fix Subtype.val_injective).2 hj
  have cases : ∀ k : Half {e // ¬p e}, free π g (lift Subtype.val k) = lift Subtype.val k → lift Subtype.val k = π g ∨ π (lift Subtype.val k) = lift Subtype.val k := fun k hk => by
    have kg : lift Subtype.val k ≠ g := fun K => k.1.2 (by have := pg; rw [← K] at this; exact this)
    unfold free at hk
    split_ifs at hk with c
    · exact Or.inl (c.resolve_left kg)
    · exact Or.inr hk
  have pu : pos (π g) = u := by rw [hπ.same, p3]
  have e : ∀ k : Half {e // ¬p e}, out (a ∘ Subtype.val) k = out a (lift Subtype.val k) := fun _ => rfl
  rw [e, e]
  rcases cases k hk' with h1 | h1 <;> rcases cases j hj' with h2 | h2
  · rw [h1, h2]
  · exact absurd h2 (nfree _ (hkj.trans (by rw [Function.comp_apply, h1, pu])))
  · exact absurd h1 (nfree _ (hkj.symm.trans (by rw [Function.comp_apply, h2, pu])))
  · exact hπ.maximal _ _ (by simp) hkj h1 h2

/-- The number of matched orientations with a given first part, by the first part and the rest. -/
theorem card_after (p : E → Prop) (hxy : x ≠ y) (hx : x ≠ u) (hy : u ≠ y) :
    ((cfg pos ∅ (pt x - pt y)).filter fun c => MeetsAfter pos c.2 x u v ∧ ∀ e, p e ↔ e ∈ trace pos (cutAt pos {u} c.2) x).card
      ≤ (walks (pos ∘ lift (Subtype.val : {e // p e} → E)) {u} x u).card
        * ((cfg (pos ∘ lift (Subtype.val : {e // ¬p e} → E)) ∅ (pt u - pt y)).filter fun c => Meets (pos ∘ lift (Subtype.val : {e // ¬p e} → E)) c.2 u v).card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun c => ((c.1 ∘ Subtype.val, res p (cutAt pos {u} c.2)), (c.1 ∘ Subtype.val, res (fun e => ¬p e) c.2))) ?_ ?_
  · rintro ⟨a, π⟩ hc
    obtain ⟨hc1, ⟨h, g, k, p1, p2, p3, p4, p5, p6⟩, hp⟩ := mem_filter.1 (mem_coe.1 hc)
    obtain ⟨_, _, ng, _, S2, w1, w2⟩ := after_facts p hxy hx hy hc1 hp p1 p2 p3 p4
    have hπ := (mem_cfg.1 hc1).1
    refine mem_coe.2 (mem_product.2 ⟨w1, mem_filter.2 ⟨w2, (⟨(π g).1, ng⟩, (π g).2), ?_⟩⟩)
    have e1 : lift Subtype.val ((⟨(π g).1, ng⟩, (π g).2) : Half {e // ¬p e}) = π g := rfl
    have p7 : Conn (free π g) (lift Subtype.val ((⟨(π g).1, ng⟩, (π g).2) : Half {e // ¬p e})) k := p6
    obtain ⟨k', e2, e3⟩ := Conn.down S2 p7
    refine ⟨k', by rw [Function.comp_apply, e1, hπ.same]; exact p3, (S2.fix Subtype.val_injective).1 ?_, by rw [Function.comp_apply, e2]; exact p5, e3⟩
    rw [e1]; simp [free]
  · rintro ⟨a, π⟩ hc ⟨a', π'⟩ hc' H
    obtain ⟨hc1, ⟨h, g, k, p1, p2, p3, p4, p5, p6⟩, hp⟩ := mem_filter.1 (mem_coe.1 hc)
    obtain ⟨hc1', ⟨h', g', k', p1', p2', p3', p4', p5', p6'⟩, hp'⟩ := mem_filter.1 (mem_coe.1 hc')
    obtain ⟨st, only, ng, S1, S2, w1, w2⟩ := after_facts p hxy hx hy hc1 hp p1 p2 p3 p4
    obtain ⟨st', only', ng', S1', S2', w1', w2'⟩ := after_facts p hxy hx hy hc1' hp' p1' p2' p3' p4'
    have hπ := (mem_cfg.1 hc1).1
    have hπ' := (mem_cfg.1 hc1').1
    simp only at p1 p2 p3 p4 p5 p6 p1' p2' p3' p4' p5' p6' hπ hπ' ng ng' S1 S1' S2 S2'
    have H1 : a ∘ (Subtype.val : {e // p e} → E) = a' ∘ Subtype.val := congrArg (fun q => q.1.1) H
    have H2 : res p (cutAt pos {u} π) = res p (cutAt pos {u} π') := congrArg (fun q => q.1.2) H
    have H3 : a ∘ (Subtype.val : {e // ¬p e} → E) = a' ∘ Subtype.val := congrArg (fun q => q.2.1) H
    have H4 : res (fun e => ¬p e) π = res (fun e => ¬p e) π' := congrArg (fun q => q.2.2) H
    have gg : g = g' := only' g ((st g).2 p4) p3
    subst gg
    -- `π g` is the free half-edge of the rest at `u`
    have pgg : π g = π' g := by
      obtain ⟨m, -, -, -, q⟩ := free_one (mem_cfg.1 w2).1 (v := u) (by simp) (Or.inl (by rw [(mem_cfg.1 w2).2]; simp [pt, hy]))
      have f1 : res (fun e => ¬p e) π (⟨(π g).1, ng⟩, (π g).2) = (⟨(π g).1, ng⟩, (π g).2) := (S2.fix Subtype.val_injective).1 (by
        rw [show lift Subtype.val ((⟨(π g).1, ng⟩, (π g).2) : Half {e // ¬p e}) = π g from rfl]; simp [free])
      have f2 : res (fun e => ¬p e) π' (⟨(π' g).1, ng'⟩, (π' g).2) = (⟨(π' g).1, ng'⟩, (π' g).2) := (S2'.fix Subtype.val_injective).1 (by
        rw [show lift Subtype.val ((⟨(π' g).1, ng'⟩, (π' g).2) : Half {e // ¬p e}) = π' g from rfl]; simp [free])
      rw [← H4] at f2
      have g1 := q (⟨(π g).1, ng⟩, (π g).2) (by change pos (π g) = u; rw [hπ.same, p3]) f1
      have g2 := q (⟨(π' g).1, ng'⟩, (π' g).2) (by change pos (π' g) = u; rw [hπ'.same, p3]) f2
      have := congrArg (lift (Subtype.val : {e // ¬p e} → E)) (g1.trans g2.symm)
      exact this
    refine Prod.ext (funext fun e => ?_) (funext fun k => ?_)
    · by_cases he : p e
      · exact congrFun H1 ⟨e, he⟩
      · exact congrFun H3 ⟨e, he⟩
    · change π k = π' k
      by_cases hk : p k.1
      · by_cases hu : pos k = u
        · rw [only k hk hu]; exact pgg
        · have e1 := S1 (⟨k.1, hk⟩, k.2)
          have e2 := S1' (⟨k.1, hk⟩, k.2)
          have e3 : lift Subtype.val ((⟨k.1, hk⟩, k.2) : Half {e // p e}) = k := rfl
          rw [e3, cutAt_of_not (by simpa using hu)] at e1 e2
          rw [← e1, ← e2, H2]
      · by_cases hg : k = π g
        · rw [hg, hπ.invol, pgg, hπ'.invol]
        · have kg : k ≠ g := fun K => hk (by rw [K]; exact (st g).2 p4)
          have e1 := S2 (⟨k.1, hk⟩, k.2)
          have e2 := S2' (⟨k.1, hk⟩, k.2)
          have e3 : lift Subtype.val ((⟨k.1, hk⟩, k.2) : Half {e // ¬p e}) = k := rfl
          rw [e3, free, ite_eq_right (by simp [hg, kg])] at e1
          rw [e3, free, ite_eq_right (by rw [← pgg]; simp [hg, kg])] at e2
          rw [← e1, ← e2, H4]

variable [Fintype V]

/-- The number of matchings of the whole is at least the one of the rest divided by the factor of the local time of the first part. -/
lemma after_weight (p : E → Prop) (hxy : x ≠ y) (hx : x ≠ u) (hy : u ≠ y) (huv : u ≠ v) (hyv : y ≠ v) :
    ((walks (pos ∘ lift (Subtype.val : {e // p e} → E)) {u} x u).card : ℝ)
        * ((cfg (pos ∘ lift (Subtype.val : {e // ¬p e} → E)) ∅ (pt u - pt y)).filter fun c => Meets (pos ∘ lift (Subtype.val : {e // ¬p e} → E)) c.2 u v).card
        / choicesOff pos ∅ (pt x - pt y)
      ≤ (walks (pos ∘ lift (Subtype.val : {e // p e} → E)) {u} x u).card
        * ((orient (pos ∘ lift (Subtype.val : {e // ¬p e} → E)) (pt u + pt y - (2 : ℤ) • pt v)).card
          * loc (half (pos ∘ lift (Subtype.val : {e // ¬p e} → E))) (time (pos ∘ lift (Subtype.val : {e // p e} → E)) {u})) := by
  by_cases w : (walks (pos ∘ lift (Subtype.val : {e // p e} → E)) {u} x u).card = 0
  · simp [w]
  by_cases o : ((cfg (pos ∘ lift (Subtype.val : {e // ¬p e} → E)) ∅ (pt u - pt y)).filter fun c => Meets (pos ∘ lift (Subtype.val : {e // ¬p e} → E)) c.2 u v).card = 0
  · rw [o]; simp only [Nat.cast_zero, mul_zero, zero_div]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (loc_nonneg _ _))
  obtain ⟨⟨a₁, π₁⟩, hc⟩ := card_ne_zero.1 w
  obtain ⟨⟨a₂, π₂⟩, hd⟩ := card_ne_zero.1 o
  have d1 : div _ a₁ = _ := (mem_cfg.1 (mem_filter.1 hc).1).2
  have d2 : div _ a₂ = _ := (mem_cfg.1 (mem_filter.1 hd).1).2
  have D : div pos (joinA p a₁ a₂) = pt x - pt y := by
    have A1 : joinA p a₁ a₂ ∘ Subtype.val = a₁ := funext fun e => by simp [joinA, e.2]
    have A2 : joinA p a₁ a₂ ∘ Subtype.val = a₂ := funext fun e => by simp [joinA, e.2]
    rw [div_split p, A1, A2, d1, d2]; abel
  have add : ∀ w, half (pos ∘ lift (Subtype.val : {e // ¬p e} → E)) w + time (pos ∘ lift (Subtype.val : {e // p e} → E)) {u} w ≤ half pos w := fun w => by
    have e1 := side_deg (pos := pos ∘ lift (Subtype.val : {e // p e} → E)) (a := a₁) (v := w)
    have e2 := side_div (pos := pos ∘ lift (Subtype.val : {e // p e} → E)) (a := a₁) (v := w)
    have e3 := side_deg (pos := pos ∘ lift (Subtype.val : {e // ¬p e} → E)) (a := a₂) (v := w)
    have e4 := side_div (pos := pos ∘ lift (Subtype.val : {e // ¬p e} → E)) (a := a₂) (v := w)
    have e5 := deg_split (pos := pos) p w
    rw [d1] at e2; rw [d2] at e4
    by_cases c1 : w = u
    · have : time (pos ∘ lift (Subtype.val : {e // p e} → E)) {u} w = 0 := by simp [time, c1]
      rw [this]; unfold half; omega
    · have t : time (pos ∘ lift (Subtype.val : {e // p e} → E)) {u} w = half (pos ∘ lift (Subtype.val : {e // p e} → E)) w := by simp [time, c1]
      have e6 : (pt x - pt u : V → ℤ) w = 0 ∨ (pt u - pt y : V → ℤ) w = 0 := by
        by_cases c2 : w = x
        · subst c2; exact Or.inr (by simp [pt, c1, hxy])
        · exact Or.inl (by simp [pt, c1, c2])
      rw [t]; unfold half
      rcases e6 with e6 | e6
      · rw [e6] at e2; omega
      · rw [e6] at e4; omega
  rw [card_visit hy huv hyv, choicesOff_half (fun w _ => unit_charge x y w hxy) D, choicesOff_half (fun w _ => unit_charge u y w hy) d2, Nat.cast_mul, mul_div_assoc, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  unfold loc
  rw [Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  simp only [Set.mem_empty_iff_false, not_false_eq_true, filter_true]
  refine prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.factorial_le (add w))

end one_multigraph

variable {V E₀ : Type*} [Fintype V] [Fintype E₀] {src tgt : E₀ → V} {b : E₀ → ℝ} {x y u v : V}

/-- No condition on the range. -/
def Any (_ : Finset V) : Prop := True

lemma any_true (A : Finset V) : Any A = True := rfl

/-- **Two visits** (Lemma 3.7), with `V(u,y;v)`: `G(x,y) P(ω visits u and, after its first visit of u, v) ≤ G(x,u) V(u,y;v)`. -/
theorem two_visits_V (hb : ∀ e, 0 ≤ b e) (hxy : x ≠ y) (hx : x ≠ u) (hy : u ≠ y) (huv : u ≠ v) (hyv : y ≠ v) :
    corr src tgt b (pt x - pt y) * prob src tgt b ∅ (pt x - pt y) (fun _ pos π => MeetsAfter pos π x u v)
      ≤ corr src tgt b (pt x - pt u) * corr src tgt b (pt u + pt y - (2 : ℤ) • pt v) := by
  have z0 := Zc_zero_pos (src := src) (tgt := tgt) hb
  have xu : x ∉ ({u} : Set V) := by simpa using hx
  have h1 : Zc src tgt b (pt x - pt y) * prob src tgt b ∅ (pt x - pt y) (fun _ pos π => MeetsAfter pos π x u v)
      ≤ total b fun _ g => (if Any (verts (posOf src tgt g)) then ((walks (posOf src tgt g) {u} x u).card : ℝ) else 0)
        * ZK src tgt b (0 + time (posOf src tgt g) {u}) (pt u + pt y - (2 : ℤ) • pt v) := by
    rw [Zc_mul_prob hb, ← walkJoint_total (src := src) (tgt := tgt) (b := b) (U := {u}) hx 0 Any (pt u + pt y - (2 : ℤ) • pt v)]
    have fin : Fine b fun n f => ∑ D : Finset (Fin n), walkJoint src tgt {u} x u 0 Any (pt u + pt y - (2 : ℤ) • pt v) {e // e ∈ D} {e // ¬e ∈ D}
        (f ∘ Subtype.val) (f ∘ Subtype.val) := walkJoint_fine hx _ _ _
    refine total_mono' hb (summable_total fun n f => ratio_abs f ∅ _ _) fin fun n f => ?_
    have h2 : ((cfg (posOf src tgt f) ∅ (pt x - pt y)).filter fun c => MeetsAfter (posOf src tgt f) c.2 x u v).card
        = ∑ D : Finset (Fin n), ((cfg (posOf src tgt f) ∅ (pt x - pt y)).filter fun c =>
          MeetsAfter (posOf src tgt f) c.2 x u v ∧ ∀ e, e ∈ D ↔ e ∈ trace (posOf src tgt f) (cutAt (posOf src tgt f) {u} c.2) x).card := by
      rw [card_eq_sum_card_fiberwise (f := fun c => trace (posOf src tgt f) (cutAt (posOf src tgt f) {u} c.2) x) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
      refine sum_congr rfl fun D _ => ?_
      rw [filter_filter]
      refine congrArg card (filter_congr fun c _ => and_congr_right fun _ => ?_)
      exact ⟨fun h e => by rw [h], fun h => by ext e; exact (h e).symm⟩
    rw [h2, Nat.cast_sum, sum_div]
    refine sum_le_sum fun D _ => ?_
    have h3 := card_after (pos := posOf src tgt f) (v := v) (fun e => e ∈ D) hxy hx hy
    have h4 := after_weight (pos := posOf src tgt f) (fun e => e ∈ D) hxy hx hy huv hyv
    refine le_trans (div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 ((card_filter_iff fun _ _ => Iff.rfl).trans_le h3)) (Nat.cast_nonneg _)) ?_
    rw [Nat.cast_mul]
    refine h4.trans (le_of_eq ?_)
    have p1 : posG src tgt (f ∘ (Subtype.val : {e // e ∈ D} → Fin n)) = posOf src tgt f ∘ lift Subtype.val := rfl
    have p2 : posG src tgt (f ∘ (Subtype.val : {e // ¬e ∈ D} → Fin n)) = posOf src tgt f ∘ lift Subtype.val := rfl
    unfold walkJoint
    rw [p1, p2, ite_eq_left (show Any _ from trivial), zero_add]
    congr!
  have h5 : total b (fun _ g => (if Any (verts (posOf src tgt g)) then ((walks (posOf src tgt g) {u} x u).card : ℝ) else 0)
        * ZK src tgt b (0 + time (posOf src tgt g) {u}) (pt u + pt y - (2 : ℤ) • pt v))
      ≤ corr src tgt b (pt u + pt y - (2 : ℤ) • pt v) * Zc src tgt b (pt x - pt u) := by
    have f1 := walk_fine (src := src) (tgt := tgt) hb (U := {u}) hx 0 (pt u + pt y - (2 : ℤ) • pt v) Any
    have f2 := walk_fine (src := src) (tgt := tgt) hb (U := {u}) hx 0 0 Any
    refine le_trans (total_mono' hb f1 ((f2.mul_left (corr src tgt b (pt u + pt y - (2 : ℤ) • pt v))).congr fun n => by
      rw [mul_sum]; exact sum_congr rfl fun f _ => mul_left_comm _ _ _) fun n g => ?_) ?_
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (second_walk hb _ _) (by split_ifs <;> positivity)
    · rw [total_smul]
      refine mul_le_mul_of_nonneg_left ?_ (corr_nonneg hb _)
      have := walk_law (src := src) (tgt := tgt) (b := b) hb xu hx (by simp) Any
      simp only [zero_add]
      rw [← this]
      exact mul_le_of_le_one_right (Zc_nonneg hb _) (prob_mem hb _ _ _).2
  unfold corr at h5 ⊢
  rw [div_mul_eq_mul_div, div_mul_div_comm, div_le_div_iff₀ z0 (by positivity)]
  have h6 := h1.trans h5
  rw [div_mul_eq_mul_div, le_div_iff₀ z0] at h6
  calc _ = (Zc src tgt b (pt x - pt y) * prob src tgt b ∅ (pt x - pt y) (fun _ pos π => MeetsAfter pos π x u v) * Zc src tgt b 0) * Zc src tgt b 0 := by ring
    _ ≤ (Zc src tgt b (pt u + pt y - (2 : ℤ) • pt v) * Zc src tgt b (pt x - pt u)) * Zc src tgt b 0 := mul_le_mul_of_nonneg_right h6 z0.le
    _ = _ := by ring

/-- **Two visits.** `G(x,y) P(ω visits u and, after its first visit of u, v) ≤ G(x,u) G(u,v) G(v,y)`. -/
theorem two_visits (hb : ∀ e, 0 ≤ b e) (hxy : x ≠ y) (hx : x ≠ u) (hy : u ≠ y) (huv : u ≠ v) (hyv : y ≠ v) :
    corr src tgt b (pt x - pt y) * prob src tgt b ∅ (pt x - pt y) (fun _ pos π => MeetsAfter pos π x u v)
      ≤ corr src tgt b (pt x - pt u) * (corr src tgt b (pt u - pt v) * corr src tgt b (pt v - pt y)) :=
  (two_visits_V hb hxy hx hy huv hyv).trans (mul_le_mul_of_nonneg_left (V_le hb hy huv hyv) (corr_nonneg hb _))

end

end RotatorCurrents
