/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.Loop
import KagomeFront.LegalList

/-! # Lemma 7.4, every plan that can be reached, with the price

`Rel` and the lemmas of `LegalList` with the price `p` of the first run (cost + allowance of its start and length) in place of its cost: `Rel.cost`, `Rel.tip` say that the last plan costs at most the
price of the plan of the picture. -/

namespace KagomeFront.Cost.Priced

variable {w : List ℕ} {p : Bool → Fin 6 → ℕ → ℕ} {c : ℕ}

/-- price of a plan: only the first run has an allowance -/
def planP (w : List ℕ) (p : Bool → Fin 6 → ℕ → ℕ) (x : Fin 6) (b : ℕ) (l : List ℕ) : ℕ := p l.isEmpty x b + rest w l

theorem plan_le (G : LoopP w p) (x : Fin 6) (b : ℕ) (l : List ℕ) : plan w x b l ≤ planP w p x b l := Nat.add_le_add_right (G.own _ x b) _

theorem merge1 (G : LoopP w p) {x : Fin 6} {Λ Q : ℕ} (r : List ℕ) (h1 : 1 ≤ Λ) (h2 : x.val = 1 → 2 ≤ Λ) (h3 : 2 ≤ Q) : planP w p 1 (Λ + Q) r ≤ planP w p x Λ (Q :: r) := by
  have := G.merge r.isEmpty x Λ Q h1 h2 h3
  change p r.isEmpty 1 (Λ + Q) + rest w r ≤ p false x Λ + (X w r.isEmpty 1 Q + rest w r)
  omega

theorem deep (G : LoopP w p) : ∀ (pre : List ℕ) (x : Fin 6) (Λ q : ℕ) (r : List ℕ), 1 ≤ Λ → (x.val = 1 → 2 ≤ Λ) → (∀ p ∈ pre ++ q :: r, 2 ≤ p) →
    ∃ Λ', planP w p 1 Λ' r ≤ planP w p x Λ (pre ++ q :: r) ∧ q + Λ ≤ Λ' := by
  intro pre
  induction pre with
  | nil => intro x Λ q r h1 h2 h3; exact ⟨Λ + q, merge1 G r h1 h2 (h3 q (by simp)), by omega⟩
  | cons p pre ih =>
    intro x Λ q r h1 h2 h3
    have p2 := h3 p (by simp)
    obtain ⟨Λ', a1, a2⟩ := ih 1 (Λ + p) q r (by omega) (by omega) (fun p' hp => h3 p' (List.mem_cons_of_mem _ hp))
    exact ⟨Λ', a1.trans (merge1 G _ h1 h2 p2), by omega⟩

/-- **The form of every plan that can be reached.** -/
def Rel (w : List ℕ) (p : Bool → Fin 6 → ℕ → ℕ) (c : ℕ) (x₀ : Fin 6) (ex : ℕ) (l : List ℕ) : Prop :=
  ∃ (x : Fin 6) (Λ : ℕ) (r : List ℕ) (s : ℕ), planP w p x Λ r ≤ c ∧ 1 ≤ Λ ∧ (x.val = 1 → 2 ≤ Λ) ∧ (∀ q ∈ r, 2 ≤ q) ∧
    ((x = x₀ ∧ l = (Λ + ex) :: r) ∨ (∃ b, 1 ≤ b ∧ b + s ≤ Λ ∧ (x.val = 1 ∨ b < Λ ∨ r = []) ∧ l = b :: addTo s r) ∨ ∃ K, 2 ≤ K ∧ K + s + 3 ≤ Λ ∧ l = 1 :: K :: addTo s r)

theorem big_add {r : List ℕ} (s : ℕ) (H : ∀ q ∈ r, 2 ≤ q) : ∀ q ∈ addTo s r, 2 ≤ q := by
  cases r with
  | nil => exact H
  | cons p r =>
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · have := H p List.mem_cons_self; omega
    · exact H q (List.mem_cons_of_mem _ hq)

theorem Rel.big {x₀ : Fin 6} {ex : ℕ} {l : List ℕ} (H : Rel w p c x₀ ex l) : ∀ q ∈ l.tail, 2 ≤ q := by
  obtain ⟨x, Λ, r, s, -, -, -, h4, h | ⟨b, -, -, -, h⟩ | ⟨K, k, -, h⟩⟩ := H
  · rw [h.2]; exact h4
  · rw [h]; exact big_add s h4
  · rw [h]; intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact k
    · exact big_add s h4 q hq

/-- what a location behind the first ray gives -/
theorem behind_first (G : LoopP w p) {x : Fin 6} {Λ s q : ℕ} {r pre l' : List ℕ} (h0 : planP w p x Λ r ≤ c) (h1 : 1 ≤ Λ) (h2 : x.val = 1 → 2 ≤ Λ) (h3 : ∀ q ∈ r, 2 ≤ q) (h4 : s + 1 ≤ Λ)
    (e : addTo s r = pre ++ q :: l') : ∃ Λ', planP w p 1 Λ' l' ≤ c ∧ q + 1 ≤ Λ' ∧ 2 ≤ Λ' ∧ ∀ q ∈ l', 2 ≤ q := by
  cases r with
  | nil => cases pre <;> cases e
  | cons Q r =>
    have Q2 := h3 Q List.mem_cons_self
    cases pre with
    | nil =>
      obtain ⟨e1, e2⟩ := List.cons.inj e
      subst e2
      exact ⟨Λ + Q, (merge1 G _ h1 h2 Q2).trans h0, by omega, by omega, fun q hq => h3 q (List.mem_cons_of_mem _ hq)⟩
    | cons p pre =>
      obtain ⟨-, e2⟩ := List.cons.inj e
      subst e2
      obtain ⟨Λ', a1, a2⟩ := deep G (Q :: pre) x Λ q l' h1 h2 h3
      have := h3 q (by simp)
      exact ⟨Λ', a1.trans h0, by omega, by omega, fun p hp => h3 p (by simp [hp])⟩

theorem near (G : LoopP w p) {x₀ : Fin 6} {ex κ q : ℕ} {l pre l' : List ℕ} (H : Rel w p c x₀ ex l) (el : l = pre ++ q :: l') (k0 : pre = [] → κ + ex ≤ q) (k1 : κ ≤ q + 1) :
    (∃ (x : Fin 6) (Λ : ℕ) (r : List ℕ) (s : ℕ), planP w p x Λ r ≤ c ∧ 1 ≤ Λ ∧ (x.val = 1 → 2 ≤ Λ) ∧ (∀ q ∈ r, 2 ≤ q) ∧ l' = addTo s r ∧ κ + s ≤ Λ) ∨
      (κ ≤ 1 ∧ ∃ (x : Fin 6) (Λ : ℕ) (r : List ℕ) (s K : ℕ), planP w p x Λ r ≤ c ∧ 1 ≤ Λ ∧ (x.val = 1 → 2 ≤ Λ) ∧ (∀ q ∈ r, 2 ≤ q) ∧ l' = K :: addTo s r ∧ 2 ≤ K ∧ K + s + 3 ≤ Λ) := by
  obtain ⟨x, Λ, r, s, h0, h1, h2, h3, h | ⟨b, b1, b2, b3, h⟩ | ⟨K, k2, k3, h⟩⟩ := H
  · rw [el] at h
    cases pre with
    | nil =>
      obtain ⟨e1, e2⟩ := List.cons.inj h.2
      have := k0 rfl
      exact Or.inl ⟨x, Λ, r, 0, h0, h1, h2, h3, by rw [addTo_zero, e2], by omega⟩
    | cons p pre =>
      obtain ⟨-, e2⟩ := List.cons.inj h.2
      obtain ⟨Λ', a1, a2, a3, a4⟩ := behind_first G (s := 0) h0 h1 h2 h3 h1 (by rw [addTo_zero, ← e2]; rfl)
      exact Or.inl ⟨1, Λ', l', 0, a1, by omega, fun _ => a3, a4, (addTo_zero _).symm, by omega⟩
  · rw [el] at h
    cases pre with
    | nil =>
      obtain ⟨e1, e2⟩ := List.cons.inj h
      have := k0 rfl
      exact Or.inl ⟨x, Λ, r, s, h0, h1, h2, h3, e2, by omega⟩
    | cons p pre =>
      obtain ⟨-, e2⟩ := List.cons.inj h
      obtain ⟨Λ', a1, a2, a3, a4⟩ := behind_first G (s := s) h0 h1 h2 h3 (by omega) e2.symm
      exact Or.inl ⟨1, Λ', l', 0, a1, by omega, fun _ => a3, a4, (addTo_zero _).symm, by omega⟩
  · rw [el] at h
    cases pre with
    | nil =>
      obtain ⟨e1, e2⟩ := List.cons.inj h
      have := k0 rfl
      exact Or.inr ⟨by omega, x, Λ, r, s, K, h0, h1, h2, h3, e2, k2, k3⟩
    | cons p pre =>
      obtain ⟨-, e2⟩ := List.cons.inj h
      cases pre with
      | nil =>
        obtain ⟨e3, e4⟩ := List.cons.inj e2
        exact Or.inl ⟨x, Λ, r, s, h0, h1, h2, h3, e4, by omega⟩
      | cons p' pre =>
        obtain ⟨-, e4⟩ := List.cons.inj e2
        obtain ⟨Λ', a1, a2, a3, a4⟩ := behind_first G (s := s) h0 h1 h2 h3 (by omega) e4.symm
        exact Or.inl ⟨1, Λ', l', 0, a1, by omega, fun _ => a3, a4, (addTo_zero _).symm, by omega⟩

theorem Rel.slid (G : LoopP w p) {x₀ : Fin 6} {ex κ q : ℕ} {l pre l' l₂ : List ℕ} (H : Rel w p c x₀ ex l) (el : l = pre ++ q :: l') (k0 : pre = [] → κ + ex ≤ q) (k1 : κ ≤ q + 1)
    (M : Slid κ l' l₂) : Rel w p c 0 0 l₂ := by
  rcases near G H el k0 k1 with ⟨x, Λ, r, s, h0, h1, h2, h3, h4, h5⟩ | ⟨k2, x, Λ, r, s, K, h0, h1, h2, h3, h4, h5, h6⟩ <;> rcases M with ⟨b, δ, m1, m2, m3, m4⟩ | ⟨q', r', δ, m1, m2, m3, m4⟩
  · refine ⟨x, Λ, r, s + δ, h0, h1, h2, h3, Or.inr (Or.inl ⟨b, m1, by omega, ?_, by rw [m4, h4, addTo_add]⟩)⟩
    rcases m3 with m3 | m3
    · right; right
      cases r with
      | nil => rfl
      | cons p r => rw [m3] at h4; cases h4
    · right; left; omega
  · rw [m1] at h4
    cases r with
    | nil => cases h4
    | cons Q r =>
      obtain ⟨e1, e2⟩ := List.cons.inj h4
      have Q2 := h3 Q List.mem_cons_self
      subst e2
      exact ⟨1, Λ + Q, r', 0, (merge1 G _ h1 h2 Q2).trans h0, by omega, fun _ => by omega, fun q hq => h3 q (List.mem_cons_of_mem _ hq),
        Or.inr (Or.inl ⟨q' + δ, by omega, by omega, Or.inl rfl, by rw [m4, addTo_zero]⟩)⟩
  · exfalso
    rcases m3 with m3 | m3
    · rw [m3] at h4; cases h4
    · omega
  · rw [m1] at h4
    obtain ⟨rfl, rfl⟩ := List.cons.inj h4
    exact ⟨x, Λ, r, s, h0, h1, h2, h3, Or.inr (Or.inl ⟨q' + δ, by omega, by omega, Or.inr (Or.inl (by omega)), m4⟩)⟩

theorem Rel.dented (G : LoopP w p) {x₀ : Fin 6} {ex κ q : ℕ} {l pre l' l₂ : List ℕ} (H : Rel w p c x₀ ex l) (el : l = pre ++ q :: l') (k0 : pre = [] → κ + ex ≤ q) (k1 : κ ≤ q + 1)
    (M : Dented κ l' l₂) : Rel w p c 0 0 l₂ := by
  obtain ⟨K, m1, m2, m3⟩ := M
  rcases near G H el k0 k1 with ⟨x, Λ, r, s, h0, h1, h2, h3, h4, h5⟩ | ⟨k2, -⟩
  · exact ⟨x, Λ, r, s, h0, h1, h2, h3, Or.inr (Or.inr ⟨K, m1, by omega, by rw [m3, h4]⟩)⟩
  · omega

/-- a plan that is cut inside a ray, at a node of the chain -/
theorem Rel.cut (G : LoopP w p) {x₀ : Fin 6} {ex q b : ℕ} {l pre l' : List ℕ} (H : Rel w p c x₀ ex l) (el : l = pre ++ q :: l') (b1 : 1 ≤ b) (k0 : pre = [] → b + 1 + ex ≤ q) (k1 : b ≤ q) :
    Rel w p c 0 0 (b :: l') := by
  rcases near G (κ := b + 1) H el k0 (by omega) with ⟨x, Λ, r, s, h0, h1, h2, h3, h4, h5⟩ | ⟨k2, -⟩
  · exact ⟨x, Λ, r, s, h0, h1, h2, h3, Or.inr (Or.inl ⟨b, b1, by omega, Or.inr (Or.inl (by omega)), by rw [h4]⟩)⟩
  · omega

/-- **Lemma 7.4, the cost**, for a plan with a left start -/
theorem Rel.cost (G : LoopP w p) {b : ℕ} {t : List ℕ} (H : Rel w p c 0 0 (b :: t)) : plan w 0 b t ≤ c := by
  obtain ⟨x, Λ, r, s, h0, h1, h2, h3, ⟨rfl, e⟩ | ⟨b', b1, b2, b3, e⟩ | ⟨K, k2, k3, e⟩⟩ := H
  · obtain ⟨rfl, rfl⟩ := List.cons.inj e; exact (plan_le G _ _ _).trans h0
  · obtain ⟨rfl, rfl⟩ := List.cons.inj e
    cases r with
    | nil =>
      have := G.g1l x b (Λ - b) b1
      rw [show b + (Λ - b) = Λ by omega] at this
      change p true x Λ + 0 ≤ c at h0
      change X w true 0 b + 0 ≤ c
      omega
    | cons Q r =>
      have := G.g1 r.isEmpty x b s (Λ - b - s) Q b1 (by rcases b3 with b3 | b3 | b3; exacts [Or.inl b3, Or.inr (by omega), by cases b3]) (by omega) (h3 Q List.mem_cons_self)
      rw [show b + s + (Λ - b - s) = Λ by omega] at this
      change p false x Λ + (X w r.isEmpty 1 Q + rest w r) ≤ c at h0
      change X w false 0 b + (X w r.isEmpty 1 (Q + s) + rest w r) ≤ c
      omega
  · obtain ⟨rfl, rfl⟩ := List.cons.inj e
    cases r with
    | nil =>
      have := G.g2l x K (Λ - K - 3) k2
      rw [show K + 3 + (Λ - K - 3) = Λ by omega] at this
      change p true x Λ + 0 ≤ c at h0
      change X w false 0 1 + (X w true 1 K + 0) ≤ c
      omega
    | cons Q r =>
      have := G.g2 r.isEmpty x K s (Λ - K - s - 3) Q k2 (h3 Q List.mem_cons_self)
      rw [show K + s + 3 + (Λ - K - s - 3) = Λ by omega] at this
      change p false x Λ + (X w r.isEmpty 1 Q + rest w r) ≤ c at h0
      change X w false 0 1 + (X w false 1 K + (X w r.isEmpty 1 (Q + s) + rest w r)) ≤ c
      omega

theorem tip_cost (G : LoopP w p) {x z : Fin 6} {Λ b s : ℕ} {r : List ℕ} (h0 : planP w p x Λ r ≤ c) (h3 : ∀ q ∈ r, 2 ≤ q) (hz : 2 ≤ z.val) (b1 : 1 ≤ b) (b2 : b + s < Λ) :
    plan w z b (addTo s r) ≤ c := by
  cases r with
  | nil =>
    have := G.g3l x z b (Λ - b - 1) hz b1
    rw [show b + 1 + (Λ - b - 1) = Λ by omega] at this
    change p true x Λ + 0 ≤ c at h0
    change X w true z b + 0 ≤ c
    omega
  | cons Q r =>
    have := G.g3 r.isEmpty x z b s (Λ - b - s - 1) Q hz b1 (h3 Q List.mem_cons_self)
    rw [show b + s + 1 + (Λ - b - s - 1) = Λ by omega] at this
    change p false x Λ + (X w r.isEmpty 1 Q + rest w r) ≤ c at h0
    change X w false z b + (X w r.isEmpty 1 (Q + s) + rest w r) ≤ c
    omega

/-- **Lemma 7.4, the cost**, for a plan that goes straight on at a tip -/
theorem Rel.tip (G : LoopP w p) {q : ℕ} {r : List ℕ} (H : Rel w p c 0 0 (1 :: q :: r)) {z : Fin 6} (hz : 2 ≤ z.val) : plan w z q r ≤ c := by
  obtain ⟨x, Λ, r₀, s, h0, h1, h2, h3, ⟨rfl, e⟩ | ⟨b', b1, b2, b3, e⟩ | ⟨K, k2, k3, e⟩⟩ := H
  · obtain ⟨e1, rfl⟩ := List.cons.inj e
    have q2 := h3 q List.mem_cons_self
    have := tip_cost G (s := 0) (b := q) ((merge1 G r h1 h2 q2).trans h0) (fun p hp => h3 p (List.mem_cons_of_mem _ hp)) hz (by omega) (by omega)
    rwa [addTo_zero] at this
  · obtain ⟨e1, e2⟩ := List.cons.inj e
    cases r₀ with
    | nil => cases e2
    | cons Q r₀ =>
      obtain ⟨e3, rfl⟩ := List.cons.inj e2
      have Q2 := h3 Q List.mem_cons_self
      have := tip_cost G (s := 0) (b := q) ((merge1 G r h1 h2 Q2).trans h0) (fun p hp => h3 p (List.mem_cons_of_mem _ hp)) hz (by omega) (by omega)
      rwa [addTo_zero] at this
  · obtain ⟨-, e2⟩ := List.cons.inj e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e2
    exact tip_cost G h0 h3 hz (by omega) (by omega)

end KagomeFront.Cost.Priced
