/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LegalCost

/-! # Lemma 7.4: the lengths of the rays under the replacements

A plan is the list of the lengths of its rays.  A replacement at the ray `q` of `pre ++ q :: l'` drops everything before; `Slid`: the ray keeps `b` edges and the next one gains `δ` (`b = 0`: the ray vanishes);
`Dented`: one edge, then `K` edges.  `Rel w c x₀ ex l`: the list `l` has one of the three forms in front of an unchanged piece of a plan that costs at most `c`; `Rel.slid`, `Rel.dented`: the replacements keep
this.  `Rel.cost`, `Rel.tip`: so the last plan costs at most `c + E`.  `area`: the measure that falls. -/

namespace KagomeFront.Cost

/-- the first ray is longer by `δ` -/
def addTo (δ : ℕ) : List ℕ → List ℕ
  | [] => []
  | q :: l => (q + δ) :: l

def Slid (κ : ℕ) (l' l₂ : List ℕ) : Prop :=
  (∃ b δ, 1 ≤ b ∧ b + δ ≤ κ ∧ (l' = [] ∨ 1 ≤ δ) ∧ l₂ = b :: addTo δ l') ∨ ∃ q r δ, l' = q :: r ∧ 1 ≤ δ ∧ δ ≤ κ ∧ l₂ = (q + δ) :: r

def Dented (κ : ℕ) (l' l₂ : List ℕ) : Prop := ∃ K, 2 ≤ K ∧ K + 3 ≤ κ ∧ l₂ = 1 :: K :: l'

theorem addTo_zero (r : List ℕ) : addTo 0 r = r := by cases r <;> rfl

theorem addTo_add (s δ : ℕ) (r : List ℕ) : addTo δ (addTo s r) = addTo (s + δ) r := by
  cases r with
  | nil => rfl
  | cons q r => change (q + s + δ) :: r = (q + (s + δ)) :: r; rw [Nat.add_assoc]

theorem Slid.add {κ q : ℕ} {r l₂ : List ℕ} (H : Slid κ ((q + 1) :: r) l₂) : Slid (κ + 1) (q :: r) l₂ := by
  rcases H with ⟨b, δ, h1, h2, h3, h4⟩ | ⟨q', r', δ, h1, h2, h3, h4⟩
  · refine Or.inl ⟨b, δ + 1, h1, by omega, Or.inr (by omega), ?_⟩
    rw [h4]; change b :: (q + 1 + δ) :: r = b :: (q + (δ + 1)) :: r; rw [show q + 1 + δ = q + (δ + 1) by omega]
  · obtain ⟨rfl, rfl⟩ := List.cons.inj h1
    exact Or.inr ⟨q, r, δ + 1, rfl, by omega, by omega, by rw [h4, show q + 1 + δ = q + (δ + 1) by omega]⟩

/-- cost of the rays behind the first run -/
def rest (w : List ℕ) : List ℕ → ℕ
  | [] => 0
  | q :: l => X w l.isEmpty 1 q + rest w l

/-- cost of a plan: a first run of the kind `x` with `b` edges, then rays of the lengths `l` -/
def plan (w : List ℕ) (x : Fin 6) (b : ℕ) (l : List ℕ) : ℕ := X w l.isEmpty x b + rest w l

variable {w : List ℕ} {h E c : ℕ}

theorem merge1 (G : Loop w h E) {x : Fin 6} {Λ Q : ℕ} (r : List ℕ) (h1 : 1 ≤ Λ) (h2 : x.val = 1 → 2 ≤ Λ) (h3 : 2 ≤ Q) : plan w 1 (Λ + Q) r ≤ plan w x Λ (Q :: r) := by
  have := G.merge r.isEmpty x Λ Q h1 h2 h3
  change X w r.isEmpty 1 (Λ + Q) + rest w r ≤ X w false x Λ + (X w r.isEmpty 1 Q + rest w r)
  omega

theorem deep (G : Loop w h E) : ∀ (pre : List ℕ) (x : Fin 6) (Λ q : ℕ) (r : List ℕ), 1 ≤ Λ → (x.val = 1 → 2 ≤ Λ) → (∀ p ∈ pre ++ q :: r, 2 ≤ p) →
    ∃ Λ', plan w 1 Λ' r ≤ plan w x Λ (pre ++ q :: r) ∧ q + Λ ≤ Λ' := by
  intro pre
  induction pre with
  | nil => intro x Λ q r h1 h2 h3; exact ⟨Λ + q, merge1 G r h1 h2 (h3 q (by simp)), by omega⟩
  | cons p pre ih =>
    intro x Λ q r h1 h2 h3
    have p2 := h3 p (by simp)
    obtain ⟨Λ', a1, a2⟩ := ih 1 (Λ + p) q r (by omega) (by omega) (fun p' hp => h3 p' (List.mem_cons_of_mem _ hp))
    exact ⟨Λ', a1.trans (merge1 G _ h1 h2 p2), by omega⟩

/-- **The form of every plan that can be reached.** -/
def Rel (w : List ℕ) (c : ℕ) (x₀ : Fin 6) (ex : ℕ) (l : List ℕ) : Prop :=
  ∃ (x : Fin 6) (Λ : ℕ) (r : List ℕ) (s : ℕ), plan w x Λ r ≤ c ∧ 1 ≤ Λ ∧ (x.val = 1 → 2 ≤ Λ) ∧ (∀ q ∈ r, 2 ≤ q) ∧
    ((x = x₀ ∧ l = (Λ + ex) :: r) ∨ (∃ b, 1 ≤ b ∧ b + s ≤ Λ ∧ (x.val = 1 ∨ b < Λ ∨ r = []) ∧ l = b :: addTo s r) ∨ ∃ K, 2 ≤ K ∧ K + s + 3 ≤ Λ ∧ l = 1 :: K :: addTo s r)

theorem big_add {r : List ℕ} (s : ℕ) (H : ∀ q ∈ r, 2 ≤ q) : ∀ q ∈ addTo s r, 2 ≤ q := by
  cases r with
  | nil => exact H
  | cons p r =>
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · have := H p List.mem_cons_self; omega
    · exact H q (List.mem_cons_of_mem _ hq)

theorem Rel.big {x₀ : Fin 6} {ex : ℕ} {l : List ℕ} (H : Rel w c x₀ ex l) : ∀ q ∈ l.tail, 2 ≤ q := by
  obtain ⟨x, Λ, r, s, -, -, -, h4, h | ⟨b, -, -, -, h⟩ | ⟨K, k, -, h⟩⟩ := H
  · rw [h.2]; exact h4
  · rw [h]; exact big_add s h4
  · rw [h]; intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact k
    · exact big_add s h4 q hq

/-- what a location behind the first ray gives -/
theorem behind_first (G : Loop w h E) {x : Fin 6} {Λ s q : ℕ} {r pre l' : List ℕ} (h0 : plan w x Λ r ≤ c) (h1 : 1 ≤ Λ) (h2 : x.val = 1 → 2 ≤ Λ) (h3 : ∀ q ∈ r, 2 ≤ q) (h4 : s + 1 ≤ Λ)
    (e : addTo s r = pre ++ q :: l') : ∃ Λ', plan w 1 Λ' l' ≤ c ∧ q + 1 ≤ Λ' ∧ 2 ≤ Λ' ∧ ∀ q ∈ l', 2 ≤ q := by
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

theorem near (G : Loop w h E) {x₀ : Fin 6} {ex κ q : ℕ} {l pre l' : List ℕ} (H : Rel w c x₀ ex l) (el : l = pre ++ q :: l') (k0 : pre = [] → κ + ex ≤ q) (k1 : κ ≤ q + 1) :
    (∃ (x : Fin 6) (Λ : ℕ) (r : List ℕ) (s : ℕ), plan w x Λ r ≤ c ∧ 1 ≤ Λ ∧ (x.val = 1 → 2 ≤ Λ) ∧ (∀ q ∈ r, 2 ≤ q) ∧ l' = addTo s r ∧ κ + s ≤ Λ) ∨
      (κ ≤ 1 ∧ ∃ (x : Fin 6) (Λ : ℕ) (r : List ℕ) (s K : ℕ), plan w x Λ r ≤ c ∧ 1 ≤ Λ ∧ (x.val = 1 → 2 ≤ Λ) ∧ (∀ q ∈ r, 2 ≤ q) ∧ l' = K :: addTo s r ∧ 2 ≤ K ∧ K + s + 3 ≤ Λ) := by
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

theorem Rel.slid (G : Loop w h E) {x₀ : Fin 6} {ex κ q : ℕ} {l pre l' l₂ : List ℕ} (H : Rel w c x₀ ex l) (el : l = pre ++ q :: l') (k0 : pre = [] → κ + ex ≤ q) (k1 : κ ≤ q + 1)
    (M : Slid κ l' l₂) : Rel w c 0 0 l₂ := by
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

theorem Rel.dented (G : Loop w h E) {x₀ : Fin 6} {ex κ q : ℕ} {l pre l' l₂ : List ℕ} (H : Rel w c x₀ ex l) (el : l = pre ++ q :: l') (k0 : pre = [] → κ + ex ≤ q) (k1 : κ ≤ q + 1)
    (M : Dented κ l' l₂) : Rel w c 0 0 l₂ := by
  obtain ⟨K, m1, m2, m3⟩ := M
  rcases near G H el k0 k1 with ⟨x, Λ, r, s, h0, h1, h2, h3, h4, h5⟩ | ⟨k2, -⟩
  · exact ⟨x, Λ, r, s, h0, h1, h2, h3, Or.inr (Or.inr ⟨K, m1, by omega, by rw [m3, h4]⟩)⟩
  · omega

/-- a plan that is cut inside a ray, at a node of the chain -/
theorem Rel.cut (G : Loop w h E) {x₀ : Fin 6} {ex q b : ℕ} {l pre l' : List ℕ} (H : Rel w c x₀ ex l) (el : l = pre ++ q :: l') (b1 : 1 ≤ b) (k0 : pre = [] → b + 1 + ex ≤ q) (k1 : b ≤ q) :
    Rel w c 0 0 (b :: l') := by
  rcases near G (κ := b + 1) H el k0 (by omega) with ⟨x, Λ, r, s, h0, h1, h2, h3, h4, h5⟩ | ⟨k2, -⟩
  · exact ⟨x, Λ, r, s, h0, h1, h2, h3, Or.inr (Or.inl ⟨b, b1, by omega, Or.inr (Or.inl (by omega)), by rw [h4]⟩)⟩
  · omega

/-- **Lemma 7.4, the cost**, for a plan with a left start -/
theorem Rel.cost (G : Loop w h E) {b : ℕ} {t : List ℕ} (H : Rel w c 0 0 (b :: t)) : plan w 0 b t ≤ c + E := by
  obtain ⟨x, Λ, r, s, h0, h1, h2, h3, ⟨rfl, e⟩ | ⟨b', b1, b2, b3, e⟩ | ⟨K, k2, k3, e⟩⟩ := H
  · obtain ⟨rfl, rfl⟩ := List.cons.inj e; exact Nat.le_add_right_of_le h0
  · obtain ⟨rfl, rfl⟩ := List.cons.inj e
    cases r with
    | nil =>
      have := G.g1l x b (Λ - b) b1
      rw [show b + (Λ - b) = Λ by omega] at this
      change X w true x Λ + 0 ≤ c at h0
      change X w true 0 b + 0 ≤ c + E
      omega
    | cons Q r =>
      have := G.g1 r.isEmpty x b s (Λ - b - s) Q b1 (by rcases b3 with b3 | b3 | b3; exacts [Or.inl b3, Or.inr (by omega), by cases b3]) (by omega) (h3 Q List.mem_cons_self)
      rw [show b + s + (Λ - b - s) = Λ by omega] at this
      change X w false x Λ + (X w r.isEmpty 1 Q + rest w r) ≤ c at h0
      change X w false 0 b + (X w r.isEmpty 1 (Q + s) + rest w r) ≤ c + E
      omega
  · obtain ⟨rfl, rfl⟩ := List.cons.inj e
    cases r with
    | nil =>
      have := G.g2l x K (Λ - K - 3) k2
      rw [show K + 3 + (Λ - K - 3) = Λ by omega] at this
      change X w true x Λ + 0 ≤ c at h0
      change X w false 0 1 + (X w true 1 K + 0) ≤ c + E
      omega
    | cons Q r =>
      have := G.g2 r.isEmpty x K s (Λ - K - s - 3) Q k2 (h3 Q List.mem_cons_self)
      rw [show K + s + 3 + (Λ - K - s - 3) = Λ by omega] at this
      change X w false x Λ + (X w r.isEmpty 1 Q + rest w r) ≤ c at h0
      change X w false 0 1 + (X w false 1 K + (X w r.isEmpty 1 (Q + s) + rest w r)) ≤ c + E
      omega

theorem tip_cost (G : Loop w h E) {x z : Fin 6} {Λ b s : ℕ} {r : List ℕ} (h0 : plan w x Λ r ≤ c) (h3 : ∀ q ∈ r, 2 ≤ q) (hz : 2 ≤ z.val) (b1 : 1 ≤ b) (b2 : b + s < Λ) :
    plan w z b (addTo s r) ≤ c + E := by
  cases r with
  | nil =>
    have := G.g3l x z b (Λ - b - 1) hz b1
    rw [show b + 1 + (Λ - b - 1) = Λ by omega] at this
    change X w true x Λ + 0 ≤ c at h0
    change X w true z b + 0 ≤ c + E
    omega
  | cons Q r =>
    have := G.g3 r.isEmpty x z b s (Λ - b - s - 1) Q hz b1 (h3 Q List.mem_cons_self)
    rw [show b + s + 1 + (Λ - b - s - 1) = Λ by omega] at this
    change X w false x Λ + (X w r.isEmpty 1 Q + rest w r) ≤ c at h0
    change X w false z b + (X w r.isEmpty 1 (Q + s) + rest w r) ≤ c + E
    omega

/-- **Lemma 7.4, the cost**, for a plan that goes straight on at a tip -/
theorem Rel.tip (G : Loop w h E) {q : ℕ} {r : List ℕ} (H : Rel w c 0 0 (1 :: q :: r)) {z : Fin 6} (hz : 2 ≤ z.val) : plan w z q r ≤ c + E := by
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

/-! ## The measure -/

def area : List ℕ → ℕ
  | [] => 0
  | q :: l => q * (l.length + 1) + area l

theorem area_le (pre r : List ℕ) : area r ≤ area (pre ++ r) := by
  induction pre with
  | nil => exact le_rfl
  | cons p pre ih => exact ih.trans (Nat.le_add_left _ _)

theorem area_lt {pre : List ℕ} (r : List ℕ) (hp : pre ≠ []) (h1 : ∀ q ∈ pre, 1 ≤ q) : area r + (r.length + 1) ≤ area (pre ++ r) := by
  cases pre with
  | nil => exact absurd rfl hp
  | cons p pre =>
    have a1 := area_le pre r
    have a2 : (pre ++ r).length + 1 ≤ p * ((pre ++ r).length + 1) := Nat.le_mul_of_pos_left _ (h1 p List.mem_cons_self)
    rw [List.length_append] at a2
    change _ ≤ p * ((pre ++ r).length + 1) + area (pre ++ r)
    rw [List.length_append]; omega

theorem area_slid {κ q : ℕ} {l pre l' l₂ : List ℕ} (el : l = pre ++ q :: l') (pos : ∀ q ∈ l, 1 ≤ q) (k0 : pre = [] → κ ≤ q) (k1 : κ ≤ q + 1) (M : Slid κ l' l₂) : area l₂ ≤ area l := by
  subst el
  -- in both cases `κ * (N + 1)` more than the rest is not above
  have key : κ * (l'.length + 1) + area l' ≤ area (pre ++ q :: l') := by
    by_cases hp : pre = []
    · have := Nat.mul_le_mul_right (l'.length + 1) (k0 hp)
      subst hp
      change _ ≤ q * (l'.length + 1) + area l'; omega
    · have a1 := area_lt (q :: l') hp (fun p hp => pos p (List.mem_append_left _ hp))
      have a2 := Nat.mul_le_mul_right (l'.length + 1) k1
      rw [Nat.add_mul, Nat.one_mul] at a2
      change q * (l'.length + 1) + area l' + (l'.length + 1 + 1) ≤ _ at a1
      omega
  refine le_trans ?_ key
  rcases M with ⟨b, δ, m1, m2, m3, rfl⟩ | ⟨q', r, δ, rfl, m2, m3, rfl⟩
  · have a3 := Nat.mul_le_mul_right (l'.length + 1) m2
    rw [Nat.add_mul] at a3
    cases l' with
    | nil => change b * (0 + 1) + 0 ≤ κ * (0 + 1) + 0; omega
    | cons Q r =>
      change b * (r.length + 1 + 1) + ((Q + δ) * (r.length + 1) + area r) ≤ κ * (r.length + 1 + 1) + (Q * (r.length + 1) + area r)
      change b * (r.length + 1 + 1) + δ * (r.length + 1 + 1) ≤ κ * (r.length + 1 + 1) at a3
      rw [Nat.add_mul, Nat.mul_add δ (r.length + 1) 1] at *; omega
  · have a3 := Nat.mul_le_mul_right (r.length + 1) m3
    change (q' + δ) * (r.length + 1) + area r ≤ κ * (r.length + 1 + 1) + (q' * (r.length + 1) + area r)
    rw [Nat.add_mul, Nat.mul_add κ (r.length + 1) 1]; omega

theorem area_dented {κ q : ℕ} {l pre l' l₂ : List ℕ} (el : l = pre ++ q :: l') (pos : ∀ q ∈ l, 1 ≤ q) (k0 : pre = [] → κ ≤ q) (k1 : κ ≤ q + 1) (M : Dented κ l' l₂) : area l₂ < area l := by
  obtain ⟨K, m1, m2, m3⟩ := M
  -- `1, K` is not longer than a slid ray of `K + 2` edges with one edge given to the next one
  have key : (K + 3) * (l'.length + 1) + area l' ≤ area l := by
    subst el
    by_cases hp : pre = []
    · have := Nat.mul_le_mul_right (l'.length + 1) (m2.trans (k0 hp))
      subst hp
      change _ ≤ q * (l'.length + 1) + area l'; omega
    · have a1 := area_lt (q :: l') hp (fun p hp => pos p (List.mem_append_left _ hp))
      have a2 := Nat.mul_le_mul_right (l'.length + 1) (m2.trans k1)
      rw [Nat.add_mul q, Nat.one_mul] at a2
      change q * (l'.length + 1) + area l' + (l'.length + 1 + 1) ≤ _ at a1
      omega
  subst m3
  change 1 * (l'.length + 1 + 1) + (K * (l'.length + 1) + area l') < _
  rw [Nat.add_mul] at key
  omega

end KagomeFront.Cost
