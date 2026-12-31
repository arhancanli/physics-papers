/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Two open curves in a history (combinatorial part of Lemma 2.1 of the paper)

A history is a cyclic sequence `n : ZMod N → C` of configurations.  Border `k` lies between `n (k+1)` (below, earlier) and `n k` (above,
later).  Only the charges `q a z ∈ {-1, 0, 1}` of the sites are used.  At the border `k0` the charge of `x0` and of `y0` rises by one, at
the border `k1` the charge of `x1` and of `y1` falls by one, at the other borders nothing changes or one unit of charge moves from one site
to another one.  The two units of charge that enter at `k0` are followed step by step; a charge `+1` is followed to later times, a charge
`-1` to earlier times.  `two_curves`: if the sum over all histories with prescribed steps is bounded by `B` times the product of the
weights of the steps, then the sum over all histories is bounded by `B` times the sum over two independent walks.
-/

open Finset

namespace ZeroConductivity

variable {C Λ : Type} {N : ℕ}

/-- Border, site and sign of a charge that is followed. -/
abbrev Head (N : ℕ) (Λ : Type) := ZMod N × Λ × Bool

/-- A step of a curve: a head and the site and sign with which the curve leaves the border; `none`: the curve ends. -/
abbrev Stp (N : ℕ) (Λ : Type) := Head N Λ × Option (Λ × Bool)

/-- The next head: `+1` goes up, `-1` goes down. -/
def nxt (k : ZMod N) (t : Λ × Bool) : Head N Λ := (if t.2 then k - 1 else k + 1, t.1, t.2)

theorem nxt_inj {k k' : ZMod N} {t t' : Λ × Bool} (h : nxt k t = nxt k' t') : k = k' ∧ t = t' := by
  obtain ⟨y, s⟩ := t
  obtain ⟨y', s'⟩ := t'
  simp only [nxt, Prod.mk.injEq] at h
  obtain ⟨h1, rfl, rfl⟩ := h
  refine ⟨?_, rfl⟩
  cases s
  · simpa using h1
  · simpa using h1

/-- Where the charges enter (`k0`, `x0`, `y0`) and leave (`k1`, `x1`, `y1`). -/
structure Geo (N : ℕ) (Λ : Type) where
  k0 : ZMod N
  k1 : ZMod N
  x0 : Λ
  y0 : Λ
  x1 : Λ
  y1 : Λ
  hk : k0 ≠ k1
  h0 : x0 ≠ y0
  h1 : x1 ≠ y1

section Border
variable (q : C → Λ → ℤ) (a b : C)

/-- A charge reaches the border at `z` with the sign `s` and does not stay at `z`. -/
def pIn (z : Λ) : Bool → Prop
  | true => q b z = 1 ∧ q a z = 0
  | false => q b z = 0 ∧ q a z = -1

/-- A charge leaves the border at `z` with the sign `s` and did not come from `z`. -/
def pOut (z : Λ) : Bool → Prop
  | true => q b z = 0 ∧ q a z = 1
  | false => q b z = -1 ∧ q a z = 0

/-- The charge at `z` does not change. -/
def pStay (z : Λ) : Bool → Prop
  | true => q b z = 1 ∧ q a z = 1
  | false => q b z = -1 ∧ q a z = -1

/-- There is a charge that reaches the border at `z` with the sign `s`. -/
def pres (z : Λ) : Bool → Prop
  | true => q b z = 1
  | false => q a z = -1

/-- What can happen at the border `k` (`a` above, `b` below). -/
def Border (g : Geo N Λ) (k : ZMod N) : Prop :=
  (∀ z, -1 ≤ q a z ∧ q a z ≤ 1 ∧ -1 ≤ q b z ∧ q b z ≤ 1) ∧
  ((k = g.k0 ∧ q a g.x0 = q b g.x0 + 1 ∧ q a g.y0 = q b g.y0 + 1 ∧ ∀ z, z ≠ g.x0 → z ≠ g.y0 → q a z = q b z) ∨
   (k = g.k1 ∧ q b g.x1 = q a g.x1 + 1 ∧ q b g.y1 = q a g.y1 + 1 ∧ ∀ z, z ≠ g.x1 → z ≠ g.y1 → q a z = q b z) ∨
   (k ≠ g.k0 ∧ k ≠ g.k1 ∧ ((∀ z, q a z = q b z) ∨
     ∃ x y, x ≠ y ∧ q a x = q b x + 1 ∧ q b y = q a y + 1 ∧ ∀ z, z ≠ x → z ≠ y → q a z = q b z)))

/-- The step from `(z, s)` to `t` is what happens at the border. -/
def OkB (g : Geo N Λ) (k : ZMod N) (z : Λ) (s : Bool) : Option (Λ × Bool) → Prop
  | none => k = g.k1 ∧ (z = g.x1 ∨ z = g.y1) ∧ pIn q a b z s
  | some t => (t.1 = z ∧ t.2 = s ∧ pStay q a b z s) ∨ (t.1 ≠ z ∧ pIn q a b z s ∧ pOut q a b t.1 t.2)

variable {q a b} {g : Geo N Λ} {k : ZMod N}

theorem Border.tri (h : Border q a b g k) (z : Λ) : q a z = q b z ∨ q a z = q b z + 1 ∨ q b z = q a z + 1 := by
  obtain ⟨_, ⟨_, h1, h2, h3⟩ | ⟨_, h1, h2, h3⟩ | ⟨_, _, h1 | ⟨x, y, _, h1, h2, h3⟩⟩⟩ := h
  · by_cases e : z = g.x0
    · subst e; exact .inr (.inl h1)
    · by_cases e' : z = g.y0
      · subst e'; exact .inr (.inl h2)
      · exact .inl (h3 z e e')
  · by_cases e : z = g.x1
    · subst e; exact .inr (.inr h1)
    · by_cases e' : z = g.y1
      · subst e'; exact .inr (.inr h2)
      · exact .inl (h3 z e e')
  · exact .inl (h1 z)
  · by_cases e : z = x
    · subst e; exact .inr (.inl h1)
    · by_cases e' : z = y
      · subst e'; exact .inr (.inr h2)
      · exact .inl (h3 z e e')

/-- At `k0` no charge falls. -/
theorem Border.no_fall (h : Border q a b g k) (hk : k = g.k0) (z : Λ) : q b z ≠ q a z + 1 := by
  intro hz
  obtain ⟨_, ⟨_, h1, h2, h3⟩ | ⟨h0, _⟩ | ⟨h0, _⟩⟩ := h
  · by_cases e : z = g.x0
    · subst e; omega
    · by_cases e' : z = g.y0
      · subst e'; omega
      · have := h3 z e e'; omega
  · exact g.hk (hk.symm.trans h0)
  · exact h0 hk

/-- At `k1` no charge rises. -/
theorem Border.no_rise (h : Border q a b g k) (hk : k = g.k1) (z : Λ) : q a z ≠ q b z + 1 := by
  intro hz
  obtain ⟨_, ⟨h0, _⟩ | ⟨_, h1, h2, h3⟩ | ⟨_, h0, _⟩⟩ := h
  · exact g.hk (h0.symm.trans hk)
  · by_cases e : z = g.x1
    · subst e; omega
    · by_cases e' : z = g.y1
      · subst e'; omega
      · have := h3 z e e'; omega
  · exact h0 hk

theorem Border.fall_end (h : Border q a b g k) (hk : k = g.k1) {z : Λ} (hz : q b z = q a z + 1) : z = g.x1 ∨ z = g.y1 := by
  obtain ⟨_, ⟨h0, _⟩ | ⟨_, h1, h2, h3⟩ | ⟨_, h0, _⟩⟩ := h
  · exact absurd (h0.symm.trans hk) g.hk
  · by_contra e
    rw [not_or] at e
    have := h3 z e.1 e.2; omega
  · exact absurd hk h0

/-- Between two other times at most one charge rises. -/
theorem Border.rise_unique (h : Border q a b g k) (hk : k ≠ g.k0) {z z' : Λ} (hz : q a z = q b z + 1) (hz' : q a z' = q b z' + 1) :
    z = z' := by
  by_cases hk1 : k = g.k1
  · exact absurd hz (h.no_rise hk1 z)
  · obtain ⟨_, ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, h1 | ⟨x, y, _, h1, h2, h3⟩⟩⟩ := h
    · exact absurd h0 hk
    · exact absurd h0 hk1
    · have := h1 z; omega
    · have key : ∀ u, q a u = q b u + 1 → u = x := fun u hu => by
        by_contra e
        by_cases e' : u = y
        · subst e'; omega
        · have := h3 u e e'; omega
      rw [key z hz, key z' hz']

theorem Border.fall_unique (h : Border q a b g k) (hk : k ≠ g.k1) {z z' : Λ} (hz : q b z = q a z + 1) (hz' : q b z' = q a z' + 1) :
    z = z' := by
  by_cases hk1 : k = g.k0
  · exact absurd hz (h.no_fall hk1 z)
  · obtain ⟨_, ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, h1 | ⟨x, y, _, h1, h2, h3⟩⟩⟩ := h
    · exact absurd h0 hk1
    · exact absurd h0 hk
    · have := h1 z; omega
    · have key : ∀ u, q b u = q a u + 1 → u = y := fun u hu => by
        by_contra e
        by_cases e' : u = x
        · subst e'; omega
        · have := h3 u e' e; omega
      rw [key z hz, key z' hz']

theorem Border.exists_rise (h : Border q a b g k) (hk : k ≠ g.k1) {z : Λ} (hz : q b z = q a z + 1) : ∃ x, q a x = q b x + 1 := by
  obtain ⟨_, ⟨_, h1, _⟩ | ⟨h0, _⟩ | ⟨_, _, h1 | ⟨x, y, _, h1, h2, h3⟩⟩⟩ := h
  · exact ⟨_, h1⟩
  · exact absurd h0 hk
  · have := h1 z; omega
  · exact ⟨x, h1⟩

theorem pIn.fall {z : Λ} {s : Bool} (h : pIn q a b z s) : q b z = q a z + 1 := by cases s <;> simp only [pIn] at h <;> omega
theorem pOut.rise {z : Λ} {s : Bool} (h : pOut q a b z s) : q a z = q b z + 1 := by cases s <;> simp only [pOut] at h <;> omega
theorem pStay.same {z : Λ} {s : Bool} (h : pStay q a b z s) : q a z = q b z := by cases s <;> simp only [pStay] at h <;> omega

theorem pIn.sign {z : Λ} {s s' : Bool} (h : pIn q a b z s) (h' : pIn q a b z s') : s = s' := by
  cases s <;> cases s' <;> simp only [pIn] at h h' <;> first | rfl | omega

theorem pOut.sign {z : Λ} {s s' : Bool} (h : pOut q a b z s) (h' : pOut q a b z s') : s = s' := by
  cases s <;> cases s' <;> simp only [pOut] at h h' <;> first | rfl | omega

theorem pStay.sign {z : Λ} {s s' : Bool} (h : pStay q a b z s) (h' : pStay q a b z s') : s = s' := by
  cases s <;> cases s' <;> simp only [pStay] at h h' <;> first | rfl | omega

theorem Border.out (h : Border q a b g k) {z : Λ} (hz : q a z = q b z + 1) : ∃ s, pOut q a b z s := by
  have h1 := h.1 z
  by_cases e : q b z = 0
  · exact ⟨true, e, by omega⟩
  · exact ⟨false, by omega, by omega⟩

/-- (1a), existence: a charge that reaches the border leaves it. -/
theorem Border.exists_ok (h : Border q a b g k) {z : Λ} {s : Bool} (hp : pres q a b z s) : ∃ t, OkB q a b g k z s t := by
  have h1 := h.1 z
  rcases h.tri z with e | e | e
  · refine ⟨some (z, s), .inl ⟨rfl, rfl, ?_⟩⟩
    cases s <;> simp only [pres, pStay] at hp ⊢ <;> omega
  · exfalso; cases s <;> simp only [pres] at hp <;> omega
  · have hi : pIn q a b z s := by cases s <;> simp only [pres, pIn] at hp ⊢ <;> omega
    by_cases hk : k = g.k1
    · exact ⟨none, hk, h.fall_end hk e, hi⟩
    · obtain ⟨x, hx⟩ := h.exists_rise hk e
      obtain ⟨t, ht⟩ := h.out hx
      exact ⟨some (x, t), .inr ⟨fun e' => by simp only at e'; subst e'; omega, hi, ht⟩⟩

/-- (1a), uniqueness. -/
theorem Border.ok_unique (h : Border q a b g k) {z : Λ} {s : Bool} {t t' : Option (Λ × Bool)} (h1 : OkB q a b g k z s t)
    (h2 : OkB q a b g k z s t') : t = t' := by
  match t, t', h1, h2 with
  | none, none, _, _ => rfl
  | none, some t', ⟨hk, _, hi⟩, .inl ⟨_, _, hs⟩ => have := hi.fall; have := hs.same; omega
  | none, some t', ⟨hk, _, hi⟩, .inr ⟨_, _, ho⟩ => exact absurd ho.rise (h.no_rise hk _)
  | some t, none, .inl ⟨_, _, hs⟩, ⟨hk, _, hi⟩ => have := hi.fall; have := hs.same; omega
  | some t, none, .inr ⟨_, _, ho⟩, ⟨hk, _, hi⟩ => exact absurd ho.rise (h.no_rise hk _)
  | some (y, u), some (y', u'), .inl ⟨e1, e2, _⟩, .inl ⟨e3, e4, _⟩ => simp only at e1 e2 e3 e4; rw [e1, e2, e3, e4]
  | some (y, u), some (y', u'), .inl ⟨_, _, hs⟩, .inr ⟨_, hi, _⟩ => have := hi.fall; have := hs.same; omega
  | some (y, u), some (y', u'), .inr ⟨_, hi, _⟩, .inl ⟨_, _, hs⟩ => have := hi.fall; have := hs.same; omega
  | some (y, u), some (y', u'), .inr ⟨_, hi, ho⟩, .inr ⟨_, _, ho'⟩ =>
    have hk : k ≠ g.k0 := fun e => h.no_fall e _ hi.fall
    simp only at ho ho'
    obtain rfl := h.rise_unique hk ho.rise ho'.rise
    rw [ho.sign ho']

/-- (1b): two charges do not leave at the same place. -/
theorem Border.ok_inj (h : Border q a b g k) {z z' : Λ} {s s' : Bool} {t : Λ × Bool} (h1 : OkB q a b g k z s (some t))
    (h2 : OkB q a b g k z' s' (some t)) : z = z' ∧ s = s' := by
  rcases h1 with ⟨e1, e2, hs⟩ | ⟨_, hi, ho⟩ <;> rcases h2 with ⟨e3, e4, hs'⟩ | ⟨_, hi', ho'⟩
  · exact ⟨e1.symm.trans e3, e2.symm.trans e4⟩
  · rw [← e1] at hs; have := hs.same; have := ho'.rise; omega
  · rw [← e3] at hs'; have := hs'.same; have := ho.rise; omega
  · have hk : k ≠ g.k1 := fun e => h.no_rise e _ ho.rise
    obtain rfl := h.fall_unique hk hi.fall hi'.fall
    exact ⟨rfl, hi.sign hi'⟩

/-- (1c): the charge that enters at `k0` did not come from another place. -/
theorem Border.ok_start (h : Border q a b g k) (hk : k = g.k0) {z : Λ} {s : Bool} {t : Λ × Bool} (h1 : OkB q a b g k z s (some t)) :
    t.1 ≠ g.x0 ∧ t.1 ≠ g.y0 := by
  have h2 : q a g.x0 = q b g.x0 + 1 ∧ q a g.y0 = q b g.y0 + 1 := by
    obtain ⟨_, ⟨_, h1, h2, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩⟩ := h
    · exact ⟨h1, h2⟩
    · exact absurd (hk.symm.trans h0) g.hk
    · exact absurd hk h0
  rcases h1 with ⟨e1, _, hs⟩ | ⟨_, hi, _⟩
  · rw [← e1] at hs
    have := hs.same
    constructor <;> intro e <;> rw [e] at this <;> omega
  · exact absurd hi.fall (h.no_fall hk _)

end Border

section Sum
variable [Fintype C] [Fintype Λ] [DecidableEq Λ] [NeZero N]

open Classical in
/-- The sum over two walks is built from this function: `G i h` is the sum of the weights of all walks with less than `i` steps from the
head `h` to the site `x` at the border `k1`. -/
noncomputable def G (w : Stp N Λ → ℝ) (k1 : ZMod N) (x : Λ) : ℕ → Head N Λ → ℝ
  | 0, _ => 0
  | i + 1, h => (if h.1 = k1 ∧ h.2.1 = x then 1 else 0) + ∑ t : Λ × Bool, w (h, some t) * G w k1 x i (nxt h.1 t)

theorem G_nonneg {w : Stp N Λ → ℝ} (hw : ∀ st, 0 ≤ w st) (k1 : ZMod N) (x : Λ) (i : ℕ) (h : Head N Λ) : 0 ≤ G w k1 x i h := by
  induction i generalizing h with
  | zero => exact le_rfl
  | succ i ih =>
    rw [G]
    refine add_nonneg (by split_ifs <;> norm_num) (sum_nonneg fun t _ => mul_nonneg (hw _) (ih _))

variable (q : C → Λ → ℤ) (g : Geo N Λ)

/-- The step `st` belongs to the history `n`. -/
def Ok (n : ZMod N → C) (st : Stp N Λ) : Prop := OkB q (n st.1.1) (n (st.1.1 + 1)) g st.1.1 st.1.2.1 st.1.2.2 st.2

/-- The signs with which the two charges leave the border `k0`. -/
def Mu (n : ZMod N → C) (sx sy : Bool) : Prop :=
  pOut q (n g.k0) (n (g.k0 + 1)) g.x0 sx ∧ pOut q (n g.k0) (n (g.k0 + 1)) g.y0 sy

/-- The head `h` belongs to the history `n`. -/
def Pres (n : ZMod N → C) (h : Head N Λ) : Prop := pres q (n h.1) (n (h.1 + 1)) h.2.1 h.2.2

open Classical in
/-- The sum over all histories with the signs `sx`, `sy` and the steps `γ`. -/
noncomputable def SS (W : (ZMod N → C) → ℂ) (sx sy : Bool) (γ : Finset (Stp N Λ)) : ℂ :=
  ∑ n, if Mu q g n sx sy ∧ ∀ st ∈ γ, Ok q g n st then W n else 0

variable {q g}

theorem pres_out {n : ZMod N → C} {k : ZMod N} {t : Λ × Bool}
    (h : pOut q (n k) (n (k + 1)) t.1 t.2 ∨ pStay q (n k) (n (k + 1)) t.1 t.2) : Pres q n (nxt k t) := by
  obtain ⟨y, s⟩ := t
  cases s
  · simp only [Pres, nxt, pres, Bool.false_eq_true, if_false]
    rcases h with h | h <;> simp only [pOut, pStay] at h <;> omega
  · simp only [Pres, nxt, pres, if_true, sub_add_cancel]
    rcases h with h | h <;> simp only [pOut, pStay] at h <;> omega

theorem ok_pres {n : ZMod N → C} {h : Head N Λ} {t : Λ × Bool} (ho : Ok q g n (h, some t)) : Pres q n (nxt h.1 t) := by
  refine pres_out ?_
  rcases ho with ⟨e1, e2, hs⟩ | ⟨_, _, ho⟩
  · right; simp only at e1 e2 hs ⊢; rw [e1, e2]; exact hs
  · exact .inl ho

/-- What is known while the curves are followed; `σ` contains the heads at which a curve starts. -/
structure Inv (q : C → Λ → ℤ) (g : Geo N Λ) (W : (ZMod N → C) → ℂ) (sx sy : Bool) (σ : Set (Head N Λ)) (γ : Finset (Stp N Λ))
    (h : Head N Λ) : Prop where
  here : ∀ n, W n ≠ 0 → Mu q g n sx sy → (∀ st ∈ γ, Ok q g n st) → Pres q n h
  inj : ∀ st ∈ γ, ∀ st' ∈ γ, st.1 = st'.1 → st = st'
  new : ∀ st ∈ γ, st.1 ≠ h
  src : ∀ st ∈ γ, st.1 ∈ σ ∨ ∃ st' ∈ γ, ∃ t, st'.2 = some t ∧ nxt st'.1.1 t = st.1
  hsrc : h ∈ σ ∨ ∃ st' ∈ γ, ∃ t, st'.2 = some t ∧ nxt st'.1.1 t = h

/-- The two heads at which the curves start. -/
def starts (g : Geo N Λ) (sx sy : Bool) : Set (Head N Λ) := {nxt g.k0 (g.x0, sx), nxt g.k0 (g.y0, sy)}

variable {W : (ZMod N → C) → ℂ} {sx sy : Bool}

/-- A start is not the end of a step. -/
theorem start_ne (hW : ∀ n, W n ≠ 0 → ∀ k, Border q (n k) (n (k + 1)) g k) {n : ZMod N → C} (hn : W n ≠ 0) {h : Head N Λ}
    {t : Λ × Bool} (ho : Ok q g n (h, some t)) : nxt h.1 t ∉ starts g sx sy := by
  intro hs
  rcases hs with e | e <;> obtain ⟨e1, e2⟩ := nxt_inj e
  · exact ((hW n hn h.1).ok_start e1 ho).1 (by rw [e2])
  · exact ((hW n hn h.1).ok_start e1 ho).2 (by rw [e2])

theorem Inv.insert (hW : ∀ n, W n ≠ 0 → ∀ k, Border q (n k) (n (k + 1)) g k) {σ : Set (Head N Λ)} (hσ : σ ⊆ starts g sx sy)
    {γ : Finset (Stp N Λ)} {h : Head N Λ} (hI : Inv q g W sx sy σ γ h) {t : Λ × Bool} {n : ZMod N → C} (hn : W n ≠ 0)
    (hγ : ∀ st ∈ insert (h, some t) γ, Ok q g n st) : Inv q g W sx sy σ (insert (h, some t) γ) (nxt h.1 t) := by
  have h0 : Ok q g n (h, some t) := hγ _ (mem_insert_self _ _)
  -- the new head is not the source of an old step and not the old head
  have key : ∀ h' : Head N Λ, (h' ∈ σ ∨ ∃ st' ∈ γ, ∃ t, st'.2 = some t ∧ nxt st'.1.1 t = h') → h' ≠ nxt h.1 t := by
    rintro h' (hs | ⟨st', hst', t', e1, e2⟩) e
    · exact start_ne hW hn h0 (hσ (e ▸ hs))
    · obtain ⟨e3, e4⟩ := nxt_inj (e2.trans e)
      have h1 : Ok q g n st' := hγ _ (mem_insert_of_mem hst')
      have h2 : OkB q (n h.1) (n (h.1 + 1)) g h.1 st'.1.2.1 st'.1.2.2 (some t) := by
        have h1' := h1; unfold Ok at h1'; rw [e1, e4, e3] at h1'; exact h1'
      obtain ⟨e5, e6⟩ := (hW n hn h.1).ok_inj h2 h0
      exact hI.new st' hst' (Prod.ext e3 (Prod.ext e5 e6))
  refine ⟨fun n' hn' _ hγ' => ok_pres (hγ' _ (mem_insert_self _ _)), ?_, ?_, ?_, ?_⟩
  · intro st hst st' hst' e
    rcases mem_insert.1 hst with rfl | hst <;> rcases mem_insert.1 hst' with rfl | hst'
    · rfl
    · exact absurd e.symm (hI.new st' hst')
    · exact absurd e (hI.new st hst)
    · exact hI.inj st hst st' hst' e
  · intro st hst
    rcases mem_insert.1 hst with rfl | hst
    · exact key h hI.hsrc
    · exact key _ (hI.src st hst)
  · intro st hst
    rcases mem_insert.1 hst with rfl | hst
    · exact hI.hsrc.imp id fun ⟨st', h1, h2⟩ => ⟨st', mem_insert_of_mem h1, h2⟩
    · exact (hI.src st hst).imp id fun ⟨st', h1, h2⟩ => ⟨st', mem_insert_of_mem h1, h2⟩
  · exact .inr ⟨_, mem_insert_self _ _, t, rfl, rfl⟩

/-- One step: exactly one of the steps from the head `h` belongs to a history. -/
theorem SS_step (hW : ∀ n, W n ≠ 0 → ∀ k, Border q (n k) (n (k + 1)) g k) {σ : Set (Head N Λ)} {γ : Finset (Stp N Λ)} {h : Head N Λ}
    (hI : Inv q g W sx sy σ γ h) : SS q g W sx sy γ = ∑ t : Option (Λ × Bool), SS q g W sx sy (insert (h, t) γ) := by
  classical
  unfold SS
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : W n = 0
  · simp [hn]
  by_cases hc : Mu q g n sx sy ∧ ∀ st ∈ γ, Ok q g n st
  · rw [if_pos hc]
    obtain ⟨t, ht⟩ := (hW n hn h.1).exists_ok (hI.here n hn hc.1 hc.2)
    rw [sum_eq_single t]
    · rw [if_pos ⟨hc.1, fun st hst => (mem_insert.1 hst).elim (fun e => e ▸ ht) (hc.2 st)⟩]
    · intro t' _ ht'
      rw [if_neg]
      rintro ⟨_, h2⟩
      exact ht' ((hW n hn h.1).ok_unique (h2 _ (mem_insert_self _ _)) ht)
    · simp
  · rw [if_neg hc, sum_eq_zero]
    intro t _
    rw [if_neg]
    exact fun h2 => hc ⟨h2.1, fun st hst => h2.2 st (mem_insert_of_mem hst)⟩

/-- If the sum is not zero there is a history with these steps. -/
theorem SS_ne {γ : Finset (Stp N Λ)} (h : SS q g W sx sy γ ≠ 0) : ∃ n, W n ≠ 0 ∧ Mu q g n sx sy ∧ ∀ st ∈ γ, Ok q g n st := by
  classical
  by_contra hc
  refine h (sum_eq_zero fun n _ => ?_)
  split_ifs with h1
  · by_contra hn; exact hc ⟨n, hn, h1⟩
  · rfl

theorem Inv.card {σ : Set (Head N Λ)} {γ : Finset (Stp N Λ)} {h : Head N Λ} (hI : Inv q g W sx sy σ γ h) :
    γ.card ≤ Fintype.card (Head N Λ) :=
  card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) (fun st hst st' hst' e => hI.inj st hst st' hst' e)

section Main
variable (hW : ∀ n, W n ≠ 0 → ∀ k, Border q (n k) (n (k + 1)) g k) {w : Stp N Λ → ℝ} (hw : ∀ st, 0 ≤ w st) (hw1 : ∀ h, w (h, none) = 1)
  {B : ℝ} (hB : 0 ≤ B)
  (hF : ∀ γ : Finset (Stp N Λ), (∀ st ∈ γ, ∀ st' ∈ γ, st.1 = st'.1 → st = st') → (∃ s, ((g.k1, g.x1, s), none) ∈ γ) →
    (∃ s, ((g.k1, g.y1, s), none) ∈ γ) → ‖SS q g W sx sy γ‖ ≤ B * ∏ st ∈ γ, w st)
include hW hw hw1 hB hF

/-- The second curve. -/
theorem second (i : ℕ) : ∀ (γ : Finset (Stp N Λ)) (h : Head N Λ) (z z' : Λ) (s : Bool), (z = g.x1 ∧ z' = g.y1 ∨ z = g.y1 ∧ z' = g.x1) →
    Inv q g W sx sy (starts g sx sy) γ h → ((g.k1, z, s), none) ∈ γ → Fintype.card (Head N Λ) < i + γ.card →
    ‖SS q g W sx sy γ‖ ≤ B * (∏ st ∈ γ, w st) * G w g.k1 z' i h := by
  induction i with
  | zero => intro γ h z z' s _ hI _ hc; have := hI.card; omega
  | succ i ih =>
    intro γ h z z' s hz hI hm hc
    have hP : 0 ≤ B * ∏ st ∈ γ, w st := mul_nonneg hB (prod_nonneg fun st _ => hw st)
    have hnot : ∀ t, (h, t) ∉ γ := fun t ht => hI.new _ ht rfl
    rw [SS_step hW hI, Fintype.sum_option, G, mul_add, mul_sum]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)))
    · by_cases h0 : SS q g W sx sy (insert (h, none) γ) = 0
      · rw [h0, norm_zero]; refine mul_nonneg hP ?_; split_ifs <;> norm_num
      · obtain ⟨n, hn, _, hγ⟩ := SS_ne h0
        obtain ⟨e1, e2, hi⟩ : OkB q (n h.1) (n (h.1 + 1)) g h.1 h.2.1 h.2.2 none := hγ _ (mem_insert_self _ _)
        have h1 : OkB q (n g.k1) (n (g.k1 + 1)) g g.k1 z s none := hγ _ (mem_insert_of_mem hm)
        have hne : h.2.1 ≠ z := fun e => by
          rw [e1, e] at hi
          exact hI.new _ hm (Prod.ext e1.symm (Prod.ext e.symm (h1.2.2.sign hi)))
        have hz' : h.2.1 = z' := by
          rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact e2.resolve_left hne
          · exact e2.resolve_right hne
        have hh : ((g.k1, z', h.2.2), none) ∈ insert (h, none) γ := by
          rw [← e1, ← hz']; exact mem_insert_self _ _
        have hinj : ∀ st ∈ insert (h, none) γ, ∀ st' ∈ insert (h, none) γ, st.1 = st'.1 → st = st' := by
          intro st hst st' hst' e
          rcases mem_insert.1 hst with rfl | hst <;> rcases mem_insert.1 hst' with rfl | hst'
          · rfl
          · exact absurd e.symm (hI.new st' hst')
          · exact absurd e (hI.new st hst)
          · exact hI.inj st hst st' hst' e
        have hb : ‖SS q g W sx sy (insert (h, none) γ)‖ ≤ B * ∏ st ∈ insert (h, none) γ, w st := by
          rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hF _ hinj ⟨s, mem_insert_of_mem hm⟩ ⟨_, hh⟩
          · exact hF _ hinj ⟨_, hh⟩ ⟨s, mem_insert_of_mem hm⟩
        rw [prod_insert (hnot none), hw1, one_mul] at hb
        rw [if_pos ⟨e1, hz'⟩, mul_one]; exact hb
    · by_cases h0 : SS q g W sx sy (insert (h, some t) γ) = 0
      · rw [h0, norm_zero]; exact mul_nonneg hP (mul_nonneg (hw _) (G_nonneg hw _ _ _ _))
      · obtain ⟨n, hn, _, hγ⟩ := SS_ne h0
        have hb := ih (insert (h, some t) γ) (nxt h.1 t) z z' s hz (hI.insert hW subset_rfl hn hγ) (mem_insert_of_mem hm)
          (by rw [card_insert_of_notMem (hnot _)]; omega)
        rw [prod_insert (hnot _)] at hb
        refine hb.trans (le_of_eq (by ring))

/-- The first curve, and then the second one. -/
theorem first {I : ℕ} (hIdef : I = Fintype.card (Head N Λ) + 1) (i : ℕ) : ∀ (γ : Finset (Stp N Λ)) (h : Head N Λ), Inv q g W sx sy {nxt g.k0 (g.x0, sx)} γ h →
    Fintype.card (Head N Λ) < i + γ.card →
    ‖SS q g W sx sy γ‖ ≤ B * (∏ st ∈ γ, w st) *
      (G w g.k1 g.x1 i h * G w g.k1 g.y1 I (nxt g.k0 (g.y0, sy))
        + G w g.k1 g.y1 i h * G w g.k1 g.x1 I (nxt g.k0 (g.y0, sy))) := by
  induction i with
  | zero => intro γ h hI hc; have := hI.card; omega
  | succ i ih =>
    intro γ h hI hc
    set h2 := nxt g.k0 (g.y0, sy) with hh2
    have hP : 0 ≤ B * ∏ st ∈ γ, w st := mul_nonneg hB (prod_nonneg fun st _ => hw st)
    have hnot : ∀ t, (h, t) ∉ γ := fun t ht => hI.new _ ht rfl
    have hsub : ({nxt g.k0 (g.x0, sx)} : Set (Head N Λ)) ⊆ starts g sx sy := by
      intro x hx; exact .inl hx
    have g1 := G_nonneg hw g.k1 g.x1 I h2
    have g2 := G_nonneg hw g.k1 g.y1 I h2
    rw [SS_step hW hI, Fintype.sum_option, G, G, add_mul, add_mul, add_add_add_comm, mul_add, sum_mul, sum_mul, ← sum_add_distrib,
      mul_sum]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)))
    · have hR : 0 ≤ (if h.1 = g.k1 ∧ h.2.1 = g.x1 then (1 : ℝ) else 0) * G w g.k1 g.y1 I h2
          + (if h.1 = g.k1 ∧ h.2.1 = g.y1 then (1 : ℝ) else 0) * G w g.k1 g.x1 I h2 := by
        refine add_nonneg (mul_nonneg ?_ g2) (mul_nonneg ?_ g1) <;> split_ifs <;> norm_num
      by_cases h0 : SS q g W sx sy (insert (h, none) γ) = 0
      · rw [h0, norm_zero]; exact mul_nonneg hP hR
      · obtain ⟨n, hn, _, hγ⟩ := SS_ne h0
        obtain ⟨e1, e2, hi⟩ : OkB q (n h.1) (n (h.1 + 1)) g h.1 h.2.1 h.2.2 none := hγ _ (mem_insert_self _ _)
        -- the second curve starts at a new head
        have hold : ∀ h' : Head N Λ, (h' ∈ ({nxt g.k0 (g.x0, sx)} : Set (Head N Λ)) ∨
            ∃ st' ∈ γ, ∃ t, st'.2 = some t ∧ nxt st'.1.1 t = h') → h' ≠ h2 := by
          rintro h' (hs | ⟨st', hst', t', e3, e4⟩) e
          · have hs' : h' = nxt g.k0 (g.x0, sx) := hs
            have h5 := (nxt_inj (hs'.symm.trans e)).2
            exact g.h0 (congrArg Prod.fst h5)
          · have h6 : Ok q g n (st'.1, some t') := by
              have h7 := hγ _ (mem_insert_of_mem hst'); rwa [← e3]
            exact start_ne (sx := sx) (sy := sy) hW hn h6 (e4.trans e ▸ .inr rfl)
        have hI2 : Inv q g W sx sy (starts g sx sy) (insert (h, none) γ) h2 := by
          refine ⟨fun n' _ hμ _ => pres_out (.inl hμ.2), ?_, ?_, ?_, .inl (.inr rfl)⟩
          · intro st hst st' hst' e
            rcases mem_insert.1 hst with rfl | hst <;> rcases mem_insert.1 hst' with rfl | hst'
            · rfl
            · exact absurd e.symm (hI.new st' hst')
            · exact absurd e (hI.new st hst)
            · exact hI.inj st hst st' hst' e
          · intro st hst
            rcases mem_insert.1 hst with rfl | hst
            · exact hold h hI.hsrc
            · exact hold _ (hI.src st hst)
          · intro st hst
            rcases mem_insert.1 hst with rfl | hst
            · exact hI.hsrc.imp (fun x => hsub x) fun ⟨st', a1, a2⟩ => ⟨st', mem_insert_of_mem a1, a2⟩
            · exact (hI.src st hst).imp (fun x => hsub x) fun ⟨st', a1, a2⟩ => ⟨st', mem_insert_of_mem a1, a2⟩
        rcases e2 with e2 | e2
        · have hb := second hW hw hw1 hB hF I (insert (h, none) γ) h2 g.x1 g.y1 h.2.2 (.inl ⟨rfl, rfl⟩) hI2
            (by rw [← e1, ← e2]; exact mem_insert_self _ _) (by omega)
          rw [prod_insert (hnot none), hw1, one_mul] at hb
          refine hb.trans (mul_le_mul_of_nonneg_left ?_ hP)
          rw [if_pos ⟨e1, e2⟩, one_mul]
          refine le_add_of_nonneg_right (mul_nonneg ?_ g1); split_ifs <;> norm_num
        · have hb := second hW hw hw1 hB hF I (insert (h, none) γ) h2 g.y1 g.x1 h.2.2 (.inr ⟨rfl, rfl⟩) hI2
            (by rw [← e1, ← e2]; exact mem_insert_self _ _) (by omega)
          rw [prod_insert (hnot none), hw1, one_mul] at hb
          refine hb.trans (mul_le_mul_of_nonneg_left ?_ hP)
          rw [if_pos (⟨e1, e2⟩ : h.1 = g.k1 ∧ h.2.1 = g.y1), one_mul]
          refine le_add_of_nonneg_left (mul_nonneg ?_ g2); split_ifs <;> norm_num
    · by_cases h0 : SS q g W sx sy (insert (h, some t) γ) = 0
      · rw [h0, norm_zero]
        exact mul_nonneg hP (add_nonneg (mul_nonneg (mul_nonneg (hw _) (G_nonneg hw _ _ _ _)) g2)
          (mul_nonneg (mul_nonneg (hw _) (G_nonneg hw _ _ _ _)) g1))
      · obtain ⟨n, hn, _, hγ⟩ := SS_ne h0
        have hb := ih (insert (h, some t) γ) (nxt h.1 t) (hI.insert hW hsub hn hγ)
          (by rw [card_insert_of_notMem (hnot _)]; omega)
        rw [prod_insert (hnot _)] at hb
        exact hb.trans (le_of_eq (by ring))

end Main

/-- **Two curves.**  The sum over all histories is bounded by the sum over two independent walks. -/
theorem two_curves (hW : ∀ n, W n ≠ 0 → ∀ k, Border q (n k) (n (k + 1)) g k) {w : Stp N Λ → ℝ} (hw : ∀ st, 0 ≤ w st)
    (hw1 : ∀ h, w (h, none) = 1) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ (sx sy : Bool) (γ : Finset (Stp N Λ)), (∀ st ∈ γ, ∀ st' ∈ γ, st.1 = st'.1 → st = st') → (∃ s, ((g.k1, g.x1, s), none) ∈ γ) →
      (∃ s, ((g.k1, g.y1, s), none) ∈ γ) → ‖SS q g W sx sy γ‖ ≤ B * ∏ st ∈ γ, w st) :
    ‖∑ n, W n‖ ≤ B * ∑ sx : Bool, ∑ sy : Bool,
      (G w g.k1 g.x1 (Fintype.card (Head N Λ) + 1) (nxt g.k0 (g.x0, sx)) * G w g.k1 g.y1 (Fintype.card (Head N Λ) + 1) (nxt g.k0 (g.y0, sy))
      + G w g.k1 g.y1 (Fintype.card (Head N Λ) + 1) (nxt g.k0 (g.x0, sx))
        * G w g.k1 g.x1 (Fintype.card (Head N Λ) + 1) (nxt g.k0 (g.y0, sy))) := by
  classical
  have e : ∑ n, W n = ∑ sx : Bool, ∑ sy : Bool, SS q g W sx sy ∅ := by
    unfold SS
    simp only [notMem_empty, false_imp_iff, implies_true, and_true]
    rw [sum_congr rfl fun sx _ => sum_comm, sum_comm]
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : W n = 0
    · simp [hn]
    have hb := hW n hn g.k0
    have h2 : q (n g.k0) g.x0 = q (n (g.k0 + 1)) g.x0 + 1 ∧ q (n g.k0) g.y0 = q (n (g.k0 + 1)) g.y0 + 1 := by
      obtain ⟨_, ⟨_, h1, h2, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩⟩ := hb
      · exact ⟨h1, h2⟩
      · exact absurd h0 g.hk
      · exact absurd rfl h0
    obtain ⟨u, hu⟩ := hb.out h2.1
    obtain ⟨v, hv⟩ := hb.out h2.2
    rw [sum_eq_single u, sum_eq_single v, if_pos ⟨hu, hv⟩]
    · intro v' _ hv'; rw [if_neg]; exact fun h => hv' (h.2.sign hv)
    · simp
    · intro u' _ hu'; refine sum_eq_zero fun v' _ => ?_; rw [if_neg]; exact fun h => hu' (h.1.sign hu)
    · simp
  rw [e, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun sx _ => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun sy _ => ?_)
  have hI : Inv q g W sx sy {nxt g.k0 (g.x0, sx)} ∅ (nxt g.k0 (g.x0, sx)) :=
    ⟨fun n _ hμ _ => pres_out (.inl hμ.1), by simp, by simp, by simp, .inl rfl⟩
  have h := first hW hw hw1 hB (hF sx sy) rfl (Fintype.card (Head N Λ) + 1) ∅ _ hI (by simp)
  rwa [prod_empty, mul_one] at h

end Sum

end ZeroConductivity
