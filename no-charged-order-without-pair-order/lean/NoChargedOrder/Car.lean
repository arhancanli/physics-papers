/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Fermion operators and a vanishing lemma for traces

`c x s`, `d x s` are annihilation and creation operators of electrons at the site `x` with spin `s`.
`Phi c d v` is a linear combination of all of them.  If `W Φ(v) = Φ(M v) W` for all `v` and `1 + M` is onto, then `Tr W = 0`
implies that `Tr (W X) = 0` for every even polynomial `X` in the operators (`trace_even_zero`).  So `Tr W ≠ 0` if the inverse of
`W` is such a polynomial (`trace_ne_zero`).  This replaces the formula `Tr W = det (1 + M)`.
-/

open Matrix Finset

namespace NoChargedOrder

/-- The two spin states of an electron. -/
inductive Spin | up | dn
  deriving DecidableEq

instance : Fintype Spin := ⟨{.up, .dn}, fun x => by cases x <;> simp⟩

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {n : Type} [Fintype n] [DecidableEq n]

/-- The canonical anticommutation relations: `c x s` annihilates, `d x s` creates an electron. -/
structure CAR (c d : Λ → Spin → Matrix n n ℂ) : Prop where
  cc : ∀ x s y t, c x s * c y t + c y t * c x s = 0
  dd : ∀ x s y t, d x s * d y t + d y t * d x s = 0
  cd : ∀ x s y t, c x s * d y t + d y t * c x s = if x = y ∧ s = t then 1 else 0

/-- `∑ f_x a_x`. -/
def lin (a : Λ → Matrix n n ℂ) : (Λ → ℂ) →ₗ[ℂ] Matrix n n ℂ where
  toFun f := ∑ x, f x • a x
  map_add' f g := by simp [add_smul, sum_add_distrib]
  map_smul' r f := by simp [mul_smul, smul_sum]

omit [DecidableEq Λ] [DecidableEq n] in
theorem lin_apply (a : Λ → Matrix n n ℂ) (f : Λ → ℂ) : lin a f = ∑ x, f x • a x := rfl

omit [DecidableEq Λ] [DecidableEq n] in
theorem lin_anti (a b : Λ → Matrix n n ℂ) (h : ∀ x y, a x * b y + b y * a x = 0) (f g : Λ → ℂ) :
    lin a f * lin b g + lin b g * lin a f = 0 := by
  rw [lin_apply, lin_apply, sum_mul_sum, sum_mul_sum, sum_comm (s := univ) (t := univ) (f := fun i j => (g i • b i) * (f j • a j)),
    ← sum_add_distrib]
  refine sum_eq_zero fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_eq_zero fun y _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (g y), ← smul_add, h, smul_zero]

theorem lin_anti_one (a b : Λ → Matrix n n ℂ) (h : ∀ x y, a x * b y + b y * a x = if x = y then 1 else 0) (f g : Λ → ℂ) :
    lin a f * lin b g + lin b g * lin a f = (∑ x, f x * g x) • (1 : Matrix n n ℂ) := by
  rw [lin_apply, lin_apply, sum_mul_sum, sum_mul_sum, sum_comm (s := univ) (t := univ) (f := fun i j => (g i • b i) * (f j • a j)),
    ← sum_add_distrib, sum_smul]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib, sum_eq_single x]
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (g x), ← smul_add, h, if_pos rfl]
  · intro y _ hy
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (g y), ← smul_add, h, if_neg (Ne.symm hy), smul_zero]
  · simp

/-- Coefficients of a linear combination of all operators: of `c x up`, `d x dn`, `c x dn`, `d x up`. -/
abbrev Coef (Λ : Type) := (Λ → ℂ) × (Λ → ℂ) × (Λ → ℂ) × (Λ → ℂ)

/-- `∑_x v₁ c_{x↑} + v₂ c*_{x↓} + v₃ c_{x↓} + v₄ c*_{x↑}`. -/
def Phi (c d : Λ → Spin → Matrix n n ℂ) : Coef Λ →ₗ[ℂ] Matrix n n ℂ where
  toFun v := lin (c · .up) v.1 + lin (d · .dn) v.2.1 + lin (c · .dn) v.2.2.1 + lin (d · .up) v.2.2.2
  map_add' v w := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' r v := by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply]

omit [DecidableEq Λ] [DecidableEq n] in
theorem Phi_apply (c d : Λ → Spin → Matrix n n ℂ) (v : Coef Λ) :
    Phi c d v = lin (c · .up) v.1 + lin (d · .dn) v.2.1 + lin (c · .dn) v.2.2.1 + lin (d · .up) v.2.2.2 := rfl

/-- The scalar `Φ(v) Φ(w) + Φ(w) Φ(v)`. -/
def pairing (v w : Coef Λ) : ℂ :=
  (∑ x, v.1 x * w.2.2.2 x) + (∑ x, w.1 x * v.2.2.2 x) + (∑ x, v.2.2.1 x * w.2.1 x) + ∑ x, w.2.2.1 x * v.2.1 x

theorem Phi_anti {c d : Λ → Spin → Matrix n n ℂ} (h : CAR c d) (v w : Coef Λ) :
    Phi c d v * Phi c d w + Phi c d w * Phi c d v = pairing v w • (1 : Matrix n n ℂ) := by
  obtain ⟨v1, v2, v3, v4⟩ := v
  obtain ⟨w1, w2, w3, w4⟩ := w
  have cc := fun s t f g => lin_anti (c · s) (c · t) (fun x y => h.cc x s y t) f g
  have dd := fun s t f g => lin_anti (d · s) (d · t) (fun x y => h.dd x s y t) f g
  have cd := fun s t (hst : s ≠ t) f g => lin_anti (c · s) (d · t) (fun x y => by rw [h.cd, if_neg (by simp [hst])]) f g
  have cd1 := fun s f g => lin_anti_one (c · s) (d · s) (fun x y => by rw [h.cd]; simp) f g
  simp only [Phi_apply, pairing, add_smul]
  rw [← cd1 .up v1 w4, ← cd1 .up w1 v4, ← cd1 .dn v3 w2, ← cd1 .dn w3 v2]
  have e : ∀ a b : Matrix n n ℂ, a + b = 0 → a = -b := fun a b h => eq_neg_of_add_eq_zero_left h
  simp only [mul_add, add_mul]
  rw [e _ _ (cc .up .up v1 w1), e _ _ (cc .up .dn v1 w3), e _ _ (cc .dn .up v3 w1), e _ _ (cc .dn .dn v3 w3),
    e _ _ (dd .up .up v4 w4), e _ _ (dd .up .dn v4 w2), e _ _ (dd .dn .up v2 w4), e _ _ (dd .dn .dn v2 w2),
    e _ _ (cd .up .dn (by decide) v1 w2), e _ _ (cd .dn .up (by decide) v3 w4), e _ _ (cd .up .dn (by decide) w1 v2),
    e _ _ (cd .dn .up (by decide) w3 v4)]
  abel

theorem Phi_inj {c d : Λ → Spin → Matrix n n ℂ} [Nonempty n] (h : CAR c d) (v : Coef Λ) (hv : Phi c d v = 0) : v = 0 := by
  have key : ∀ w, pairing v w = 0 := fun w => by
    have := Phi_anti h v w
    rw [hv, zero_mul, mul_zero, add_zero] at this
    exact (smul_eq_zero.1 this.symm).resolve_right one_ne_zero
  obtain ⟨v1, v2, v3, v4⟩ := v
  simp only [Prod.mk_eq_zero]
  refine ⟨funext fun x => ?_, funext fun x => ?_, funext fun x => ?_, funext fun x => ?_⟩
  · simpa [pairing, Pi.single_apply] using key (0, 0, 0, Pi.single x 1)
  · simpa [pairing, Pi.single_apply] using key (0, 0, Pi.single x 1, 0)
  · simpa [pairing, Pi.single_apply] using key (0, Pi.single x 1, 0, 0)
  · simpa [pairing, Pi.single_apply] using key (Pi.single x 1, 0, 0, 0)

/-! ### Traces with a word -/

section Wick
variable {V : Type} [AddCommGroup V] [Module ℂ V] (Φ : V →ₗ[ℂ] Matrix n n ℂ)

/-- The algebra of even polynomials. -/
def evenAlg : Subalgebra ℂ (Matrix n n ℂ) := Algebra.adjoin ℂ {X | ∃ v w, X = Φ v * Φ w}

theorem mul_mem_even (v w : V) : Φ v * Φ w ∈ evenAlg Φ := Algebra.subset_adjoin ⟨v, w, rfl⟩

theorem pass (B : V → V → ℂ) (hB : ∀ v w, Φ v * Φ w + Φ w * Φ v = B v w • (1 : Matrix n n ℂ)) (W : Matrix n n ℂ) (u : V) :
    ∀ (l pre : List V), (∀ l' : List V, l'.length + 1 = pre.length + l.length → trace (W * (l'.map Φ).prod) = 0) →
      trace (W * ((pre.map Φ).prod * Φ u * (l.map Φ).prod))
        = (-1) ^ l.length * trace (W * ((pre.map Φ).prod * (l.map Φ).prod * Φ u)) := by
  intro l
  induction l with
  | nil => intro pre _; simp
  | cons w t ih =>
    intro pre h
    have e1 : (pre.map Φ).prod * Φ u * ((w :: t).map Φ).prod
        = B u w • ((pre ++ t).map Φ).prod - ((pre ++ [w]).map Φ).prod * Φ u * (t.map Φ).prod := by
      have h2 : Φ u * Φ w = B u w • (1 : Matrix n n ℂ) - Φ w * Φ u := by rw [← hB u w, add_sub_cancel_right]
      calc (pre.map Φ).prod * Φ u * ((w :: t).map Φ).prod = (pre.map Φ).prod * (Φ u * Φ w) * (t.map Φ).prod := by
            simp [mul_assoc]
        _ = _ := by rw [h2]; simp [mul_sub, sub_mul, mul_assoc]
    rw [e1, mul_sub, trace_sub, mul_smul_comm, trace_smul, h (pre ++ t) (by simp; omega), smul_zero, zero_sub,
      ih (pre ++ [w]) (fun l' hl' => h l' (by simp at hl' ⊢; omega))]
    simp [pow_succ, mul_assoc]

theorem trace_words_zero (B : V → V → ℂ) (hB : ∀ v w, Φ v * Φ w + Φ w * Φ v = B v w • (1 : Matrix n n ℂ)) (W : Matrix n n ℂ)
    (M : V → V) (hM : ∀ v, W * Φ v = Φ (M v) * W) (hs : ∀ u, ∃ v, v + M v = u) (h0 : trace W = 0) :
    ∀ (k : ℕ) (l : List V), l.length = 2 * k → trace (W * (l.map Φ).prod) = 0 := by
  intro k
  induction k with
  | zero => intro l hl; simpa [List.length_eq_zero_iff.1 (by simpa using hl)] using h0
  | succ k ih =>
    intro l hl
    match l, hl with
    | u :: l, hl =>
      obtain ⟨v, rfl⟩ := hs u
      have hl' : l.length = 2 * k + 1 := by simp at hl; omega
      have p := pass Φ B hB W (M v) l [] (fun l' h' => ih l' (by simp at h'; omega))
      have h1 : trace (W * (Φ v * (l.map Φ).prod)) = trace (W * ((l.map Φ).prod * Φ (M v))) := by
        rw [← mul_assoc, hM, mul_assoc, trace_mul_comm, mul_assoc]
      simp only [List.map_nil, List.prod_nil, one_mul] at p
      rw [List.map_cons, List.prod_cons, map_add, add_mul, mul_add, trace_add, h1, p, hl']
      simp [pow_succ, pow_mul]

theorem trace_even_zero (B : V → V → ℂ) (hB : ∀ v w, Φ v * Φ w + Φ w * Φ v = B v w • (1 : Matrix n n ℂ)) (W : Matrix n n ℂ)
    (M : V → V) (hM : ∀ v, W * Φ v = Φ (M v) * W) (hs : ∀ u, ∃ v, v + M v = u) (h0 : trace W = 0) (X : Matrix n n ℂ)
    (hX : X ∈ evenAlg Φ) : trace (W * X) = 0 := by
  have hX' : X ∈ Submodule.span ℂ (Submonoid.closure {X | ∃ v w, X = Φ v * Φ w} : Set (Matrix n n ℂ)) := by
    rw [← Algebra.adjoin_eq_span]; exact hX
  have key : ∀ Y ∈ Submonoid.closure {X | ∃ v w, X = Φ v * Φ w}, ∃ k, ∃ l : List V, l.length = 2 * k ∧ Y = (l.map Φ).prod := by
    intro Y hY
    induction hY using Submonoid.closure_induction with
    | mem Y hY => obtain ⟨v, w, rfl⟩ := hY; exact ⟨1, [v, w], rfl, by simp⟩
    | one => exact ⟨0, [], rfl, by simp⟩
    | mul Y Z _ _ h1 h2 =>
      obtain ⟨k, l, hl, rfl⟩ := h1
      obtain ⟨k', l', hl', rfl⟩ := h2
      exact ⟨k + k', l ++ l', by simp [hl, hl']; ring, by simp⟩
  clear hX
  induction hX' using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨k, l, hl, rfl⟩ := key Y hY
    exact trace_words_zero Φ B hB W M hM hs h0 k l hl
  | zero => simp
  | add Y Z _ _ h1 h2 => rw [mul_add, trace_add, h1, h2, add_zero]
  | smul r Y _ h => rw [mul_smul_comm, trace_smul, h, smul_zero]

/-- If `W` acts on the operators by `M`, `1 + M` is onto and the inverse of `W` is an even polynomial, then `Tr W ≠ 0`. -/
theorem trace_ne_zero [Nonempty n] (B : V → V → ℂ) (hB : ∀ v w, Φ v * Φ w + Φ w * Φ v = B v w • (1 : Matrix n n ℂ))
    (W : Matrix n n ℂ) (M : V → V) (hM : ∀ v, W * Φ v = Φ (M v) * W) (hs : ∀ u, ∃ v, v + M v = u) (W' : Matrix n n ℂ)
    (hW : W * W' = 1) (hW' : W' ∈ evenAlg Φ) : trace W ≠ 0 := fun h0 => by
  have := trace_even_zero Φ B hB W M hM hs h0 W' hW'
  rw [hW, trace_one] at this
  exact Fintype.card_ne_zero (Nat.cast_eq_zero.1 this)

end Wick

end NoChargedOrder
