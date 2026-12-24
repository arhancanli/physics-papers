/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TwoCopiesStatement

/-!
# Products of arcs

A tensor `T : (Λ → Fin 2) → ℂ` is a function of one label `0, 1` for every point of `Λ`.  `Arcs S T W` says: the points of `S` are
joined in pairs `{x, y}`, `T` is the product over the pairs of `M (ℓ x) (ℓ y)`, where the matrices `M` are contractions, and `W` is the
product over the same pairs with the matrix `fl = [[0, 1], [1, 0]]` in the place of every `M`.

* `Arcs.move`: a label is moved from one point to another through a contraction.
* `Arcs.cap`: two labels are contracted with each other; this joins two arcs, or closes one: then the factor of `T` is at most `2`
  in absolute value, and the factor of `W` is `2`.
-/

open Matrix Finset Function
open scoped ComplexConjugate

namespace TwoCopies

/-- The exchange of the two labels. -/
def fl : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a c => if a = c then 0 else 1

theorem Con.mul {M N : Matrix (Fin 2) (Fin 2) ℂ} (hM : Con M) (hN : Con N) : Con (M * N) := fun v => by
  rw [← mulVec_mulVec]; exact (hM _).trans (hN v)

theorem con_one : Con 1 := fun v => by rw [one_mulVec]

theorem con_fl : Con fl := fun v => by
  simp [fl, mulVec, dotProduct, Fin.sum_univ_two, add_comm]

theorem Con.transpose {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : Con M) : Con Mᵀ := fun v => by
  set w := Mᵀ *ᵥ v with hw
  have h1 : ((∑ a, ‖w a‖ ^ 2 : ℝ) : ℂ) = ∑ c, (M *ᵥ star w) c * v c := by
    have e : ∑ c, (M *ᵥ star w) c * v c = ∑ a, star w a * w a := by
      have := dotProduct_mulVec (star w) Mᵀ v
      rw [vecMul_transpose] at this
      exact this.symm
    rw [e]; push_cast
    exact sum_congr rfl fun a _ => by rw [Pi.star_apply, mul_comm]; exact (Complex.mul_conj' (w a)).symm
  have h2 : ∑ a, ‖w a‖ ^ 2 ≤ ∑ c, ‖(M *ᵥ star w) c‖ * ‖v c‖ := by
    have h0 : (0 : ℝ) ≤ ∑ a, ‖w a‖ ^ 2 := by positivity
    calc ∑ a, ‖w a‖ ^ 2 = ‖((∑ a, ‖w a‖ ^ 2 : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg h0]
      _ ≤ _ := by rw [h1]; exact (norm_sum_le _ _).trans (sum_le_sum fun c _ => (norm_mul _ _).le)
  have h3 := sum_mul_sq_le_sq_mul_sq univ (fun c => ‖(M *ᵥ star w) c‖) (fun c => ‖v c‖)
  have h4 := hM (star w)
  have h5 : ∑ a, ‖star w a‖ ^ 2 = ∑ a, ‖w a‖ ^ 2 := by simp
  rw [h5] at h4
  have h6 : (0 : ℝ) ≤ ∑ a, ‖v a‖ ^ 2 := by positivity
  have h7 : (0 : ℝ) ≤ ∑ a, ‖w a‖ ^ 2 := by positivity
  by_contra hc
  push Not at hc
  have h8 : (∑ a, ‖w a‖ ^ 2) ^ 2 ≤ (∑ a, ‖w a‖ ^ 2) * ∑ a, ‖v a‖ ^ 2 :=
    (pow_le_pow_left₀ h7 h2 2).trans (h3.trans (mul_le_mul_of_nonneg_right h4 h6))
  nlinarith

theorem Con.conj {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : Con M) : Con Mᴴ := by
  have h : Con (M.map star) := fun v => by
    have := hM (star v)
    have e : ∀ a, ‖(M.map star *ᵥ v) a‖ = ‖(M *ᵥ star v) a‖ := fun a => by
      rw [← norm_star ((M *ᵥ star v) a)]
      congr 1
      simp [mulVec, dotProduct]
    rw [show ∑ a, ‖star v a‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 by simp] at this
    simp only [e]; exact this
  exact h.transpose

theorem Con.col {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : Con M) (c : Fin 2) : ∑ d, ‖M d c‖ ^ 2 ≤ 1 := by
  have := hM (Pi.single c 1)
  simpa [mulVec_single_one, Pi.single_apply, apply_ite, ite_pow] using this

/-- A closed loop: `|∑ N_dc M_dc| ≤ 2`. -/
theorem Con.loop {M N : Matrix (Fin 2) (Fin 2) ℂ} (hM : Con M) (hN : Con N) : ‖∑ d, ∑ c, N d c * M d c‖ ≤ 2 := by
  have h : ∀ d c, ‖N d c * M d c‖ ≤ (‖N d c‖ ^ 2 + ‖M d c‖ ^ 2) / 2 := fun d c => by
    rw [norm_mul]; nlinarith [sq_nonneg (‖N d c‖ - ‖M d c‖)]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun d _ => (norm_sum_le _ _).trans (sum_le_sum fun c _ => h d c)).trans ?_)
  have a0 := hM.col 0; have a1 := hM.col 1; have b0 := hN.col 0; have b1 := hN.col 1
  simp only [Fin.sum_univ_two] at *
  linarith

section
variable {Λ : Type} [DecidableEq Λ]

/-- The points of `S` are joined in pairs; `T` is the product of contractions over the pairs, `W` the product of `fl`. -/
inductive Arcs : Finset Λ → ((Λ → Fin 2) → ℂ) → ((Λ → Fin 2) → ℂ) → Prop
  | nil {T W : (Λ → Fin 2) → ℂ} (hT : ∀ ℓ, T ℓ = 1) (hW : ∀ ℓ, W ℓ = 1) : Arcs ∅ T W
  | arc {S S' : Finset Λ} {T T' W W' : (Λ → Fin 2) → ℂ} (x y : Λ) (M : Matrix (Fin 2) (Fin 2) ℂ) (h : Arcs S T W)
      (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y) (hM : Con M) (hS : S' = insert x (insert y S))
      (hT : ∀ ℓ, T' ℓ = M (ℓ x) (ℓ y) * T ℓ) (hW : ∀ ℓ, W' ℓ = fl (ℓ x) (ℓ y) * W ℓ) : Arcs S' T' W'

variable {S : Finset Λ} {T W : (Λ → Fin 2) → ℂ}

theorem Arcs.empty {S : Finset Λ} (h : Arcs S T W) (hS : S = ∅) : (∀ ℓ, T ℓ = 1) ∧ ∀ ℓ, W ℓ = 1 := by
  cases h with
  | nil hT hW => exact ⟨hT, hW⟩
  | arc x y M h hx hy hxy hM hS' hT hW => rw [hS'] at hS; exact absurd hS (insert_ne_empty _ _)

/-- The tensors depend only on the labels in `S`. -/
theorem Arcs.local (h : Arcs S T W) : ∀ {ℓ ℓ' : Λ → Fin 2}, (∀ z ∈ S, ℓ z = ℓ' z) → T ℓ = T ℓ' ∧ W ℓ = W ℓ' := by
  induction h with
  | nil hT hW => intro ℓ ℓ' _; simp [hT, hW]
  | arc x y M h hx hy hxy hM hS hT hW ih =>
    intro ℓ ℓ' hz
    subst hS
    have h1 := hz x (by simp); have h2 := hz y (by simp)
    have h3 := ih (ℓ := ℓ) (ℓ' := ℓ') fun z hz' => hz z (by simp [hz'])
    simp [hT, hW, h1, h2, h3.1, h3.2]

theorem Arcs.upd (h : Arcs S T W) {z : Λ} (hz : z ∉ S) (ℓ : Λ → Fin 2) (a : Fin 2) :
    T (update ℓ z a) = T ℓ ∧ W (update ℓ z a) = W ℓ :=
  h.local fun w hw => update_of_ne (fun e => hz (by rw [← e]; exact hw)) _ _

theorem fl_fl (a c : Fin 2) : ∑ d, fl d a * fl d c = if a = c then 1 else 0 := by
  fin_cases a <;> fin_cases c <;> simp [fl]
theorem fl_symm (a c : Fin 2) : fl a c = fl c a := by simp [fl, eq_comm]

/-- A label is moved from the point `y` to the point `x` through the contraction `N`. -/
theorem Arcs.move (h : Arcs S T W) : ∀ {x y : Λ} {N : Matrix (Fin 2) (Fin 2) ℂ}, Con N → y ∈ S → x ∉ S.erase y →
    Arcs (insert x (S.erase y)) (fun ℓ => ∑ c, N (ℓ x) c * T (update ℓ y c)) (fun ℓ => W (update ℓ y (ℓ x))) := by
  induction h with
  | nil hT hW => intro x y N _ hy; simp at hy
  | @arc S S' T T' W W' p q M h hp hq hpq hM hS hT hW ih =>
    intro x y N hN hy hx
    subst hS
    by_cases h1 : y = p
    · subst h1
      have e : (insert y (insert q S)).erase y = insert q S := erase_insert (by simp [hpq, hp])
      rw [e] at hx ⊢
      simp only [mem_insert, not_or] at hx
      refine .arc x q (N * M) h hx.2 hq hx.1 (hN.mul hM) rfl (fun ℓ => ?_) (fun ℓ => ?_)
      · simp only [hT, update_self, update_of_ne hpq.symm, (h.upd hp _ _).1, mul_apply, sum_mul, mul_assoc]
      · simp only [hW, update_self, update_of_ne hpq.symm, (h.upd hp _ _).2]
    by_cases h2 : y = q
    · subst h2
      have e : (insert p (insert y S)).erase y = insert p S := by
        rw [erase_insert_of_ne hpq, erase_insert hq]
      rw [e] at hx ⊢
      simp only [mem_insert, not_or] at hx
      refine .arc p x (M * Nᵀ) h hp hx.2 (Ne.symm hx.1) (hM.mul hN.transpose) (insert_comm _ _ _) (fun ℓ => ?_) (fun ℓ => ?_)
      · simp only [hT, update_self, update_of_ne hpq, (h.upd hq _ _).1, mul_apply, sum_mul, transpose_apply]
        exact sum_congr rfl fun c _ => by ring
      · simp only [hW, update_self, update_of_ne hpq, (h.upd hq _ _).2]
    · have hy' : y ∈ S := by simpa [h1, h2] using hy
      have hx' : x ≠ p ∧ x ≠ q ∧ x ∉ S.erase y := by
        refine ⟨fun e => hx ?_, fun e => hx ?_, fun e => hx ?_⟩
        · subst e; simp [Ne.symm h1]
        · subst e; simp [Ne.symm h2]
        · simp only [mem_erase, mem_insert] at e ⊢; tauto
      refine .arc p q M (ih hN hy' hx'.2.2) ?_ ?_ hpq hM ?_ (fun ℓ => ?_) (fun ℓ => ?_)
      · simp [Ne.symm hx'.1, hp]
      · simp [Ne.symm hx'.2.1, hq]
      · ext z; simp only [mem_erase, mem_insert]
        constructor
        · tauto
        · rintro (rfl | rfl | h | h)
          · exact .inr ⟨Ne.symm h1, .inl rfl⟩
          · exact .inr ⟨Ne.symm h2, .inr (.inl rfl)⟩
          · exact .inl h
          · tauto
      · simp only [hT, update_of_ne (Ne.symm h1), update_of_ne (Ne.symm h2), mul_sum]
        exact sum_congr rfl fun c _ => by ring
      · simp only [hW, update_of_ne (Ne.symm h1), update_of_ne (Ne.symm h2)]

/-- Two labels are contracted with each other. -/
theorem Arcs.cap (h : Arcs S T W) : ∀ {x y : Λ} {N : Matrix (Fin 2) (Fin 2) ℂ}, Con N → x ∈ S → y ∈ S → x ≠ y →
    ∃ (T' W' : (Λ → Fin 2) → ℂ) (α : ℂ) (β : ℝ), Arcs ((S.erase x).erase y) T' W' ∧ ‖α‖ ≤ β ∧
      (∀ ℓ, ∑ d, ∑ c, N d c * T (update (update ℓ x d) y c) = α * T' ℓ) ∧
      ∀ ℓ, ∑ d, ∑ c, fl d c * W (update (update ℓ x d) y c) = β * W' ℓ := by
  induction h with
  | nil hT hW => intro x y N _ hx; simp at hx
  | @arc S S' T T' W W' p q M h hp hq hpq hM hS hT hW ih =>
    intro x y N hN hx hy hxy
    subst hS
    have hloop : ∑ d, ∑ c, fl d c * fl d c = (2 : ℂ) := by simp [fl, Fin.sum_univ_two]; norm_num
    have hloop' : ∑ d, ∑ c, fl d c * fl c d = (2 : ℂ) := by simp [fl, Fin.sum_univ_two]; norm_num
    by_cases h1 : x = p
    · subst h1
      have e : (insert x (insert q S)).erase x = insert q S := erase_insert (by simp [hpq, hp])
      rw [e]
      by_cases h2 : y = q
      · subst h2
        rw [erase_insert hq]
        have u : ∀ ℓ d c, T (update (update ℓ x d) y c) = T ℓ ∧ W (update (update ℓ x d) y c) = W ℓ := fun ℓ d c =>
          ⟨by rw [(h.upd hq _ _).1, (h.upd hp _ _).1], by rw [(h.upd hq _ _).2, (h.upd hp _ _).2]⟩
        refine ⟨T, W, ∑ d, ∑ c, N d c * M d c, 2, h, hM.loop hN, fun ℓ => ?_, fun ℓ => ?_⟩
        · simp only [hT, update_self, update_of_ne hxy, (u _ _ _).1, sum_mul, mul_assoc]
        · push_cast; rw [← hloop]
          simp only [hW, update_self, update_of_ne hxy, (u _ _ _).2, sum_mul, mul_assoc]
      · have hy' : y ∈ S := by simpa [h2, Ne.symm hxy] using hy
        rw [erase_insert_of_ne (Ne.symm h2)]
        have u : ∀ ℓ d c, T (update (update ℓ x d) y c) = T (update ℓ y c) ∧ W (update (update ℓ x d) y c) = W (update ℓ y c) :=
          fun ℓ d c => by rw [update_comm hxy]; exact h.upd hp _ _
        refine ⟨_, _, 1, 1, h.move (x := q) (hM.transpose.mul hN) hy' (by simp [hq]), by simp, fun ℓ => ?_, fun ℓ => ?_⟩
        · simp only [hT, update_self, update_of_ne hxy, update_of_ne (Ne.symm h2), update_of_ne (Ne.symm hpq), (u _ _ _).1, mul_apply,
            transpose_apply, sum_mul, one_mul]
          rw [sum_comm]
          exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring
        · simp only [hW, update_self, update_of_ne hxy, update_of_ne (Ne.symm h2), update_of_ne (Ne.symm hpq), (u _ _ _).2]
          rw [sum_comm]
          have : ∀ c, ∑ d, fl d c * (fl d (ℓ q) * W (update ℓ y c)) = if c = ℓ q then W (update ℓ y c) else 0 := fun c => by
            simp only [← mul_assoc, ← sum_mul, fl_fl]; split_ifs <;> simp
          simp [this]
    by_cases h2 : x = q
    · subst h2
      have e : (insert p (insert x S)).erase x = insert p S := by rw [erase_insert_of_ne hpq, erase_insert hq]
      rw [e]
      by_cases h3 : y = p
      · subst h3
        rw [erase_insert hp]
        have u : ∀ ℓ d c, T (update (update ℓ x d) y c) = T ℓ ∧ W (update (update ℓ x d) y c) = W ℓ := fun ℓ d c =>
          ⟨by rw [(h.upd hp _ _).1, (h.upd hq _ _).1], by rw [(h.upd hp _ _).2, (h.upd hq _ _).2]⟩
        refine ⟨T, W, ∑ d, ∑ c, N d c * Mᵀ d c, 2, h, hM.transpose.loop hN, fun ℓ => ?_, fun ℓ => ?_⟩
        · simp only [hT, update_self, update_of_ne hxy, (u _ _ _).1, sum_mul, mul_assoc, transpose_apply]
        · push_cast; rw [← hloop']
          simp only [hW, update_self, update_of_ne hxy, (u _ _ _).2, sum_mul, mul_assoc]
      · have hy' : y ∈ S := by simpa [h3, Ne.symm hxy] using hy
        rw [erase_insert_of_ne (Ne.symm h3)]
        have u : ∀ ℓ d c, T (update (update ℓ x d) y c) = T (update ℓ y c) ∧ W (update (update ℓ x d) y c) = W (update ℓ y c) :=
          fun ℓ d c => by rw [update_comm hxy]; exact h.upd hq _ _
        refine ⟨_, _, 1, 1, h.move (x := p) (hM.mul hN) hy' (by simp [hp]), by simp, fun ℓ => ?_, fun ℓ => ?_⟩
        · simp only [hT, update_self, update_of_ne hxy, update_of_ne (Ne.symm h3), update_of_ne hpq, (u _ _ _).1, mul_apply,
            sum_mul, one_mul]
          rw [sum_comm]
          exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring
        · simp only [hW, update_self, update_of_ne hxy, update_of_ne (Ne.symm h3), update_of_ne hpq, (u _ _ _).2]
          rw [sum_comm]
          have : ∀ c, ∑ d, fl d c * (fl (ℓ p) d * W (update ℓ y c)) = if c = ℓ p then W (update ℓ y c) else 0 := fun c => by
            simp only [← mul_assoc, ← sum_mul, fl_symm (ℓ p), fl_fl]; split_ifs <;> simp
          simp [this]
    have hx' : x ∈ S := by simpa [h1, h2] using hx
    by_cases h3 : y = p
    · subst h3
      have e : ((insert y (insert q S)).erase x).erase y = insert q (S.erase x) := by
        rw [erase_right_comm, erase_insert (by simp [hpq, hp]), erase_insert_of_ne (Ne.symm h2)]
      rw [e]
      have u : ∀ ℓ d c, T (update (update ℓ x d) y c) = T (update ℓ x d) ∧ W (update (update ℓ x d) y c) = W (update ℓ x d) :=
        fun ℓ d c => h.upd hp _ _
      refine ⟨_, _, 1, 1, h.move (x := q) (hM.transpose.mul hN.transpose) hx' (by simp [hq]), by simp, fun ℓ => ?_, fun ℓ => ?_⟩
      · simp only [hT, update_self, update_of_ne (Ne.symm h2), update_of_ne (Ne.symm hpq), (u _ _ _).1, mul_apply,
          transpose_apply, sum_mul, one_mul]
        exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring
      · simp only [hW, update_self, update_of_ne (Ne.symm h2), update_of_ne (Ne.symm hpq), (u _ _ _).2]
        have : ∀ d, ∑ c, fl d c * (fl c (ℓ q) * W (update ℓ x d)) = if d = ℓ q then W (update ℓ x d) else 0 := fun d => by
          simp only [← mul_assoc, ← sum_mul, fl_symm d, fl_fl]; split_ifs <;> simp
        simp [this]
    by_cases h4 : y = q
    · subst h4
      have e : ((insert p (insert y S)).erase x).erase y = insert p (S.erase x) := by
        rw [erase_right_comm, erase_insert_of_ne hpq, erase_insert hq, erase_insert_of_ne (Ne.symm h1)]
      rw [e]
      have u : ∀ ℓ d c, T (update (update ℓ x d) y c) = T (update ℓ x d) ∧ W (update (update ℓ x d) y c) = W (update ℓ x d) :=
        fun ℓ d c => h.upd hq _ _
      refine ⟨_, _, 1, 1, h.move (x := p) (hM.mul hN.transpose) hx' (by simp [hp]), by simp, fun ℓ => ?_, fun ℓ => ?_⟩
      · simp only [hT, update_self, update_of_ne (Ne.symm h1), update_of_ne hpq, (u _ _ _).1, mul_apply,
          transpose_apply, sum_mul, one_mul]
        exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring
      · simp only [hW, update_self, update_of_ne (Ne.symm h1), update_of_ne hpq, (u _ _ _).2]
        have : ∀ d, ∑ c, fl d c * (fl (ℓ p) c * W (update ℓ x d)) = if d = ℓ p then W (update ℓ x d) else 0 := fun d => by
          simp only [← mul_assoc, ← sum_mul, fl_symm d, fl_symm (ℓ p), fl_fl]; split_ifs <;> simp
        simp [this]
    have hy' : y ∈ S := by simpa [h3, h4] using hy
    obtain ⟨T', W', α, β, hA, hab, hT', hW'⟩ := ih hN hx' hy' hxy
    refine ⟨fun ℓ => M (ℓ p) (ℓ q) * T' ℓ, fun ℓ => fl (ℓ p) (ℓ q) * W' ℓ, α, β,
      .arc p q M hA (by simp [hp]) (by simp [hq]) hpq hM ?_ (fun _ => rfl) (fun _ => rfl), hab, fun ℓ => ?_, fun ℓ => ?_⟩
    · rw [erase_insert_of_ne (Ne.symm h1), erase_insert_of_ne (Ne.symm h2), erase_insert_of_ne (Ne.symm h3), erase_insert_of_ne (Ne.symm h4)]
    · rw [mul_left_comm, ← hT', mul_sum]
      simp only [hT, update_of_ne (Ne.symm h1), update_of_ne (Ne.symm h2), update_of_ne (Ne.symm h3), update_of_ne (Ne.symm h4), mul_sum]
      exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring
    · rw [mul_left_comm, ← hW', mul_sum]
      simp only [hW, update_of_ne (Ne.symm h1), update_of_ne (Ne.symm h2), update_of_ne (Ne.symm h3), update_of_ne (Ne.symm h4), mul_sum]
      exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring
end
end TwoCopies
