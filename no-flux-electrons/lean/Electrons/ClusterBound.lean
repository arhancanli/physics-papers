/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.Insertions
import Electrons.Conjugation

/-!
# The cluster bound for one slot

* `W r V p X c`: `X` is a combination of products of letters of the blocks `V`, `p` holds for the number of letters of each product, `c` bounds
  `∑ |coefficient| r^(number of letters)`; `W_exp`: `e^X - 1` for quadratic `X`;
* `Cl_ks`: the insertions `𝒯 (X e^{∑ S_i})` satisfy what the induction of `Electrons/Induction.lean` needs, with constants that do not depend on the volume.
-/

open Matrix Finset
open scoped ComplexConjugate Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section words
variable {Λ A₀ J : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype J] [LinearOrder J] {N : ℕ}

abbrev Lt (Λ J : Type) (N : ℕ) : Type := (Fin N × Λ) × (J ×ₗ Bool)
def word (L : List (Lt Λ J N)) : Mat (Λ ×ₗ Ext A₀ (Fin N × J)) := (L.map fun q => bS q.1 q.2).prod

theorem word_append (L L' : List (Lt Λ J N)) : word (A₀ := A₀) (L ++ L') = word L * word L' := by unfold word; rw [List.map_append, List.prod_append]

theorem word_BL {l : List (Fin N × Λ)} (hl : l.Nodup) (ha : ∀ i, i ∈ l) (L : List (Lt Λ J N)) :
    word (A₀ := A₀) L = 0 ∨ ∃ (c : ℂ) (z : Fin N × Λ → Finset (J ×ₗ Bool)), ‖c‖ = 1 ∧ (l.map fun i => (z i).card).sum = L.length ∧
      (∀ i, (z i).Nonempty → ∃ q ∈ L, i = q.1) ∧ word (A₀ := A₀) L = c • BL bS z l := by
  induction L using List.reverseRecOn with
  | nil => right; exact ⟨1, fun _ => ∅, norm_one, by simp, fun i h => absurd h (by simp), by rw [BL_empty, one_smul]; rfl⟩
  | append_singleton L q ih =>
    have e : word (A₀ := A₀) (L ++ [q]) = word L * bS q.1 q.2 := by
      rw [word_append]; congr 1; unfold word; rw [List.map_singleton, List.prod_singleton]
    rcases ih with h | ⟨c, z, h1, h2, h3, h4⟩
    · left; rw [e, h, zero_mul]
    · rcases BL_mul (b := bS (A₀ := A₀)) bS_anti q.2 l hl q.1 (ha _) z with h5 | ⟨c', z', k1, k2, k3, k4⟩
      · left; rw [e, h4, smul_mul_assoc, h5, smul_zero]
      · right
        refine ⟨c * c', z', by rw [norm_mul, h1, k1, one_mul], by rw [k2, h2, List.length_append, List.length_singleton], fun i hi => ?_,
          by rw [e, h4, smul_mul_assoc, k4, smul_smul]⟩
        rcases k3 i hi with h6 | h6
        · obtain ⟨r, hr, e'⟩ := h3 i h6; exact ⟨r, List.mem_append_left _ hr, e'⟩
        · exact ⟨q, by simp, h6⟩

theorem word_long (L : List (Lt Λ J N)) (hL : N * Fintype.card Λ * Fintype.card (J ×ₗ Bool) < L.length) : word (A₀ := A₀) L = 0 := by
  have hnd := mic_nodup (N := N) (nodup_toList (univ : Finset Λ))
  have hmem := mic_mem (N := N) fun x : Λ => mem_toList.2 (mem_univ x)
  rcases word_BL (A₀ := A₀) hnd hmem L with h | ⟨c, z, -, h2, -, -⟩
  · exact h
  · exfalso
    have h1 : ((mic N (univ : Finset Λ).toList).map fun i => (z i).card).sum ≤ ((mic N (univ : Finset Λ).toList).map fun i => (z i).card).length * Fintype.card (J ×ₗ Bool) := by
      have := List.sum_le_card_nsmul ((mic N (univ : Finset Λ).toList).map fun i => (z i).card) (Fintype.card (J ×ₗ Bool)) fun a ha => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha; exact card_le_univ _
      rwa [smul_eq_mul] at this
    have h3 : (mic N (univ : Finset Λ).toList).length = N * Fintype.card Λ := by
      rw [← List.toFinset_card_of_nodup hnd]
      have : (mic N (univ : Finset Λ).toList).toFinset = univ := by ext i; simp [hmem i]
      rw [this, card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [List.length_map, h3, h2] at h1
    exact not_le.2 hL h1

theorem word_loc {V : Finset Λ} {L : List (Lt Λ J N)} (hL : ∀ q ∈ L, q.1.2 ∈ V) (he : Even L.length) : Loc V (word (A₀ := A₀) L) := by
  refine ⟨fun G hG => (comm_list' _ _ fun q hq => ?_).symm, ?_⟩
  · obtain ⟨⟨n, x⟩, ⟨j, τ⟩⟩ := q
    cases τ
    · exact (hG x (hL _ hq) (st (n, j) false)).1.symm
    · exact (hG x (hL _ hq) (st (n, j) true)).2.symm
  · have key : ∀ L : List (Lt Λ J N), P * word (A₀ := A₀) L = (-1 : ℂ) ^ L.length • (word L * P) := fun L => by
      induction L with
      | nil => unfold word; simp
      | cons q L ih =>
        have e : word (A₀ := A₀) (q :: L) = bS q.1 q.2 * word L := by unfold word; rw [List.map_cons, List.prod_cons]
        have h : P * bS (A₀ := A₀) q.1 q.2 = -(bS q.1 q.2 * P) := by
          obtain ⟨⟨n, x⟩, ⟨j, τ⟩⟩ := q
          cases τ
          · exact P_a _
          · exact P_aH _
        rw [e, ← mul_assoc, h, neg_mul, mul_assoc, ih, mul_smul_comm, List.length_cons, pow_succ, mul_neg_one, neg_smul, mul_assoc]
    show _ * P = P * _
    rw [key, he.neg_one_pow, one_smul]

variable {ω : J → A₀ → ℝ} {c0 : FreeAlgebra ℝ (A₀ × A₀)} {ri : Λ → Mat (Λ ×ₗ A₀)} {b q : ℝ}

theorem TR_add (X Y : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) : TR ω c0 (X + Y) = TR ω c0 X + TR ω c0 Y := by unfold TR; rw [add_mul, TT_add]
theorem TR_smul (c : ℂ) (X : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) : TR ω c0 (c • X) = c • TR ω c0 X := by unfold TR; rw [smul_mul_assoc, TT_smul]
theorem TR_zero : TR ω c0 (0 : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) = 0 := by unfold TR; rw [zero_mul, TT_zero]
theorem TR_sum {ι : Type} (s : Finset ι) (X : ι → Mat (Λ ×ₗ Ext A₀ (Fin N × J))) : TR ω c0 (∑ i ∈ s, X i) = ∑ i ∈ s, TR ω c0 (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, TR_zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, TR_add, ih]

/-- `𝒯 1`, the evolution of single blocks. -/
def w0 (ω : J → A₀ → ℝ) (c0 : FreeAlgebra ℝ (A₀ × A₀)) (Λ : Type) [Fintype Λ] [LinearOrder Λ] (N : ℕ) : Mat (Λ ×ₗ A₀) := TR (Λ := Λ) (N := N) ω c0 1

theorem w0_eq : w0 ω c0 Λ N = Qe ω c0 (mic N (univ : Finset Λ).toList) fun _ => ∅ := by
  have h := TT_BL ω c0 (List.Perm.refl (univ : Finset Λ).toList) (N := N) fun _ => ∅
  rw [BL_empty, TT_Qp] at h
  unfold w0 TR; rw [h]; simp

theorem w0_inv (hs : Sl ω c0 ri b q) : ∃ w1, w0 ω c0 Λ N * w1 = 1 ∧ w1 * w0 ω c0 Λ N = 1 := by rw [w0_eq]; exact Qe_inv hs _

theorem sym_word (hs : Sl ω c0 ri b q) {V : Finset Λ} {L : List (Lt Λ J N)} (hL : ∀ q ∈ L, q.1.2 ∈ V) (he : Even L.length) :
    ∃ T, TR ω c0 (word L) = T * w0 ω c0 Λ N ∧ Loc V T ∧ ‖T‖ ≤ ((b ^ 4) ^ N) ^ V.card * q ^ L.length := by
  have hnd := mic_nodup (N := N) (nodup_toList (univ : Finset Λ))
  have hmem := mic_mem (N := N) fun x : Λ => mem_toList.2 (mem_univ x)
  have b0 : 0 ≤ b := zero_le_one.trans hs.b1
  rcases word_BL (A₀ := A₀) hnd hmem L with h | ⟨c, z, h1, h2, h3, h4⟩
  · refine ⟨0, by rw [h, TR_zero, zero_mul], ?_, ?_⟩
    · have := (Loc.one (A := A₀) V).sub (Loc.one V); rwa [sub_self] at this
    · rw [norm_zero]; exact mul_nonneg (by positivity) (pow_nonneg hs.q0.le _)
  · obtain ⟨T, t1, t2, t3, t4⟩ := Qe_fac hs (V := V) z (fun i hi => by obtain ⟨r, hr, e⟩ := h3 i hi; rw [e]; exact hL r hr) (mic N (univ : Finset Λ).toList)
    have h5 := TT_BL ω c0 (List.Perm.refl (univ : Finset Λ).toList) (N := N) z
    rw [TT_Qp, t1, ← w0_eq] at h5
    have hcnt : ((mic N (univ : Finset Λ).toList).filter fun i => i.2 ∈ V).length = N * V.card := by
      rw [← List.toFinset_card_of_nodup (hnd.filter _)]
      have : ((mic N (univ : Finset Λ).toList).filter fun i => i.2 ∈ V).toFinset = univ ×ˢ V := by ext i; simp [hmem i]
      rw [this, card_product, card_univ, Fintype.card_fin]
    refine ⟨(c * (-1) ^ Nat.choose ((mic N (univ : Finset Λ).toList).map fun i => (z i).card).sum 2) • T, ?_, ?_, ?_⟩
    · rw [h4, TR_smul]; unfold TR; rw [h5, smul_smul, smul_mul_assoc]
    · refine Loc.smul _ ⟨t2, ?_⟩
      show T * P = P * T
      rw [t3, h2, he.neg_one_pow, one_smul]
    · rw [norm_smul, norm_mul, h1, norm_pow, norm_neg, norm_one, one_pow, one_mul, one_mul, ← h2]
      rw [hcnt, pow_mul] at t4; exact t4
end words

section W
variable {Λ A₀ J : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype J] [LinearOrder J] {N : ℕ}

/-- See the header. -/
def W (r : ℝ) (V : Finset Λ) (p : ℕ → Prop) (X : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) (c : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (γ : ι → ℂ) (L : ι → List (Lt Λ J N)), (∀ i, (∀ q ∈ L i, q.1.2 ∈ V) ∧ p (L i).length) ∧ X = ∑ i, γ i • word (L i) ∧
    ∑ i, ‖γ i‖ * r ^ (L i).length ≤ c

variable {r : ℝ} {V V' : Finset Λ} {p p' : ℕ → Prop} {X Y : Mat (Λ ×ₗ Ext A₀ (Fin N × J))} {c c' : ℝ}
theorem W.mono (h : W r V p X c) (hV : V ⊆ V') (hp : ∀ n, p n → p' n) (hc : c ≤ c') : W r V' p' X c' := by
  obtain ⟨ι, i1, γ, L, h1, h2, h3⟩ := h
  exact ⟨ι, i1, γ, L, fun i => ⟨fun q hq => hV ((h1 i).1 q hq), hp _ (h1 i).2⟩, h2, h3.trans hc⟩
theorem W_zero (hc : 0 ≤ c) : W r V p (0 : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) c := ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, by simp, by simpa using hc⟩
theorem W_word {L : List (Lt Λ J N)} (hL : ∀ q ∈ L, q.1.2 ∈ V) (hp : p L.length) : W r V p (word (A₀ := A₀) L) (r ^ L.length) :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => L, fun _ => ⟨hL, hp⟩, by simp, by simp⟩
theorem W.add (h : W r V p X c) (h' : W r V p Y c') : W r V p (X + Y) (c + c') := by
  obtain ⟨ι, i1, γ, L, h1, h2, h3⟩ := h
  obtain ⟨ι', i1', γ', L', k1, k2, k3⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim γ γ', Sum.elim L L', ?_, ?_, ?_⟩
  · rintro (i | i); exacts [h1 i, k1 i]
  · rw [Fintype.sum_sum_type, h2, k2]; rfl
  · rw [Fintype.sum_sum_type]; exact add_le_add h3 k3
theorem W.smul (z : ℂ) (h : W r V p X c) : W r V p (z • X) (‖z‖ * c) := by
  obtain ⟨ι, i1, γ, L, h1, h2, h3⟩ := h
  refine ⟨ι, i1, fun i => z * γ i, L, h1, ?_, ?_⟩
  · rw [h2, smul_sum]; exact sum_congr rfl fun i _ => by rw [smul_smul]
  · calc _ = ‖z‖ * ∑ i, ‖γ i‖ * r ^ (L i).length := by rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [norm_mul, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
theorem W.neg (h : W r V p X c) : W r V p (-X) c := by
  have := h.smul (-1); rwa [neg_one_smul, norm_neg, norm_one, one_mul] at this
theorem W.sum {ι : Type} (s : Finset ι) {X : ι → Mat (Λ ×ₗ Ext A₀ (Fin N × J))} {c : ι → ℝ} (h : ∀ i ∈ s, W r V p (X i) (c i)) : W r V p (∑ i ∈ s, X i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty]; exact W_zero (le_refl _)
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi]; exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))
theorem W.mul {p'' : ℕ → Prop} (hr : 0 ≤ r) (h : W r V p X c) (h' : W r V' p' Y c') (hp : ∀ n n', p n → p' n' → p'' (n + n')) : W r (V ∪ V') p'' (X * Y) (c * c') := by
  obtain ⟨ι, i1, γ, L, h1, h2, h3⟩ := h
  obtain ⟨ι', i1', γ', L', k1, k2, k3⟩ := h'
  have c0 : 0 ≤ c := (sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr _)).trans h3
  refine ⟨ι × ι', inferInstance, fun i => γ i.1 * γ' i.2, fun i => L i.1 ++ L' i.2, fun i => ⟨fun q hq => ?_, ?_⟩, ?_, ?_⟩
  · rcases List.mem_append.1 hq with hq | hq
    · exact mem_union_left _ ((h1 i.1).1 q hq)
    · exact mem_union_right _ ((k1 i.2).1 q hq)
  · rw [List.length_append]; exact hp _ _ (h1 i.1).2 (k1 i.2).2
  · rw [h2, k2, sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [word_append, smul_mul_assoc, mul_smul_comm, smul_smul]
  · calc _ = (∑ i, ‖γ i‖ * r ^ (L i).length) * ∑ j, ‖γ' j‖ * r ^ (L' j).length := by
          rw [sum_mul_sum, Fintype.sum_prod_type]
          exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [norm_mul, List.length_append, pow_add]; ring
      _ ≤ _ := mul_le_mul h3 k3 (sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) c0
theorem W.nonneg (hr : 0 ≤ r) (h : W r V p X c) : 0 ≤ c := by
  obtain ⟨ι, i1, γ, L, h1, h2, h3⟩ := h
  exact (sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr _)).trans h3
theorem W_one : W r V Even (1 : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) 1 := by
  have := W_word (r := r) (V := V) (p := Even) (A₀ := A₀) (L := ([] : List (Lt Λ J N))) (by simp) (by simp)
  simpa [word] using this
theorem W.loc (h : W r V Even X c) : Loc V X := by
  obtain ⟨ι, i1, γ, L, h1, h2, h3⟩ := h
  rw [h2]; exact Loc.sum _ fun i => (word_loc (h1 i).1 (h1 i).2).smul _

/-- `e^X - 1` for a quadratic `X`. -/
theorem W_exp (hr : 0 ≤ r) (h : W r V (· = 2) X c) (hc : c ≤ 1 / 2) : W r V Even (NormedSpace.exp X - 1) (2 * c) := by
  have c0 := h.nonneg hr
  have hpow : ∀ n : ℕ, W r V (· = 2 * n) (X ^ n) (c ^ n) := fun n => by
    induction n with
    | zero =>
      have := W_word (r := r) (V := V) (p := (· = 2 * 0)) (A₀ := A₀) (L := ([] : List (Lt Λ J N))) (by simp) (by simp)
      simpa [word] using this
    | succ n ih =>
      rw [pow_succ, pow_succ]
      have := ih.mul (p'' := (· = 2 * (n + 1))) hr h fun a b ha hb => by
        have h1 : a = 2 * n := ha
        have h2 : b = 2 := hb
        show a + b = 2 * (n + 1); omega
      rwa [union_self] at this
  obtain ⟨M, hM⟩ : ∃ M, M = N * Fintype.card Λ * Fintype.card (J ×ₗ Bool) := ⟨_, rfl⟩
  have hnil : ∀ n, M < n → X ^ n = 0 := fun n hn => by
    obtain ⟨ι, i1, γ, L, h1, h2, -⟩ := hpow n
    rw [h2]; exact sum_eq_zero fun i _ => by
      have h4 : (L i).length = 2 * n := (h1 i).2
      rw [word_long _ (by rw [h4, ← hM]; omega), smul_zero]
  have hexp : NormedSpace.exp X - 1 = ∑ n ∈ range M, (((n + 1).factorial : ℂ)⁻¹) • X ^ (n + 1) := by
    have h1 : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • X ^ k) (∑ k ∈ range (M + 1), ((k.factorial : ℂ)⁻¹) • X ^ k) :=
      hasSum_sum_of_ne_finset_zero fun k hk => by rw [hnil k (by rw [mem_range] at hk; omega), smul_zero]
    rw [(hasSum_exp X).unique h1, sum_range_succ']; simp
  rw [hexp]
  have h2 : W r V Even (∑ n ∈ range M, (((n + 1).factorial : ℂ)⁻¹) • X ^ (n + 1)) (∑ n ∈ range M, c * (1 / 2) ^ n) := by
    refine W.sum _ fun n _ => ((hpow (n + 1)).smul _).mono (subset_refl _) (fun a ha => (show a = 2 * (n + 1) from ha) ▸ even_two_mul _) ?_
    have h3 : ‖(((n + 1).factorial : ℂ)⁻¹)‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_natCast]; exact inv_le_one_of_one_le₀ (by exact_mod_cast (n + 1).factorial_pos)
    calc _ ≤ 1 * c ^ (n + 1) := mul_le_mul_of_nonneg_right h3 (pow_nonneg c0 _)
      _ = c * c ^ n := by rw [one_mul, pow_succ']
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c0 hc n) c0
  refine h2.mono (subset_refl _) (fun _ h => h) ?_
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ c0
  have h4 := (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).sum_le_tsum (range M) fun n _ => by positivity
  rwa [tsum_geometric_two] at h4

variable {ω : J → A₀ → ℝ} {c0 : FreeAlgebra ℝ (A₀ × A₀)} {ri : Λ → Mat (Λ ×ₗ A₀)} {b q : ℝ}
theorem W.sym (hs : Sl ω c0 ri b q) (h : W q V Even X c) : ∃ T, TR ω c0 X = T * w0 ω c0 Λ N ∧ Loc V T ∧ ‖T‖ ≤ ((b ^ 4) ^ N) ^ V.card * c := by
  obtain ⟨ι, i1, γ, L, h1, h2, h3⟩ := h
  choose T t1 t2 t3 using fun i => sym_word (ω := ω) (c0 := c0) hs (h1 i).1 (h1 i).2
  refine ⟨∑ i, γ i • T i, ?_, Loc.sum _ fun i => (t2 i).smul _, ?_⟩
  · rw [h2, TR_sum, sum_mul]; exact sum_congr rfl fun i _ => by rw [TR_smul, t1, smul_mul_assoc]
  · have b0 : 0 ≤ ((b ^ 4) ^ N) ^ V.card := by have := hs.b1; positivity
    calc _ ≤ ∑ i, ((b ^ 4) ^ N) ^ V.card * (‖γ i‖ * q ^ (L i).length) := (norm_sum_le _ _).trans (sum_le_sum fun i _ => by
          rw [norm_smul]
          calc _ ≤ ‖γ i‖ * (((b ^ 4) ^ N) ^ V.card * q ^ (L i).length) := mul_le_mul_of_nonneg_left (t3 i) (norm_nonneg _)
            _ = _ := by ring)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left h3 b0
end W

section inst
variable {Λ A₀ J 𝓘 : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype J] [LinearOrder J] [Fintype 𝓘] [DecidableEq 𝓘] {N : ℕ}

/-- Letters with the difference between the two evolutions. -/
def Wd (q : ℝ) (u : Option Λ → Λ → ℝ) (V : Finset Λ) (P : Mat (Λ ×ₗ Ext A₀ (Fin N × J)) × Mat (Λ ×ₗ Ext A₀ (Fin N × J))) (c : ℝ) : Prop :=
  W q V Even P.1 c ∧ W q V Even P.2 c ∧ W q V Even (P.1 - P.2) (c * ∑ x ∈ V, u none x)

/-- Both evolutions, with the letters `P` inserted and the interactions `E` switched on. -/
def Gm (ω : J → A₀ → ℝ) (c0 : FreeAlgebra ℝ (A₀ × A₀)) (S1 S2 : 𝓘 → Mat (Λ ×ₗ Ext A₀ (Fin N × J))) (P : Mat (Λ ×ₗ Ext A₀ (Fin N × J)) × Mat (Λ ×ₗ Ext A₀ (Fin N × J)))
    (E : Finset 𝓘) : Mat (Λ ×ₗ A₀) × Mat (Λ ×ₗ A₀) :=
  (TR ω c0 (P.1 * NormedSpace.exp (∑ i ∈ E, S1 i)), TR ω c0 (P.2 * NormedSpace.exp (∑ i ∈ E, S2 i)))

/-- The hypotheses on the interactions: `S1` all of them, `S2` without the sources. -/
structure Cl (supp : 𝓘 → Finset Λ) (S1 S2 : 𝓘 → Mat (Λ ×ₗ Ext A₀ (Fin N × J))) (u : Option Λ → Λ → ℝ) (q m M : ℝ) (D : ℕ) : Prop where
  c1 : ∀ i j, Commute (S1 i) (S1 j)
  c2 : ∀ i j, Commute (S2 i) (S2 j)
  s1 : ∀ i, (supp i).Nonempty
  s2 : ∀ i, (supp i).card ≤ 2
  deg : ∀ x, (univ.filter fun i => x ∈ supp i).card ≤ D
  upos : ∀ ζ x, 0 < u ζ x
  uz : ∀ z, 1 ≤ u (some z) z
  uM : ∀ ζ i, ∀ x ∈ supp i, ∀ y ∈ supp i, u ζ y ≤ M * u ζ x
  mpos : 0 < m
  m1 : m ≤ 1
  M1 : 1 ≤ M
  h : ∀ i, ∃ ε, 2 * ε ≤ m ∧ W q (supp i) (· = 2) (S1 i) ε ∧ (S2 i = S1 i ∨ (S2 i = 0 ∧ ∃ x ∈ supp i, 2 * ε ≤ m * u none x))

variable {ω : J → A₀ → ℝ} {c0 : FreeAlgebra ℝ (A₀ × A₀)} {ri : Λ → Mat (Λ ×ₗ A₀)} {b q : ℝ}
  {supp : 𝓘 → Finset Λ} {S1 S2 : 𝓘 → Mat (Λ ×ₗ Ext A₀ (Fin N × J))} {u : Option Λ → Λ → ℝ} {m M : ℝ} {D : ℕ}

theorem Loc.exp {A : Type} [Fintype A] [LinearOrder A] {Z : Finset Λ} {F : Mat (Λ ×ₗ A)} (h : Loc Z F) : Loc Z (NormedSpace.exp F) :=
  ⟨fun G hG => (h.1 G hG).exp_left, h.2.exp_left⟩

theorem Cl_ks (hs : Sl ω c0 ri b q) (h : Cl supp S1 S2 u q m M D) (hsm : 12 * (1 + M) * (m * ((b ^ 4) ^ N * Real.exp 1) ^ 2 * 4 ^ (2 * D)) ≤ 1) :
    KS Bd supp (Wd q u) (Gm ω c0 S1 S2) (fun i => (NormedSpace.exp (S1 i) - 1, NormedSpace.exp (S2 i) - 1)) u ((b ^ 4) ^ N * Real.exp 1) m M D := by
  have q0 := hs.q0.le
  have f0 : ∀ ζ (V : Finset Λ), 0 ≤ ∑ x ∈ V, u ζ x := fun ζ V => sum_nonneg fun x _ => (h.upos ζ x).le
  have ev2 : ∀ {V : Finset Λ} {X : Mat (Λ ×ₗ Ext A₀ (Fin N × J))} {c : ℝ}, W q V (· = 2) X c → W q V Even X c := fun hX =>
    hX.mono (subset_refl _) (fun n hn => (show n = 2 from hn) ▸ even_two) (le_refl _)
  have l1 : ∀ i, Loc (supp i) (S1 i) ∧ Loc (supp i) (S2 i) := fun i => by
    obtain ⟨ε, -, e2, e3⟩ := h.h i
    have h1 := (ev2 e2).loc
    refine ⟨h1, ?_⟩
    rcases e3 with e3 | ⟨e3, -⟩
    · rw [e3]; exact h1
    · rw [e3]; have := (Loc.one (A := Ext A₀ (Fin N × J)) (supp i)).sub (Loc.one _); rwa [sub_self] at this
  constructor
  · exact Bd_ax
  · exact h.s1
  · exact h.s2
  · exact h.deg
  · exact h.upos
  · exact h.uM
  · have h1 : (1 : ℝ) ≤ (b ^ 4) ^ N := one_le_pow₀ (one_le_pow₀ hs.b1)
    have h2 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    exact one_le_mul_of_one_le_of_one_le h1 h2
  · exact h.mpos
  · exact h.M1
  · exact hsm
  · exact fun hP => hP.1.nonneg q0
  · refine ⟨W_one, W_one, ?_⟩
    show W q ∅ Even (1 - 1) _; rw [sub_self, sum_empty, mul_zero]; exact W_zero (le_refl _)
  · intro V P c i hP
    obtain ⟨ε, e1, e2, e3⟩ := h.h i
    have hc := hP.1.nonneg q0
    have hm1 := h.m1
    have k1 := (W_exp q0 e2 (by linarith)).mono (subset_refl _) (fun _ h => h) e1
    have pp : ∀ n n' : ℕ, Even n → Even n' → Even (n + n') := fun _ _ h h' => h.add h'
    have hm := h.mpos.le
    have mono' : ∑ x ∈ V, u none x ≤ ∑ x ∈ V ∪ supp i, u none x := sum_le_sum_of_subset_of_nonneg subset_union_left fun x _ _ => (h.upos _ x).le
    rcases e3 with e3 | ⟨e3, x, hx, e4⟩
    · refine ⟨hP.1.mul q0 k1 pp, ?_, ?_⟩
      · show W q _ Even (P.2 * (NormedSpace.exp (S2 i) - 1)) _; rw [e3]; exact hP.2.1.mul q0 k1 pp
      · show W q _ Even (P.1 * (NormedSpace.exp (S1 i) - 1) - P.2 * (NormedSpace.exp (S2 i) - 1)) _
        rw [e3, ← sub_mul]
        refine (hP.2.2.mul q0 k1 pp).mono (subset_refl _) (fun _ h => h) ?_
        calc _ = c * m * ∑ x ∈ V, u none x := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left mono' (mul_nonneg hc hm)
    · have z2 : NormedSpace.exp (S2 i) - 1 = 0 := by rw [e3, NormedSpace.exp_zero, sub_self]
      refine ⟨hP.1.mul q0 k1 pp, ?_, ?_⟩
      · show W q _ Even (P.2 * (NormedSpace.exp (S2 i) - 1)) _; rw [z2, mul_zero]; exact W_zero (mul_nonneg hc hm)
      · show W q _ Even (P.1 * (NormedSpace.exp (S1 i) - 1) - P.2 * (NormedSpace.exp (S2 i) - 1)) _
        rw [z2, mul_zero, sub_zero]
        refine (hP.1.mul q0 (W_exp q0 e2 (by linarith)) pp).mono (subset_refl _) (fun _ h => h) ?_
        have h1 : u none x ≤ ∑ x ∈ V ∪ supp i, u none x := single_le_sum (f := u none) (fun y _ => (h.upos none y).le) (mem_union_right _ hx)
        calc c * (2 * ε) ≤ c * (m * u none x) := mul_le_mul_of_nonneg_left e4 hc
          _ ≤ c * (m * ∑ x ∈ V ∪ supp i, u none x) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hm) hc
          _ = _ := by ring
  · intro P E i hi
    have key : ∀ (S : 𝓘 → Mat (Λ ×ₗ Ext A₀ (Fin N × J))) (X : Mat (Λ ×ₗ Ext A₀ (Fin N × J))), (∀ i j, Commute (S i) (S j)) →
        TR ω c0 (X * NormedSpace.exp (∑ j ∈ insert i E, S j)) = TR ω c0 (X * NormedSpace.exp (∑ j ∈ E, S j)) + TR ω c0 (X * (NormedSpace.exp (S i) - 1) * NormedSpace.exp (∑ j ∈ E, S j)) :=
      fun S X hS => by
        rw [sum_insert hi, Matrix.exp_add_of_commute _ _ (Commute.sum_right _ _ _ fun j _ => hS i j), ← TR_add]; congr 1; noncomm_ring
    exact Prod.ext (key S1 P.1 h.c1) (key S2 P.2 h.c2)
  · intro V P c E hP hE
    obtain ⟨w1, i1, i2⟩ := w0_inv (Λ := Λ) (N := N) hs
    have hc := hP.1.nonneg q0
    obtain ⟨T1, a1, a2, a3⟩ := hP.1.sym hs
    obtain ⟨T2, b1, b2, b3⟩ := hP.2.1.sym hs
    obtain ⟨T3, d1, d2, d3⟩ := hP.2.2.sym hs
    have e3 : T1 - T2 = T3 := by
      have h1 : (T1 - T2) * w0 ω c0 Λ N = T3 * w0 ω c0 Λ N := by
        rw [sub_mul, ← a1, ← b1, ← d1, sub_eq_add_neg P.1, TR_add, ← neg_one_smul ℂ P.2, TR_smul, neg_one_smul, sub_eq_add_neg]
      calc T1 - T2 = (T1 - T2) * w0 ω c0 Λ N * w1 := by rw [mul_assoc, i1, mul_one]
        _ = _ := by rw [h1, mul_assoc, i1, mul_one]
    have hl : ∀ S : 𝓘 → Mat (Λ ×ₗ Ext A₀ (Fin N × J)), (∀ i, Loc (supp i) (S i)) → Loc Vᶜ (NormedSpace.exp (∑ i ∈ E, S i)) := fun S hS => by
      refine Loc.exp ?_
      have : ∑ i ∈ E, S i = ∑ i, if i ∈ E then S i else 0 := by rw [sum_ite_mem, univ_inter]
      rw [this]; refine Loc.sum _ fun i => ?_
      split_ifs with hi
      · exact (hS i).mono fun x hx => mem_compl.2 (disjoint_left.1 (hE i hi) hx)
      · have := (Loc.one (A := Ext A₀ (Fin N × J)) Vᶜ).sub (Loc.one _); rwa [sub_self] at this
    refine ⟨(T1, T2), Prod.ext ?_ ?_, ?_⟩
    · show TR ω c0 _ = T1 * TR ω c0 (1 * _); rw [one_mul]
      exact T_mul ω c0 hP.1.loc (hl S1 fun i => (l1 i).1) i1 a1
    · show TR ω c0 _ = T2 * TR ω c0 (1 * _); rw [one_mul]
      exact T_mul ω c0 hP.2.1.loc (hl S2 fun i => (l1 i).2) i1 b1
    · set C := c * ((b ^ 4) ^ N * Real.exp 1) ^ V.card with hC
      have hb : 0 ≤ ((b ^ 4) ^ N) ^ V.card := by have := hs.b1; positivity
      have hC0 : 0 ≤ C := by have := hs.b1; positivity
      have eC : ∀ t : ℝ, ((b ^ 4) ^ N) ^ V.card * (c * t) * ex V = C * t := fun t => by
        rw [hC, mul_pow, ← Real.exp_nat_mul, mul_one]; ring
      have bT : ∀ (T : Mat (Λ ×ₗ A₀)) (t : ℝ), ‖T‖ ≤ ((b ^ 4) ^ N) ^ V.card * (c * t) → ‖T‖ * ex V ≤ C * t := fun T t hT => by
        rw [← eC]; exact mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le
      refine ⟨Unit, inferInstance, fun _ => V, fun _ => T1, fun _ => T2, fun _ => C, fun ζ _ => C * ∑ x ∈ V, u ζ x, fun _ => ⟨a2, b2⟩, by simp,
        fun _ => ⟨?_, ?_, ?_⟩, fun _ z hz => ?_, fun ζ _ => mul_nonneg hC0 (f0 ζ V), by simp, fun ζ => by simp⟩
      · simpa using bT T1 1 (by rw [mul_one]; exact a3)
      · simpa using bT T2 1 (by rw [mul_one]; exact b3)
      · show ‖T1 - T2‖ * ex V ≤ _; rw [e3]; exact bT T3 _ d3
      · have h1 : 1 ≤ ∑ x ∈ V, u (some z) x := (h.uz z).trans (single_le_sum (f := u (some z)) (fun y _ => (h.upos _ y).le) hz)
        exact le_mul_of_one_le_right hC0 h1

/-- **The bound for insertions at one point**, both evolutions, uniform in the volume. -/
theorem insert_bound (hs : Sl ω c0 ri b q) (h : Cl supp S1 S2 u q m M D) (hsm : 12 * (1 + M) * (m * ((b ^ 4) ^ N * Real.exp 1) ^ 2 * 4 ^ (2 * D)) ≤ 1)
    {x : Λ} {X : Mat (Λ ×ₗ Ext A₀ (Fin N × J))} {c : ℝ} (hX : W q {x} Even X c) :
    ∃ T : Mat (Λ ×ₗ A₀) × Mat (Λ ×ₗ A₀), TR ω c0 (X * NormedSpace.exp (∑ i, S1 i)) = T.1 * TR ω c0 (NormedSpace.exp (∑ i, S1 i)) ∧
      TR ω c0 (X * NormedSpace.exp (∑ i, S2 i)) = T.2 * TR ω c0 (NormedSpace.exp (∑ i, S2 i)) ∧
      Bd T (c * ((b ^ 4) ^ N * Real.exp 1 * 4 ^ D)) fun ζ => c * ((b ^ 4) ^ N * Real.exp 1 * 4 ^ D) * u ζ x := by
  have hk := Cl_ks hs h hsm
  have q0 := hs.q0.le
  have hc := hX.nonneg q0
  obtain ⟨T, t1, t2⟩ := ks hk univ {x} (X, X) c ⟨hX, hX, by
    show W q {x} Even (X - X) _; rw [sub_self]; exact W_zero (mul_nonneg hc (sum_nonneg fun y _ => (h.upos _ y).le))⟩
  have ht : tch supp {x} univ ≤ D := by
    have h1 := tch_union supp h.deg ∅ {x} univ
    rw [empty_union, card_singleton, one_mul] at h1
    have h2 : tch supp ∅ (univ : Finset 𝓘) = 0 := by unfold tch; simp
    omega
  have hle : c * ((b ^ 4) ^ N * Real.exp 1) ^ ({x} : Finset Λ).card * 4 ^ tch supp {x} univ ≤ c * ((b ^ 4) ^ N * Real.exp 1 * 4 ^ D) := by
    rw [card_singleton, pow_one, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ht) ?_) hc
    have := hs.b1; positivity
  refine ⟨T, ?_, ?_, Bd_mono t2 hle fun ζ => ?_⟩
  · have h3 : TR ω c0 (X * NormedSpace.exp (∑ i, S1 i)) = T.1 * TR ω c0 (1 * NormedSpace.exp (∑ i, S1 i)) := congrArg Prod.fst t1
    rwa [one_mul] at h3
  · have h3 : TR ω c0 (X * NormedSpace.exp (∑ i, S2 i)) = T.2 * TR ω c0 (1 * NormedSpace.exp (∑ i, S2 i)) := congrArg Prod.snd t1
    rwa [one_mul] at h3
  · have e : ∑ y ∈ ({x} : Finset Λ), u ζ y = u ζ x := sum_singleton _ _
    show _ * ∑ y ∈ ({x} : Finset Λ), u ζ y ≤ _ * u ζ x
    rw [e]; exact mul_le_mul_of_nonneg_right hle (h.upos ζ x).le

/-- `𝒯 e^{∑ S_i}` is invertible. -/
theorem Gm_inv (hs : Sl ω c0 ri b q) (h : Cl supp S1 S2 u q m M D) (hsm : 12 * (1 + M) * (m * ((b ^ 4) ^ N * Real.exp 1) ^ 2 * 4 ^ (2 * D)) ≤ 1) (E : Finset 𝓘) :
    ∃ R, R * Gm ω c0 S1 S2 1 E = 1 := by
  have hk := Cl_ks hs h hsm
  obtain ⟨w1, i1, i2⟩ := w0_inv (Λ := Λ) (N := N) hs
  induction E using Finset.induction_on with
  | empty =>
    have k : ∀ S : 𝓘 → Mat (Λ ×ₗ Ext A₀ (Fin N × J)), w1 * TR ω c0 (1 * NormedSpace.exp (∑ i ∈ ∅, S i)) = 1 := fun S => by
      rw [sum_empty, NormedSpace.exp_zero, mul_one]; exact i2
    exact ⟨(w1, w1), Prod.ext (k S1) (k S2)⟩
  | insert i E hi ih =>
    obtain ⟨R, hR⟩ := ih
    have hW := hk.wm i hk.w1
    obtain ⟨T, t1, t2⟩ := ks hk E _ _ _ hW
    set K := (b ^ 4) ^ N * Real.exp 1 with hK
    have hK1 : 1 ≤ K := hk.K1
    have ht : tch supp (∅ ∪ supp i) E ≤ 2 * D := by
      have h1 := tch_union supp h.deg ∅ (supp i) E
      have h2 : tch supp ∅ E = 0 := by unfold tch; simp
      have := Nat.mul_le_mul_right D (h.s2 i); omega
    have hM := h.M1
    have hm := h.mpos
    have e0 : 0 < m * K ^ 2 * 4 ^ (2 * D) := by positivity
    have hle : 1 * m * K ^ (∅ ∪ supp i).card * 4 ^ tch supp (∅ ∪ supp i) E ≤ m * K ^ 2 * 4 ^ (2 * D) := by
      rw [one_mul, empty_union]
      rw [empty_union] at ht
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK1 (h.s2 i)) hm.le) (pow_le_pow_right₀ (by norm_num) ht) (by positivity) (by positivity)
    have hF : ∀ ζ, 0 < ∑ x ∈ ∅ ∪ supp i, u ζ x := fun ζ => by rw [empty_union]; exact sum_pos (fun x _ => h.upos ζ x) (h.s1 i)
    obtain ⟨R', r1, -⟩ := Bd_inv (Bd_mono t2 hle fun ζ => mul_le_mul_of_nonneg_right hle (hF ζ).le) e0 (by nlinarith [mul_nonneg e0.le (sub_nonneg.2 hM)]) fun ζ => mul_pos e0 (hF ζ)
    refine ⟨R * R', ?_⟩
    rw [hk.g1 1 E i hi, t1]
    calc _ = R * (R' * (1 + T)) * Gm ω c0 S1 S2 1 E := by noncomm_ring
      _ = 1 := by rw [r1, mul_one, hR]
end inst
end EF
