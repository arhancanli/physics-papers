/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.EarCore
import Mathlib.Analysis.Normed.Module.Basic
/-! # Lemma 9.2 (ears): from the network to `form`
`gram_form`: the form of a window is a Gram matrix with positive weights.  `form_pos`: it is positive definite on all labels if the window is built up by ears.  `cert_of_pos`: two positive definite forms are comparable, with some `f < 1`. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace KagomeFront.Ear
open Finset Function

/-! ## Two positive definite forms are comparable -/
section
variable {n : Type} [Fintype n]
def qf (A : n → n → ℝ) (v : n → ℝ) : ℝ := ∑ i, ∑ j, v i * A i j * v j
theorem qf_smul (A : n → n → ℝ) (t : ℝ) (v : n → ℝ) : qf A (t • v) = t ^ 2 * qf A v := by
  simp only [qf, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem qf_sub (A B : n → n → ℝ) (c : ℝ) (v : n → ℝ) : qf (A - c • B) v = qf A v - c * qf B v := by
  simp only [qf, Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem qf_cont (A : n → n → ℝ) : Continuous (qf A) := by unfold qf; fun_prop
theorem dom {A B : n → n → ℝ} (a : Psd A) (a' : ∀ v, qf A v = 0 → v = 0) (b : Psd B) : ∃ c : ℝ, 0 < c ∧ Psd (A - c • B) := by
  have sy : ∀ c : ℝ, ∀ i j, (A - c • B) i j = (A - c • B) j i := fun c i j => by simp only [Pi.sub_apply, Pi.smul_apply]; rw [a.symm, b.symm]
  have sc : ∀ v : n → ℝ, v ≠ 0 → v = ‖v‖ • (‖v‖⁻¹ • v) ∧ ‖v‖⁻¹ • v ∈ Metric.sphere (0 : n → ℝ) 1 := fun v hv => by
    have p : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    refine ⟨by rw [smul_smul, mul_inv_cancel₀ p, one_smul], ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p]
  rcases (Metric.sphere (0 : n → ℝ) 1).eq_empty_or_nonempty with e | e
  · refine ⟨1, one_pos, sy 1, fun v => ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · have := (sc v hv).2; rw [e] at this; exact absurd this (Set.notMem_empty _)
  · obtain ⟨u, hu, hm⟩ := (isCompact_sphere (0 : n → ℝ) 1).exists_isMinOn e (qf_cont A).continuousOn
    obtain ⟨w, hw, hM⟩ := (isCompact_sphere (0 : n → ℝ) 1).exists_isMaxOn e (qf_cont B).continuousOn
    have u0 : 0 < qf A u := lt_of_le_of_ne (a.pos u) fun q => by
      have := a' u q.symm; subst this; simp at hu
    have w0 : 0 ≤ qf B w := b.pos w
    have c0 : 0 < qf A u / (qf B w + 1) := by positivity
    refine ⟨_, c0, sy _, fun v => ?_⟩
    change 0 ≤ qf _ v
    by_cases hv : v = 0
    · subst hv; simp [qf]
    · rw [(sc v hv).1, qf_smul, qf_sub]
      refine mul_nonneg (sq_nonneg _) ?_
      have k1 : qf A u ≤ qf A (‖v‖⁻¹ • v) := hm (sc v hv).2
      have k2 : qf B (‖v‖⁻¹ • v) ≤ qf B w := hM (sc v hv).2
      have k3 : qf A u / (qf B w + 1) * qf B (‖v‖⁻¹ • v) ≤ qf A u / (qf B w + 1) * (qf B w + 1) := mul_le_mul_of_nonneg_left (by linarith) c0.le
      rw [div_mul_cancel₀ _ (by linarith)] at k3
      linarith
theorem cert_of_pos {P W : n → n → ℝ} (p : Psd P) (p' : ∀ v, qf P v = 0 → v = 0) (w : Psd W) (w' : ∀ v, qf W v = 0 → v = 0) : ∃ f, f < 1 ∧ Cert P W f := by
  obtain ⟨c, c0, hc⟩ := dom w w' p
  obtain ⟨d, d0, hd⟩ := dom p p' w
  have m0 : 0 < min c (d⁻¹ / 2) := lt_min c0 (by positivity)
  have i0 : 0 < d⁻¹ := by positivity
  refine ⟨1 - min c (d⁻¹ / 2) / d⁻¹, by have := div_pos m0 i0; linarith, min c (d⁻¹ / 2), d⁻¹, m0, lt_of_le_of_lt (min_le_right _ _) (by linarith), le_rfl, ?_, ?_⟩
  · have e : W - min c (d⁻¹ / 2) • P = (W - c • P) + (c - min c (d⁻¹ / 2)) • P := by
      ext i j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; exact hc.add (p.smul (by linarith [min_le_left c (d⁻¹ / 2)]))
  · have e : d⁻¹ • P - W = d⁻¹ • (P - d • W) := by
      ext i j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp
    rw [e]; exact hd.smul i0.le
end

/-! ## The network as one sum -/
section
variable {ι : Type} [DecidableEq ι] [Fintype ι] {κ : ι → Fin 3 → Kd ι}
theorem uu_congr {σ : ι → V} {i : ι} {y y' : ι → V} (h : ∀ k j l, κ i k = .att j l → y j l = y' j l) (β : V) : uu κ σ i y β = uu κ σ i y' β := by
  unfold uu
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  unfold phi; rcases q : κ i k with _ | _ | ⟨j, l⟩
  · rfl
  · rfl
  · simp only [h k j l q]
theorem nest_sum (K3 : ∀ j k i l, κ j k = .att i l → i ≠ j) (σ : ι → V) (F : (ι → V) → ℝ) : ∀ L : List ι, L.Nodup → L.Pairwise (fun i j => ∀ k l, κ i k ≠ .att j l) → ∀ y,
    Nest κ σ L F y = ∑ b : ι → V, (∏ j, if j ∈ L then uu κ σ j b (b j) else if b j = y j then 1 else 0) * F b
  | [], _, _, y => by
    simp only [Nest, List.not_mem_nil, if_false]
    rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hb
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hb
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), zero_mul]
    · simp
  | i :: L, nd, pw, y => by
    have hi := (List.nodup_cons.1 nd).1
    have pi := (List.pairwise_cons.1 pw).1
    simp only [Nest, nest_sum K3 σ F L (List.nodup_cons.1 nd).2 (List.pairwise_cons.1 pw).2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have er : ∀ (g : ι → ℝ), ∏ j, g j = g i * ∏ j ∈ Finset.univ.erase i, g j := fun g => (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    rw [Finset.sum_eq_single (b i)]
    · rw [← mul_assoc]; congr 1
      rw [er, er, if_neg hi, if_pos (List.mem_cons_self), update_self, if_pos rfl, one_mul]
      have c1 : ∏ j ∈ Finset.univ.erase i, (if j ∈ L then uu κ σ j b (b j) else if b j = update y i (b i) j then 1 else 0) =
          ∏ j ∈ Finset.univ.erase i, (if j ∈ i :: L then uu κ σ j b (b j) else if b j = y j then 1 else 0) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have q := Finset.ne_of_mem_erase hj
        rw [update_of_ne q]; simp only [List.mem_cons, q, false_or]
      rw [c1]
      by_cases z : ∏ j ∈ Finset.univ.erase i, (if j ∈ i :: L then uu κ σ j b (b j) else if b j = y j then 1 else 0) = 0
      · rw [z, mul_zero, mul_zero]
      · congr 1
        refine uu_congr (fun k j l e => ?_) _
        have n1 := K3 _ _ _ _ e
        have n2 : j ∉ L := fun hj => pi j hj k l e
        have := Finset.prod_ne_zero_iff.1 z j (Finset.mem_erase.2 ⟨n1, Finset.mem_univ _⟩)
        rw [if_neg (by simp [n1, n2])] at this
        by_contra hne
        exact this (if_neg fun q => hne (by rw [q]))
    · intro β _ hβ
      rw [er, if_neg hi, update_self, if_neg (Ne.symm hβ)]; simp
    · simp
end

/-! ## The form of a window -/
section
variable {X : List Win.Tri} {C C' : List Win.Step}
/-- `κ` is the plan of the glued sides of `X` when `C'` is cut -/
structure Net (X : List Win.Tri) (C C' : List Win.Step) (κ : Fin X.length → Fin 3 → Kd (Fin X.length)) : Prop where
  cut : ∀ i k, κ i k = .cut ↔ side X (i, k) ∈ C'
  K1 : ∀ j k i l, κ j k = .att i l → κ i l = .out
  K2 : ∀ j k j' k' i l, κ j k = .att i l → κ j' k' = .att i l → j = j' ∧ k = k'
  K3 : ∀ j k i l, κ j k = .att i l → i ≠ j
  att : ∀ j k i l, κ j k = .att i l → side X (i, l) = side X (j, k)
  bond : ∀ h h' : Fin X.length × Fin 3, h ≠ h' → side X h = side X h' → side X h ∉ C' → κ h.1 h.2 = .att h'.1 h'.2 ∨ κ h'.1 h'.2 = .att h.1 h.2
  leg : ∀ h : Fin X.length × Fin 3, Leg X C h ↔ κ h.1 h.2 = .out ∧ ∀ j k, κ j k ≠ .att h.1 h.2
variable {κ : Fin X.length → Fin 3 → Kd (Fin X.length)}
abbrev Half (X : List Win.Tri) := Fin X.length × Fin 3
theorem exists_partner (N : Net X C C' κ) : ∃ m : Half X → Half X, ∀ p h : Half X, κ p.1 p.2 = .att h.1 h.2 → m h = p := by
  classical
  refine ⟨fun h => if e : ∃ p : Half X, κ p.1 p.2 = .att h.1 h.2 then e.choose else h, fun p h e => ?_⟩
  have e' : ∃ p : Half X, κ p.1 p.2 = .att h.1 h.2 := ⟨p, e⟩
  simp only [dif_pos e']
  have := N.K2 _ _ _ _ _ _ e'.choose_spec e
  exact Prod.ext this.1 this.2
/-- a product over the pairs of glued sides is a product over the earlier sides -/
theorem prod_pairs (N : Net X C C' κ) {m : Half X → Half X} (hm : ∀ p h : Half X, κ p.1 p.2 = .att h.1 h.2 → m h = p) (g : Half X → Half X → ℝ) (sy : ∀ h h', g h h' = g h' h)
    [∀ q : Half X × Half X, Decidable (q.1.1 < q.2.1 ∧ side X q.1 = side X q.2 ∧ side X q.1 ∉ C')] [∀ h : Half X, Decidable (∃ p : Half X, κ p.1 p.2 = .att h.1 h.2)] :
    (∏ q : Half X × Half X, if q.1.1 < q.2.1 ∧ side X q.1 = side X q.2 ∧ side X q.1 ∉ C' then g q.1 q.2 else 1) = ∏ h : Half X, if ∃ p : Half X, κ p.1 p.2 = .att h.1 h.2 then g h (m h) else 1 := by
  classical
  rw [← Finset.prod_filter, ← Finset.prod_filter]
  have both : ∀ q : Half X × Half X, q.1.1 < q.2.1 ∧ side X q.1 = side X q.2 ∧ side X q.1 ∉ C' → κ q.2.1 q.2.2 = .att q.1.1 q.1.2 ∨ (κ q.2.1 q.2.2 ≠ .att q.1.1 q.1.2 ∧ κ q.1.1 q.1.2 = .att q.2.1 q.2.2) := fun q h => by
    by_cases a : κ q.2.1 q.2.2 = .att q.1.1 q.1.2
    · exact Or.inl a
    · exact Or.inr ⟨a, (N.bond q.1 q.2 (fun e => absurd h.1 (by rw [e]; exact lt_irrefl _)) h.2.1 h.2.2).resolve_right a⟩
  refine Finset.prod_nbij' (fun q => if κ q.2.1 q.2.2 = .att q.1.1 q.1.2 then q.1 else q.2) (fun h => if h.1 < (m h).1 then (h, m h) else (m h, h)) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rcases both q hq with a | ⟨a, b⟩
    · rw [if_pos a]; exact ⟨_, a⟩
    · rw [if_neg a]; exact ⟨_, b⟩
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    obtain ⟨p, hp⟩ := hh
    rw [hm p h hp]
    have s := N.att _ _ _ _ hp
    have c : side X p ∉ C' := fun c => by have := (N.cut p.1 p.2).2 c; rw [hp] at this; cases this
    have n := N.K3 _ _ _ _ hp
    split_ifs with l
    · exact ⟨l, s, fun q => c (by rw [← s]; exact q)⟩
    · exact ⟨lt_of_le_of_ne (not_lt.1 l) n.symm, s.symm, c⟩
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases both q hq with a | ⟨a, b⟩
    · simp only [if_pos a]; rw [hm _ _ a, if_pos hq.1]
    · simp only [if_neg a]; rw [hm _ _ b, if_neg (lt_asymm hq.1)]
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    obtain ⟨p, hp⟩ := hh
    rw [hm p h hp]
    by_cases l : h.1 < p.1
    · simp only [if_pos l]; exact if_pos hp
    · simp only [if_neg l]; refine if_neg fun q => ?_
      have q' : κ h.1 h.2 = .att p.1 p.2 := q
      rw [N.K1 _ _ _ _ hp] at q'; cases q'
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases both q hq with a | ⟨a, b⟩
    · simp only [if_pos a]; rw [hm _ _ a]
    · simp only [if_neg a]; rw [hm _ _ b, sy]
open Classical in
/-- what stands on the other side of an open side -/
noncomputable def lab (κ : Fin X.length → Fin 3 → Kd (Fin X.length)) (m : Half X → Half X) (x : {h // Leg X C h} → Fin 3) (a : Half X → Fin 3) (h : Half X) : Fin 3 :=
  if l : Leg X C h then x ⟨h, l⟩ else if ∃ p : Half X, κ p.1 p.2 = .att h.1 h.2 then a (m h) else 0
open Classical in
noncomputable def rho (C' : List Win.Step) (κ : Fin X.length → Fin 3 → Kd (Fin X.length)) (m : Half X → Half X) (s : Half X → Fin 3) (a : Half X → Fin 3) (x : {h // Leg X C h} → Fin 3) (h : Half X) : ℝ :=
  if κ h.1 h.2 = .out then gs (s h) (a h) (lab κ m x a h) else if side X h ∈ C' then (if a h = s h then 1 else 0) else 1
open Classical in
noncomputable def wt (C' : List Win.Step) (κ : Fin X.length → Fin 3 → Kd (Fin X.length)) (h : Half X) (s : Fin 3) : ℝ :=
  if κ h.1 h.2 = .out then (if s = 0 then 0 else 1) else if side X h ∈ C' then om s s else 1 / 3
noncomputable def UU (C' : List Win.Step) (κ : Fin X.length → Fin 3 → Kd (Fin X.length)) (m : Half X → Half X) (s : Half X → Fin 3) (x : {h // Leg X C h} → Fin 3) : ℝ :=
  ∑ a : Half X → Fin 3, (∏ i, tens fun k => a (i, k)) * ∏ h, rho C' κ m s a x h
theorem gee_symm (a b a' b' : Fin 3) : gee a b a' b' = gee b a b' a' := by revert a b a' b'; unfold gee gs; intro a b a' b'; congr 2 <;> simp only [and_comm, or_comm]
theorem om_sum (a b : Fin 3) : om a b = ∑ s, om s s * (if a = s then 1 else 0) * (if b = s then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> simp [om, Fin.sum_univ_three]
theorem wt_nonneg (h : Half X) (s : Fin 3) : 0 ≤ wt C' κ h s := by unfold wt om; split_ifs <;> norm_num
theorem wt_pos (h : Half X) (s : Fin 3) (hs : κ h.1 h.2 = .out → s ≠ 0) : 0 < wt C' κ h s := by
  classical
  unfold wt om
  by_cases o : κ h.1 h.2 = .out
  · rw [if_pos o, if_neg (hs o)]; exact one_pos
  · rw [if_neg o]
    by_cases c : side X h ∈ C'
    · rw [if_pos c, if_pos rfl]; split_ifs <;> norm_num
    · rw [if_neg c]; norm_num
/-- **the form is a Gram matrix** -/
theorem gram_form (N : Net X C C' κ) {m : Half X → Half X} (hm : ∀ p h : Half X, κ p.1 p.2 = .att h.1 h.2 → m h = p) (x y : {h // Leg X C h} → Fin 3) :
    form X C C' x y = ∑ s : Half X → Fin 3, (∏ h, wt C' κ h (s h)) * (UU C' κ m s x * UU C' κ m s y) := by
  classical
  have key : ∀ (a b : Half X → Fin 3) (h : Half X), (if l : Leg X C h then gee (a h) (x ⟨h, l⟩) (b h) (y ⟨h, l⟩) else if side X h ∈ C' then om (a h) (b h) else 1) *
      (if ∃ p : Half X, κ p.1 p.2 = .att h.1 h.2 then gee (a h) (a (m h)) (b h) (b (m h)) else 1) = ∑ s, wt C' κ h s * ((if κ h.1 h.2 = .out then gs s (a h) (lab κ m x a h) else if side X h ∈ C' then (if a h = s then 1 else 0) else 1) *
        (if κ h.1 h.2 = .out then gs s (b h) (lab κ m y b h) else if side X h ∈ C' then (if b h = s then 1 else 0) else 1)) := by
    intro a b h
    by_cases o : κ h.1 h.2 = .out
    · have nc : side X h ∉ C' := fun c => by have := (N.cut h.1 h.2).2 c; rw [o] at this; cases this
      by_cases l : Leg X C h
      · have na : ¬ ∃ p : Half X, κ p.1 p.2 = .att h.1 h.2 := fun ⟨p, hp⟩ => ((N.leg h).1 l).2 _ _ hp
        simp only [dif_pos l, if_neg na, if_pos o, wt, lab, Fin.sum_univ_three, gee]; simp
      · have na : ∃ p : Half X, κ p.1 p.2 = .att h.1 h.2 := by
          by_contra na; exact l ((N.leg h).2 ⟨o, fun j k e => na ⟨(j, k), e⟩⟩)
        simp only [dif_neg l, if_pos na, if_neg nc, if_pos o, wt, lab, Fin.sum_univ_three, gee]; simp
    · have l : ¬ Leg X C h := fun l => o ((N.leg h).1 l).1
      have na : ¬ ∃ p : Half X, κ p.1 p.2 = .att h.1 h.2 := fun ⟨p, hp⟩ => o (N.K1 _ _ _ _ hp)
      by_cases c : side X h ∈ C'
      · simp only [dif_neg l, if_neg na, if_pos c, if_neg o, wt, mul_one]; rw [om_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      · simp only [dif_neg l, if_neg na, if_neg c, if_neg o, wt, mul_one, Fin.sum_univ_three]; norm_num
  have e : ∀ s : Half X → Fin 3, (∏ h, wt C' κ h (s h)) * (UU C' κ m s x * UU C' κ m s y) = ∑ a : Half X → Fin 3, ∑ b : Half X → Fin 3,
      (∏ h, wt C' κ h (s h)) * (((∏ i, tens fun k => a (i, k)) * ∏ h, rho C' κ m s a x h) * ((∏ i, tens fun k => b (i, k)) * ∏ h, rho C' κ m s b y h)) := fun s => by
    unfold UU; rw [Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_comm]
  unfold form
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc, prod_pairs N hm (fun h h' => gee (a h) (a h') (b h) (b h')) (fun h h' => gee_symm _ _ _ _), ← Finset.prod_mul_distrib]
  rw [Finset.prod_congr rfl fun h _ => key a b h, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Finset.prod_mul_distrib, rho]; ring
theorem gram {S M : Type} [Fintype S] [Fintype M] (W : S → ℝ) (U : S → M → ℝ) (v : M → ℝ) : ∑ x, ∑ y, v x * (∑ s, W s * (U s x * U s y)) * v y = ∑ s, W s * (∑ x, U s x * v x) ^ 2 := by
  have h : ∀ s, W s * (∑ x, U s x * v x) ^ 2 = ∑ x, ∑ y, v x * (W s * (U s x * U s y)) * v y := fun s => by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
  calc _ = ∑ x, ∑ y, ∑ s, v x * (W s * (U s x * U s y)) * v y := Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ x, ∑ s, ∑ y, v x * (W s * (U s x * U s y)) * v y := Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ s, ∑ x, ∑ y, v x * (W s * (U s x * U s y)) * v y := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun s _ => (h s).symm
/-- the value of the network is the row of the Gram matrix -/
theorem nest_row (N : Net X C C' κ) {m : Half X → Half X} (hm : ∀ p h : Half X, κ p.1 p.2 = .att h.1 h.2 → m h = p) [Fintype ({h // Leg X C h} → Fin 3)] {L : List (Fin X.length)} (nd : L.Nodup) (all : ∀ i, i ∈ L)
    (pw : L.Pairwise fun i j => ∀ k l, κ i k ≠ .att j l) (σ : Fin X.length → V) (v : ({h // Leg X C h} → Fin 3) → ℝ) (y : Fin X.length → V) :
    Nest κ σ L (fun b => v fun h => b h.1.1 h.1.2) y = ∑ x, UU C' κ m (fun h => σ h.1 h.2) x * v x := by
  classical
  rw [nest_sum N.K3 σ _ L nd pw y]
  simp only [all, if_true, uu, Finset.prod_univ_sum, Fintype.piFinset_univ, UU, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset ({h // Leg X C h} → Fin 3)))]
  rw [← (Equiv.curry (Fin X.length) (Fin 3) (Fin 3)).sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  have nl : ∀ x h, κ h.1 h.2 ≠ .out → lab (C := C) κ m x a h = 0 := fun x h o => by
    unfold lab; rw [dif_neg fun l => o ((N.leg h).1 l).1, if_neg fun ⟨p, hp⟩ => o (N.K1 _ _ _ _ hp)]
  have lg : ∀ x h (l : Leg X C h), lab (C := C) κ m x a h = x ⟨h, l⟩ := fun x h l => by unfold lab; rw [dif_pos l]
  have gl : ∀ x (p h : Half X), κ p.1 p.2 = .att h.1 h.2 → lab (C := C) κ m x a h = a p := fun x p h e => by
    unfold lab; rw [dif_neg fun l => ((N.leg h).1 l).2 _ _ e, if_pos ⟨p, e⟩, hm p h e]
  have pp : ∀ b : Fin X.length → V, ∏ i, (tens (Equiv.curry _ _ _ a i) * ∏ k, phi (σ i k) (κ i k) b (Equiv.curry _ _ _ a i k) (b i k)) = (∏ i, tens fun k => a (i, k)) * ∏ h : Half X, phi (σ h.1 h.2) (κ h.1 h.2) b (a h) (b h.1 h.2) := fun b => by
    rw [Finset.prod_mul_distrib, Fintype.prod_prod_type]; rfl
  simp only [pp]
  symm
  refine Finset.sum_of_injOn (fun x i k => lab (C := C) κ m x a (i, k)) ?_ (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_ ?_
  · intro x _ x' _ e
    funext ⟨h, l⟩
    have := congrFun (congrFun e h.1) h.2
    simp only at this; rwa [lg x h l, lg x' h l] at this
  · intro b _ hb
    by_contra z
    refine hb ⟨fun h => b h.1.1 h.1.2, Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
    have f : ∀ h : Half X, phi (σ h.1 h.2) (κ h.1 h.2) b (a h) (b h.1 h.2) ≠ 0 := fun h => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul z)) h (Finset.mem_univ _)
    have cz : ∀ u p q : Fin 3, cl u p q ≠ 0 → p = u ∧ q = 0 := fun u p q h => by by_contra n; exact h (if_neg n)
    funext i k
    by_cases l : Leg X C (i, k)
    · exact lg _ _ l
    · by_cases o : κ i k = .out
      · obtain ⟨p, hp⟩ : ∃ p : Half X, κ p.1 p.2 = .att i k := by
          by_contra n; exact l ((N.leg (i, k)).2 ⟨o, fun j k e => n ⟨(j, k), e⟩⟩)
        have := f p; rw [hp] at this
        show lab κ m _ a (i, k) = b i k
        rw [gl _ p (i, k) hp]; exact (cz _ _ _ this).1
      · show lab κ m _ a (i, k) = b i k
        rw [nl _ _ o]
        have := f (i, k); rw [phi_rv (y := b) (σ := σ) o] at this; exact (cz _ _ _ this).2.symm
  · intro x _
    have e1 : (fun h : {h // Leg X C h} => lab (C := C) κ m x a (h.1.1, h.1.2)) = x := by funext ⟨h, l⟩; exact lg x h l
    simp only [e1]
    congr 2
    refine Finset.prod_congr rfl fun h _ => ?_
    unfold rho
    rcases e : κ h.1 h.2 with _ | _ | ⟨j, l⟩
    · have c : side X h ∈ C' := (N.cut h.1 h.2).1 e
      have z := nl x h (by rw [e]; simp)
      simp only [phi, cl]; rw [if_neg (by simp), if_pos c]
      simp only [Prod.mk.eta, z, and_true]
    · simp [phi]
    · have c : side X h ∉ C' := fun c => by have := (N.cut h.1 h.2).2 c; rw [e] at this; cases this
      have z := nl x h (by rw [e]; simp)
      simp only [phi, cl]; rw [if_neg (by simp), if_neg c, if_pos]
      exact ⟨(gl x h (j, l) e).symm, z⟩
/-- **positive definite on ALL labels** -/
theorem form_pos (N : Net X C C' κ) [Fintype ({h // Leg X C h} → Fin 3)] {L : List (Fin X.length)} (G : Good κ L) (nd : L.Nodup) (all : ∀ i, i ∈ L) (pw : L.Pairwise fun i j => ∀ k l, κ i k ≠ .att j l) :
    Psd (form X C C') ∧ ∀ v, qf (form X C C') v = 0 → v = 0 := by
  classical
  obtain ⟨m, hm⟩ := exists_partner N
  have w0 : ∀ s : Half X → Fin 3, 0 ≤ ∏ h, wt C' κ h (s h) := fun s => Finset.prod_nonneg fun h _ => wt_nonneg h _
  have q : ∀ v, qf (form X C C') v = ∑ s : Half X → Fin 3, (∏ h, wt C' κ h (s h)) * (∑ x, UU C' κ m s x * v x) ^ 2 := fun v => by
    unfold qf; simp only [gram_form N hm]; exact gram _ _ v
  refine ⟨⟨fun x y => ?_, fun v => ?_⟩, fun v hv => ?_⟩
  · rw [gram_form N hm, gram_form N hm]; exact Finset.sum_congr rfl fun s _ => by ring
  · change 0 ≤ qf _ v; rw [q]; exact Finset.sum_nonneg fun s _ => mul_nonneg (w0 s) (sq_nonneg _)
  · rw [q, Finset.sum_eq_zero_iff_of_nonneg fun s _ => mul_nonneg (w0 s) (sq_nonneg _)] at hv
    have van := good_inj N.K1 N.K2 N.K3 G (fun b => v fun h => b h.1.1 h.1.2) (fun y y' e => by
      show v _ = v _
      congr 1; funext ⟨h, l⟩
      refine e h.1 h.2 ?_
      have := (N.leg h).1 l
      rintro (⟨-, a⟩ | ⟨j, -, k, a⟩)
      · exact a this.1
      · exact this.2 _ _ a) fun σ hσ y => by
        rw [nest_row N hm nd all pw]
        have := hv (fun h => σ h.1 h.2) (Finset.mem_univ _)
        refine pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun h _ => ?_))
        exact (wt_pos h _ fun o => hσ _ _ o).ne'
    funext x
    have := van fun i k => if l : Leg X C (i, k) then x ⟨(i, k), l⟩ else 0
    simp only [Pi.zero_apply]; rw [← this]
    congr 1; funext ⟨h, l⟩; rw [dif_pos l]
end
end KagomeFront.Ear
#print axioms KagomeFront.Ear.form_pos
#print axioms KagomeFront.Ear.cert_of_pos
