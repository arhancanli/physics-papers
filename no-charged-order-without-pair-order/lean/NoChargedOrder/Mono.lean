/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoChargedOrder.Groups

/-!
# All products of electron operators in two disjoint regions

`mon Wu Xu Wd Xd = ∏_{Wu} c*_{x↑} ∏_{Xu} c_{x↑} ∏_{Wd} c*_{x↓} ∏_{Xd} c_{x↓}`.  `monomials`: if the first region removes `p` up and `q` down electrons
and the second restores them, then `|⟨O₂* O₁⟩|² ≤ K↑^K↑ K↓^K↓ ε^(|p|+|q|)`, where `ε` bounds the correlation of on-site pairs between the two regions.
-/

open Matrix Finset
open scoped ComplexConjugate Kronecker ComplexOrder

namespace NoChargedOrder

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

theorem b_bd (x y : Λ) (hxy : x ≠ y) : b x * (b y)ᴴ = (b y)ᴴ * b x := by
  have hu : pa cE x * dE y .up = dE y .up * pa cE x := by rw [pa_up car, if_neg hxy, add_zero]
  have hd : pa cE x * dE y .dn = dE y .dn * pa cE x := by rw [pa_dn car, if_neg hxy, add_zero]
  rw [← pc_dE, ← pa_cE, pc, ← mul_assoc, hu, mul_assoc, hd, mul_assoc]

section
variable {ρ : Matrix (Conf Λ) (Conf Λ) ℂ} (h : PairState ρ)
include h

theorem CrAn_le (Y X : List Λ) (hY : Y.Nodup) (hX : X.Nodup) (s t δ : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hG : ∀ y ∈ Y, ∀ x ∈ X, G ρ y x ≤ δ) :
    (avg ρ (Cr (rs Y fun _ => s) * An (rs X fun _ => t))).re ≤ s * t * δ * (Y.length * X.length) := by
  rw [avg_CrAn h]
  have c : ∀ l : List Λ, l.Nodup → ∑ x, (if x ∈ l then (1 : ℝ) else 0) = l.length := fun l hl => by
    rw [← List.toFinset_card_of_nodup hl, card_eq_sum_ones, Nat.cast_sum]
    simp only [← List.mem_toFinset, sum_ite_mem, univ_inter, Nat.cast_one]
  calc _ ≤ ∑ y, ∑ x, s * t * δ * ((if y ∈ Y then 1 else 0) * if x ∈ X then 1 else 0) := by
        refine sum_le_sum fun y _ => sum_le_sum fun x _ => ?_
        unfold rs
        by_cases hy : y ∈ Y
        · by_cases hx : x ∈ X
          · rw [if_pos hy, if_pos hx, if_pos hy, if_pos hx, mul_one, mul_one]
            exact mul_le_mul_of_nonneg_left (hG y hy x hx) (mul_nonneg hs ht)
          · simp [hx]
        · simp [hy]
    _ = _ := by rw [← c Y hY, ← c X hX, sum_mul_sum, mul_sum]; exact sum_congr rfl fun y _ => by rw [mul_sum]

/-- The bound for products of pair operators, `0 < ε ≤ 1`. -/
theorem mono_pairs_pos (X₂ W₂ W₁ X₁ : List Λ) (n₂ : X₂.Nodup) (m₂ : W₂.Nodup) (m₁ : W₁.Nodup) (n₁ : X₁.Nodup)
    (hK : X₂.length + W₁.length = W₂.length + X₁.length) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hdis : ∀ w ∈ W₁, w ∉ W₂) (h1 : ∀ y ∈ X₂, ∀ x ∈ X₁, G ρ y x ≤ ε) (h2 : ∀ y ∈ W₂, ∀ x ∈ W₁, G ρ y x ≤ ε) :
    (avg ρ (pw X₂ W₂ W₁ X₁)).re
      ≤ ((W₂.length + X₁.length : ℕ) : ℝ) ^ (W₂.length + X₁.length) * ε ^ ((X₁.length - W₁.length) + (W₁.length - X₁.length)) := by
  obtain ⟨u, v, hu, hv, huv, hu1, hv1, P, hP, hpow⟩ : ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u * v = 1 ∧ u * ε ≤ 1 ∧ v * ε ≤ 1 ∧ ∃ P : ℕ,
      P = (X₁.length - W₁.length) + (W₁.length - X₁.length) ∧ u ^ X₂.length * v ^ W₂.length * ε ^ P = 1 := by
    rcases le_total W₁.length X₁.length with hp | hp
    · refine ⟨ε⁻¹, ε, by positivity, hε.le, inv_mul_cancel₀ hε.ne', (inv_mul_cancel₀ hε.ne').le, by nlinarith, X₁.length - W₁.length, by omega, ?_⟩
      have e : X₂.length = W₂.length + (X₁.length - W₁.length) := by omega
      rw [e, mul_assoc, ← pow_add, ← mul_pow, inv_mul_cancel₀ hε.ne', one_pow]
    · refine ⟨ε, ε⁻¹, hε.le, by positivity, mul_inv_cancel₀ hε.ne', by nlinarith, (inv_mul_cancel₀ hε.ne').le, W₁.length - X₁.length, by omega, ?_⟩
      have e : W₂.length = X₂.length + (W₁.length - X₁.length) := by omega
      rw [e, mul_right_comm, ← pow_add, ← mul_pow, mul_inv_cancel₀ hε.ne', one_pow]
  have key := four_cap h X₂ W₂ W₁ X₁ n₂ m₂ m₁ n₁ (W₂.length + X₁.length) rfl hK (fun _ => u) (fun _ => v) (fun _ => 1) (fun _ => 1)
    (fun _ => hu) (fun _ => hv) (fun _ => zero_le_one) (fun _ => zero_le_one)
  simp only [List.map_const', List.prod_replicate, one_pow, mul_one] at key
  set K := W₂.length + X₁.length with hKdef
  have hcom : An (rs W₂ fun _ => v) * Cr (rs W₁ fun _ => 1) = Cr (rs W₁ fun _ => (1 : ℝ)) * An (rs W₂ fun _ => v) := by
    rw [An_eq, Cr_eq, sum_mul_sum, sum_mul_sum, sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((rs W₂ (fun _ => v) x : ℝ) : ℂ)]
    by_cases hxy : x = y
    · subst hxy
      have : rs W₁ (fun _ => (1 : ℝ)) x * rs W₂ (fun _ => v) x = 0 := by
        unfold rs
        by_cases h3 : x ∈ W₁
        · rw [if_neg (hdis x h3), mul_zero]
        · rw [if_neg h3, zero_mul]
      rw [← Complex.ofReal_mul, this]; simp
    · rw [b_bd x y hxy]
  have c1 : (R ρ (rs X₂ fun _ => u) (rs W₂ fun _ => v) (rs W₁ fun _ => 1) (rs X₁ fun _ => 1)).coeff 1 ≤ (K : ℝ) * K := by
    have b1 := CrAn_le h X₂ W₂ n₂ m₂ u v 1 hu hv (fun y _ x _ => G_le_one h y x)
    have b2 := CrAn_le h X₂ X₁ n₂ n₁ u 1 ε hu zero_le_one h1
    have b3 := CrAn_le h W₁ W₂ m₁ m₂ 1 v ε zero_le_one hv (fun y hy x hx => by rw [G_symm h]; exact h2 x hx y hy)
    have b4 := CrAn_le h W₁ X₁ m₁ n₁ 1 1 1 zero_le_one zero_le_one (fun y _ x _ => G_le_one h y x)
    rw [R_one h.cons, hcom]
    have p1 : (0 : ℝ) ≤ X₂.length * W₂.length := by positivity
    have p2 : (0 : ℝ) ≤ X₂.length * X₁.length := by positivity
    have p3 : (0 : ℝ) ≤ W₁.length * W₂.length := by positivity
    have p4 : (0 : ℝ) ≤ W₁.length * X₁.length := by positivity
    have q1 : (K : ℝ) = W₂.length + X₁.length := by rw [hKdef]; push_cast; ring
    have q2 : (K : ℝ) = X₂.length + W₁.length := by rw [← hK]; push_cast; ring
    have q3 : (K : ℝ) * K = X₂.length * W₂.length + X₂.length * X₁.length + W₁.length * W₂.length + W₁.length * X₁.length := by
      nth_rewrite 1 [q2]; rw [q1]; ring
    rw [q3]
    have r2 : u * 1 * ε * (X₂.length * X₁.length) ≤ X₂.length * X₁.length := by
      rw [mul_one]; exact mul_le_of_le_one_left p2 hu1
    have r3 : 1 * v * ε * (W₁.length * W₂.length) ≤ (W₁.length : ℝ) * W₂.length := by
      rw [one_mul]; exact mul_le_of_le_one_left p3 hv1
    rw [huv] at b1
    linarith
  have c0 : 0 ≤ (R ρ (rs X₂ fun _ => u) (rs W₂ fun _ => v) (rs W₁ fun _ => 1) (rs X₁ fun _ => 1)).coeff 1 := by
    rw [R_one h.cons]
    have n : ∀ (l : List Λ) (t : ℝ), 0 ≤ t → ∀ x, 0 ≤ rs l (fun _ => t) x := fun l t ht => rs_nonneg l _ fun _ => ht
    have a1 := ((NN.Cr _ (n X₂ u hu)).mul (NN.An _ (n W₂ v hv))).re_nonneg h
    have a2 := ((NN.Cr _ (n X₂ u hu)).mul (NN.An _ (n X₁ 1 zero_le_one))).re_nonneg h
    have a3 := ((NN.An _ (n W₂ v hv)).mul (NN.Cr _ (n W₁ 1 zero_le_one))).re_nonneg h
    have a4 := ((NN.Cr _ (n W₁ 1 zero_le_one)).mul (NN.An _ (n X₁ 1 zero_le_one))).re_nonneg h
    linarith
  have c2 : ((R ρ (rs X₂ fun _ => u) (rs W₂ fun _ => v) (rs W₁ fun _ => 1) (rs X₁ fun _ => 1)).coeff 1 / K) ^ K ≤ (K : ℝ) ^ K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · rw [h0]; simp
    · have : (0 : ℝ) < K := by exact_mod_cast h0
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [div_le_iff₀ this]; exact c1
  rw [← hP]
  calc _ = (avg ρ (pw X₂ W₂ W₁ X₁)).re * (u ^ X₂.length * v ^ W₂.length) * ε ^ P := by rw [mul_assoc, hpow, mul_one]
    _ ≤ (K : ℝ) ^ K * ε ^ P := by gcongr; exact key.trans c2

/-- The bound for products of pair operators, every `ε ≥ 0`. -/
theorem mono_pairs (X₂ W₂ W₁ X₁ : List Λ) (n₂ : X₂.Nodup) (m₂ : W₂.Nodup) (m₁ : W₁.Nodup) (n₁ : X₁.Nodup)
    (hK : X₂.length + W₁.length = W₂.length + X₁.length) (ε : ℝ) (hε : 0 ≤ ε)
    (hdis : ∀ w ∈ W₁, w ∉ W₂) (h1 : ∀ y ∈ X₂, ∀ x ∈ X₁, G ρ y x ≤ ε) (h2 : ∀ y ∈ W₂, ∀ x ∈ W₁, G ρ y x ≤ ε) :
    (avg ρ (pw X₂ W₂ W₁ X₁)).re
      ≤ ((W₂.length + X₁.length : ℕ) : ℝ) ^ (W₂.length + X₁.length) * ε ^ ((X₁.length - W₁.length) + (W₁.length - X₁.length)) := by
  set K := W₂.length + X₁.length
  set P := (X₁.length - W₁.length) + (W₁.length - X₁.length)
  have g := G_le_one h
  have key : ∀ e : ℝ, 0 < e → ε ≤ e → (avg ρ (pw X₂ W₂ W₁ X₁)).re ≤ (K : ℝ) ^ K * e ^ P := by
    intro e he hee
    refine (mono_pairs_pos h X₂ W₂ W₁ X₁ n₂ m₂ m₁ n₁ hK (min e 1) (lt_min he one_pos) (min_le_right _ _) hdis
      (fun y hy x hx => le_min ((h1 y hy x hx).trans hee) (g y x)) (fun y hy x hx => le_min ((h2 y hy x hx).trans hee) (g y x))).trans ?_
    gcongr
    exact min_le_left _ _
  rcases hε.eq_or_lt with h0 | h0
  · have hc : Filter.Tendsto (fun e : ℝ => (K : ℝ) ^ K * e ^ P) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((K : ℝ) ^ K * 0 ^ P)) :=
      ((continuous_const.mul (continuous_id.pow P)).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [← h0]
    refine ge_of_tendsto hc (Filter.eventually_of_mem self_mem_nhdsWithin fun e he => key e he ?_)
    rw [← h0]; exact le_of_lt he
  · exact key ε h0 le_rfl

/-! ### Electrons -/

omit h in
/-- `∏_{x ∈ Wu} c*_{x↑} ∏_{x ∈ Xu} c_{x↑} ∏_{x ∈ Wd} c*_{x↓} ∏_{x ∈ Xd} c_{x↓}`, the factors in the order of the lists. -/
def mon (Wu Xu Wd Xd : List Λ) : Matrix (Conf Λ) (Conf Λ) ℂ :=
  (Wu.map fun x => (cE x .up)ᴴ).prod * (Xu.map fun x => cE x .up).prod * (Wd.map fun x => (cE x .dn)ᴴ).prod * (Xd.map fun x => cE x .dn).prod

omit h in
theorem conj_list (l : List Λ) (f : Λ → Matrix (Conf Λ) (Conf Λ) ℂ) : ((l.map f).prod)ᴴ = (l.reverse.map fun x => (f x)ᴴ).prod := by
  induction l with
  | nil => simp
  | cons x l ih => simp [conjTranspose_mul, ih]

/-- The word of `O₂* O₁`. -/
def mword (Wu₂ Xu₂ Wd₂ Xd₂ Wu₁ Xu₁ Wd₁ Xd₁ : List Λ) : EWord Λ :=
  Xd₂.reverse.map (fun x => (x, .dn, true)) ++ Wd₂.reverse.map (fun x => (x, .dn, false)) ++ Xu₂.reverse.map (fun x => (x, .up, true))
    ++ Wu₂.reverse.map (fun x => (x, .up, false)) ++ Wu₁.map (fun x => (x, .up, true)) ++ Xu₁.map (fun x => (x, .up, false))
    ++ Wd₁.map (fun x => (x, .dn, true)) ++ Xd₁.map (fun x => (x, .dn, false))

omit h in
theorem mword_we (Wu₂ Xu₂ Wd₂ Xd₂ Wu₁ Xu₁ Wd₁ Xd₁ : List Λ) :
    (mon Wu₂ Xu₂ Wd₂ Xd₂)ᴴ * mon Wu₁ Xu₁ Wd₁ Xd₁ = we (mword Wu₂ Xu₂ Wd₂ Xd₂ Wu₁ Xu₁ Wd₁ Xd₁) := by
  have e : ∀ (l : List Λ) (s : Spin) (c : Bool), we (l.map fun x => (x, s, c)) = (l.map fun x => el (x, s, c)).prod := fun l s c => by
    rw [we, List.map_map]; rfl
  simp only [mword, we_append, e, mon, conjTranspose_mul, conj_list, conjTranspose_conjTranspose]
  simp [el, mul_assoc]

omit h [LinearOrder Λ] [Fintype Λ] in
theorem proj_same (l : List Λ) (s : Spin) (c : Bool) : proj s (l.map fun x => (x, s, c)) = l.map fun x => (x, c) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [proj, ih]

omit h [LinearOrder Λ] [Fintype Λ] in
theorem proj_other (l : List Λ) (s t : Spin) (hst : t ≠ s) (c : Bool) : proj s (l.map fun x => (x, t, c)) = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [proj, ih, hst]

/-- The pair word of four lists. -/
def pword (X₂ W₂ W₁ X₁ : List Λ) : Word Λ :=
  X₂.map (fun x => (x, true)) ++ W₂.map (fun x => (x, false)) ++ W₁.map (fun x => (x, true)) ++ X₁.map (fun x => (x, false))

omit h in
theorem pword_eq (X₂ W₂ W₁ X₁ : List Λ) : w2 (pword X₂ W₂ W₁ X₁) = pw X₂ W₂ W₁ X₁ := by
  simp [w2, pword, pw, List.map_map, Function.comp_def, pc_dE, pa_cE, mul_assoc]

omit h [LinearOrder Λ] [Fintype Λ] in
theorem pword_bal (X₂ W₂ W₁ X₁ : List Λ) (hK : X₂.length + W₁.length = W₂.length + X₁.length) : Bal (pword X₂ W₂ W₁ X₁) := by
  simp [Bal, nc, na, pword, List.map_map, Function.comp_def]
  omega

/-- **Every product of electron operators in two disjoint regions** (Theorem 2.3 of the paper).  `O₁` acts on the first region and removes `p↑ = |Xu₁| - |Wu₁|` up
and `p↓ = |Xd₁| - |Wd₁|` down electrons, `O₂` does the same on the second one.  If `G(y,x) ≤ ε` for `x` in the first and `y` in the second region, then
`|⟨O₂* O₁⟩|² ≤ K↑^K↑ K↓^K↓ ε^(|p↑| + |p↓|)`, `K = |W₂| + |X₁|` for each spin. -/
theorem monomials (Wu₂ Xu₂ Wd₂ Xd₂ Wu₁ Xu₁ Wd₁ Xd₁ : List Λ) (a₁ : Wu₁.Nodup) (a₂ : Xu₁.Nodup) (a₃ : Wd₁.Nodup) (a₄ : Xd₁.Nodup)
    (b₁ : Wu₂.Nodup) (b₂ : Xu₂.Nodup) (b₃ : Wd₂.Nodup) (b₄ : Xd₂.Nodup) (R₁ R₂ : Finset Λ) (hR : Disjoint R₁ R₂)
    (hR₁ : ∀ x, x ∈ Wu₁ ∨ x ∈ Xu₁ ∨ x ∈ Wd₁ ∨ x ∈ Xd₁ → x ∈ R₁) (hR₂ : ∀ x, x ∈ Wu₂ ∨ x ∈ Xu₂ ∨ x ∈ Wd₂ ∨ x ∈ Xd₂ → x ∈ R₂)
    (pu : Xu₂.length + Wu₁.length = Wu₂.length + Xu₁.length) (pd : Xd₂.length + Wd₁.length = Wd₂.length + Xd₁.length)
    (ε : ℝ) (hε : 0 ≤ ε) (hG : ∀ x ∈ R₁, ∀ y ∈ R₂, G ρ y x ≤ ε) :
    ‖avg ρ ((mon Wu₂ Xu₂ Wd₂ Xd₂)ᴴ * mon Wu₁ Xu₁ Wd₁ Xd₁)‖ ^ 2
      ≤ (((Wu₂.length + Xu₁.length : ℕ) : ℝ) ^ (Wu₂.length + Xu₁.length) * ε ^ ((Xu₁.length - Wu₁.length) + (Wu₁.length - Xu₁.length)))
        * (((Wd₂.length + Xd₁.length : ℕ) : ℝ) ^ (Wd₂.length + Xd₁.length) * ε ^ ((Xd₁.length - Wd₁.length) + (Wd₁.length - Xd₁.length))) := by
  have e1 : proj .up (mword Wu₂ Xu₂ Wd₂ Xd₂ Wu₁ Xu₁ Wd₁ Xd₁) = pword Xu₂.reverse Wu₂.reverse Wu₁ Xu₁ := by
    simp only [mword, proj_append, proj_same, proj_other _ .up .dn (by decide), pword, List.nil_append, List.append_nil]
  have e2 : proj .dn (mword Wu₂ Xu₂ Wd₂ Xd₂ Wu₁ Xu₁ Wd₁ Xd₁) = pword Xd₂.reverse Wd₂.reverse Wd₁ Xd₁ := by
    simp only [mword, proj_append, proj_same, proj_other _ .dn .up (by decide), pword, List.nil_append, List.append_nil]
  have hdis : ∀ x, x ∈ R₁ → x ∉ R₂ := fun x hx hy => (disjoint_left.1 hR) hx hy
  have m := mirror h (mword Wu₂ Xu₂ Wd₂ Xd₂ Wu₁ Xu₁ Wd₁ Xd₁) (by rw [e1]; exact pword_bal _ _ _ _ (by simpa using pu))
    (by rw [e2]; exact pword_bal _ _ _ _ (by simpa using pd))
  rw [← mword_we, e1, e2, pword_eq, pword_eq] at m
  refine m.trans ?_
  have t1 := mono_pairs h Xu₂.reverse Wu₂.reverse Wu₁ Xu₁ (List.nodup_reverse.2 b₂) (List.nodup_reverse.2 b₁) a₁ a₂ (by simpa using pu) ε hε
    (fun w hw hw' => hdis w (hR₁ w (by tauto)) (hR₂ w (by rw [List.mem_reverse] at hw'; tauto)))
    (fun y hy x hx => hG x (hR₁ x (by tauto)) y (hR₂ y (by rw [List.mem_reverse] at hy; tauto)))
    (fun y hy x hx => hG x (hR₁ x (by tauto)) y (hR₂ y (by rw [List.mem_reverse] at hy; tauto)))
  have t2 := mono_pairs h Xd₂.reverse Wd₂.reverse Wd₁ Xd₁ (List.nodup_reverse.2 b₄) (List.nodup_reverse.2 b₃) a₃ a₄ (by simpa using pd) ε hε
    (fun w hw hw' => hdis w (hR₁ w (by tauto)) (hR₂ w (by rw [List.mem_reverse] at hw'; tauto)))
    (fun y hy x hx => hG x (hR₁ x (by tauto)) y (hR₂ y (by rw [List.mem_reverse] at hy; tauto)))
    (fun y hy x hx => hG x (hR₁ x (by tauto)) y (hR₂ y (by rw [List.mem_reverse] at hy; tauto)))
  rw [List.length_reverse] at t1 t2
  exact mul_le_mul t1 t2 ((pw_NN _ _ _ _).re_nonneg h) (by positivity)

end

end NoChargedOrder
