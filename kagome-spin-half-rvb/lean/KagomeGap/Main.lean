import KagomeGap.Step
import KagomeGap.Scales

/-! **The gap on all parallelograms** (Proposition 6.4, step 2 of [HS], complete): from one bound for long overlaps. -/

namespace KagomeGap

/-- `w` runs over the ambient systems (finite boards with `cols w` columns and `rows w` rows). `ovc`, `ovr`: overlaps of at least
`K log (2 + b)` columns (rows) have an angle `<= c < 1`. `base`: every single shape has a gap, the same at every place of every board. -/
theorem gap_all {ι : Type*} (E : ι → Type*) [∀ w, NormedAddCommGroup (E w)] [∀ w, InnerProductSpace ℂ (E w)]
    [∀ w, FiniteDimensional ℂ (E w)] (T : ι → Type*) [∀ w, Fintype (T w)] [∀ w, DecidableEq (T w)]
    (y : ∀ w, Sys (E w) (T w)) (cols rows : ι → ℕ) {K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hc1 : c < 1)
    (ovc : ∀ w (i a j b l q h : ℕ), i + a ≤ cols w → j + b ≤ rows w → 2 ≤ b → q ≤ a → l + h ≤ q →
      K * Real.log (2 + b) ≤ h → (y w).ang i a j b l q ≤ c)
    (ovr : ∀ w (i a j b l q h : ℕ), i + a ≤ cols w → j + b ≤ rows w → 2 ≤ a → q ≤ b → l + h ≤ q →
      K * Real.log (2 + a) ≤ h → (y w).flip.ang j b i a l q ≤ c)
    (base : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ∃ g, 0 < g ∧ ∀ w (i j : ℕ), i + a ≤ cols w → j + b ≤ rows w →
      (y w).Gap g ((y w).terms i a j b)) :
    ∃ γ, 0 < γ ∧ ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ∀ w (i j : ℕ), i + a ≤ cols w → j + b ≤ rows w →
      (y w).Gap γ ((y w).terms i a j b) := by
  obtain ⟨L₁, hp⟩ := params hK hc hc1
  have lg : ∀ {b L : ℕ} {r : ℝ}, b ≤ L → K * Real.log (2 + L) ≤ r → K * Real.log (2 + b) ≤ r := fun {b L r} h h' => by
    refine le_trans ?_ h'
    gcongr
  have nums : ∀ L s : ℕ, 3 * (s * (L / (3 * s))) ≤ L := fun L s => by
    rw [← mul_assoc]; exact Nat.mul_div_le L (3 * s)
  have top : ∀ {s k : ℕ} (h : ℕ), k < s → k * h + h ≤ s * h := fun {s k} h hk => by
    calc k * h + h = (k + 1) * h := by ring
      _ ≤ s * h := Nat.mul_le_mul_right h hk
  refine scales (fun a b g => ∀ w (i j : ℕ), i + a ≤ cols w → j + b ≤ rows w → (y w).Gap g ((y w).terms i a j b))
    (fun a b g g' h l w i j u v => (h w i j u v).mono l) base (D := 4) (by norm_num) (max L₁ 2) ?_ ?_
  · intro L b g hL hb hbL hg H w i j hi hj
    obtain ⟨s, n, h₀, hs, hn, hK', hb', h2, hδ⟩ := hp L (by omega)
    have n1 := nums L s
    refine ((y w).recur (p := L / 3) (h := L / (3 * s)) (h₀ := h₀) hg.le hc hs h2 (by omega) hn hb'
      (fun l q h1 h3 => ovc w i L j b l q h₀ hi hj hb h1 h3 (lg hbL hK')) (fun k hk => ?_) fun k hk => ?_).mono ?_
    · have := top (L / (3 * s)) hk
      exact H _ (by omega) (by omega) w i j (by omega) hj
    · have := top (L / (3 * s)) hk
      exact H _ (by omega) (by omega) w _ j (by omega) hj
    · exact mul_le_mul_of_nonneg_left hδ hg.le
  · intro L a g hL ha haL hg H w i j hi hj
    obtain ⟨s, n, h₀, hs, hn, hK', hb', h2, hδ⟩ := hp L (by omega)
    have n1 := nums L s
    have H' : ∀ b : ℕ, 2 ≤ b → 3 * b ≤ 2 * L + 3 → ∀ j, j + b ≤ rows w → (y w).flip.Gap g ((y w).flip.terms j b i a) := by
      intro b u v j hj
      rw [Sys.flip_terms]; exact H b u v w i j hi hj
    have r := ((y w).flip.recur (i := j) (j := i) (b := a) (p := L / 3) (h := L / (3 * s)) (h₀ := h₀) hg.le hc hs h2
      (by omega) hn hb' (fun l q h1 h3 => ovr w i a j L l q h₀ hi hj ha h1 h3 (lg haL hK')) (fun k hk => ?_) fun k hk => ?_).mono
      (mul_le_mul_of_nonneg_left hδ hg.le)
    · rw [Sys.flip_terms] at r; exact r
    · have := top (L / (3 * s)) hk
      exact H' _ (by omega) (by omega) j (by omega)
    · have := top (L / (3 * s)) hk
      exact H' _ (by omega) (by omega) _ (by omega)

/-- an example for all hypotheses at once: one cell = one term, every term is the identity (no ground state, gap 1) -/
noncomputable def unitSys (w : ℕ × ℕ) : Sys ℂ (Fin w.1 × Fin w.2) where
  P _ := 1
  proj _ := proj_one
  c0 t := t.1
  c1 t := t.1
  r0 t := t.2
  r1 t := t.2
  col _ := ⟨le_rfl, by omega⟩
  row _ := ⟨le_rfl, by omega⟩
  comm _ _ _ _ := rfl

theorem unitSys_pr (w : ℕ × ℕ) {s : Finset (Fin w.1 × Fin w.2)} (h : s.Nonempty) : (unitSys w).Pr s = 0 := by
  obtain ⟨t, ht⟩ := h
  have : (unitSys w).ker s = ⊥ := by
    rw [eq_bot_iff]; intro x hx; exact (Submodule.mem_bot ℂ).2 (hx t ht)
  ext x
  have h1 : (unitSys w).Pr s 1 ∈ (unitSys w).ker s := Submodule.starProjection_apply_mem _ _
  rw [this] at h1
  simpa using h1

theorem unitSys_terms (w : ℕ × ℕ) {i a j b : ℕ} (hi : i + a ≤ w.1) (hj : j + b ≤ w.2) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((unitSys w).terms i a j b).Nonempty :=
  ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), by rw [Sys.mem_terms]; simp only [unitSys]; omega⟩

/-- the hypotheses of `gap_all` can be met -/
example : ∃ γ, 0 < γ ∧ ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ∀ (w : ℕ × ℕ) (i j : ℕ), i + a ≤ w.1 → j + b ≤ w.2 →
    (unitSys w).Gap γ ((unitSys w).terms i a j b) := by
  have pos : ∀ {b h : ℕ}, 1 * Real.log (2 + b) ≤ (h : ℝ) → 1 ≤ h := fun {b h} H => by
    by_contra h0
    have : h = 0 := by omega
    rw [this, one_mul, Nat.cast_zero] at H
    exact absurd H (not_le.2 (Real.log_pos (by have : (0 : ℝ) ≤ b := Nat.cast_nonneg b; linarith)))
  refine gap_all (fun _ => ℂ) (fun w : ℕ × ℕ => Fin w.1 × Fin w.2) unitSys Prod.fst Prod.snd (K := 1) (c := 0)
    zero_le_one le_rfl zero_lt_one ?_ ?_ fun a b ha hb => ⟨1, one_pos, fun w i j hi hj x => ?_⟩
  · intro w i a j b l q h hi hj hb hq hl hK
    have := pos hK
    rw [Sys.ang, unitSys_pr w (unitSys_terms w (by omega) hj (by omega) (by omega)),
      unitSys_pr w (unitSys_terms w hi hj (by omega) (by omega))]
    simp
  · intro w i a j b l q h hi hj ha hq hl hK
    have := pos hK
    have e : ∀ s, (unitSys w).flip.Pr s = (unitSys w).Pr s := fun _ => rfl
    rw [Sys.ang, Sys.flip_terms, Sys.flip_terms, Sys.flip_terms, e, e, e,
      unitSys_pr w (unitSys_terms w hi (by omega) (by omega) (by omega)),
      unitSys_pr w (unitSys_terms w hi hj (by omega) (by omega))]
    simp
  · obtain ⟨t, ht⟩ := unitSys_terms w hi hj (by omega) (by omega)
    rw [unitSys_pr w ⟨t, ht⟩]
    have := Finset.single_le_sum (f := fun t => ‖(unitSys w).P t x‖ ^ 2) (fun _ _ => by positivity) ht
    simpa [Sys.en, unitSys] using this

#print axioms gap_all
end KagomeGap
