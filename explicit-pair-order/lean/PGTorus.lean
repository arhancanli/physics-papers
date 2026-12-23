import PGTop
import GDTorus

/-! # The torus: Gaussian domination in discrete time with an operator `P_*` at the far left (geometry from `GDTorus`) -/

open Finset GD

noncomputable section

namespace PG

variable {d : ℕ} {n : Fin d → ℕ} [hn : ∀ μ, NeZero (n μ)]

/-- **The system of Section 4.1 on the torus.** -/
def torus (n : Fin d → ℕ) [∀ μ, NeZero (n μ)] {A K : Type} (e : A → ℝ) (e_sq : ∀ a, e a * e a = 1) (ω : K → A → ℝ)
    (ty : K → Bool) (g : K → ℝ) (g_nonneg : ∀ k, 0 ≤ g k) (G : K → Bil A) (top : Poly (Blk n × A)) : Sys (Blk n) (Bnd n) A K where
  ev := evT
  p := pT
  q := qT
  hp b := by
    unfold pT; split_ifs with h
    · exact h
    · rw [evT_shift]; simpa using h
  hq b := by
    unfold qT; split_ifs with h
    · rw [evT_shift, h]; rfl
    · simpa using h
  s := sT
  e := e
  e_sq := e_sq
  ω := ω
  ty := ty
  g := g
  g_nonneg := g_nonneg
  G := G
  top := top


/-- **The pairs of planes of the torus** satisfy all requirements of `Mir`. -/
def mirT {A K : Type} (e : A → ℝ) (e_sq : ∀ a, e a * e a = 1) (ω : K → A → ℝ)
    (ty : K → Bool) (g : K → ℝ) (g_nonneg : ∀ k, 0 ≤ g k) (G : K → Bil A) (top : Poly (Blk n × A)) (μ : Fin d) (j : ZMod (2 * n μ)) :
    Mir (torus n e e_sq ω ty g g_nonneg G top) where
  left := leftT μ j
  r := rT μ j
  rr := rT_rT μ j
  left_r := leftT_rT μ j
  ev_r := evT_rT μ j
  R := RT μ j
  s_neg _ := rfl
  side_left b hb := by
    obtain ⟨h1, h2⟩ := side_left_T μ j b hb
    show leftT μ j (pT b) = true ∧ leftT μ j (qT b) = true
    unfold pT qT; split_ifs
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩
  side_zero b hb := by
    obtain ⟨hν, hy⟩ := side_zero_T μ j b hb
    have h1 : shift b.1 b.2 = rT μ j b.1 := by rw [hν]; exact shift_eq_rT μ j b.1 hy
    show qT b = rT μ j (pT b)
    unfold pT qT; split_ifs
    · exact h1
    · rw [h1, rT_rT]
  θp b hb := by
    show pT (θT μ j b) = rT μ j (qT b)
    obtain ⟨B, ν⟩ := b
    by_cases h : ν = μ
    · subst h
      simp only [θT, pT, qT, ite_true]
      rw [evT_rT, evT_shift, Bool.not_not]
      split_ifs
      · rfl
      · exact shift_rT_shift ν j B
    · simp only [θT, pT, qT, h, ite_false]
      rw [evT_rT]
      cases evT B
      · simp
      · simp [rT_shift_ne μ j B h]
  θq b hb := by
    show qT (θT μ j b) = rT μ j (pT b)
    obtain ⟨B, ν⟩ := b
    by_cases h : ν = μ
    · subst h
      simp only [θT, pT, qT, ite_true]
      rw [evT_rT, evT_shift, Bool.not_not]
      split_ifs
      · exact shift_rT_shift ν j B
      · rfl
    · simp only [θT, pT, qT, h, ite_false]
      rw [evT_rT]
      cases evT B
      · simp [rT_shift_ne μ j B h]
      · simp
  η := ηT μ j
  η_sq := ηT_sq μ j
  gauge_left b hb := by
    show sT (θT μ j b) * (ηT μ j (pT b) * ηT μ j (qT b)) = sT b
    rw [← gauge_left_T μ j b hb]
    unfold pT qT; split_ifs
    · rfl
    · rw [mul_comm (ηT μ j (shift b.1 b.2))]
  gauge_p b hb hl := by
    show sT b * ηT μ j (pT b) = 1
    have h1 : pT b = b.1 ∨ pT b = shift b.1 b.2 := by
      unfold pT; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [gauge_cross_T μ j b hb _ h1 hl, ← eps_evT]
    have h2 : evT (pT b) = true := (torus n e e_sq ω ty g g_nonneg G top).hp b
    rw [h2]; rfl
  gauge_q b hb hl := by
    show sT b * ηT μ j (qT b) = -1
    have h1 : qT b = b.1 ∨ qT b = shift b.1 b.2 := by
      unfold qT; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    rw [gauge_cross_T μ j b hb _ h1 hl, ← eps_evT]
    have h2 : evT (qT b) = false := (torus n e e_sq ω ty g g_nonneg G top).hq b
    rw [h2]; rfl

/-- `𝒯[K_h²]`, `K_h = ∑_b h_b (X_B - X_{B'})`, for bonds `b = (B, μ)`, `B' = B + e_μ`, in this orientation. -/
def TKh {A K : Type} [Fintype A] [LinearOrder A] [Fintype K] [LinearOrder K] (S : Sys (Blk n) (Bnd n) A K)
    (w : K → K → ℝ) (h : Bnd n → ℝ) : ℝ :=
  ∑ b : Bnd n, ∑ b' : Bnd n, h b * h b' * (S.XX w b.1 b'.1 - S.XX w b.1 (shift b'.1 b'.2)
    - S.XX w (shift b.1 b.2) b'.1 + S.XX w (shift b.1 b.2) (shift b'.1 b'.2))

/-- **Gaussian domination in discrete time** (Theorem 4.1 of pair-order-triangles) with letters built from any real orbitals `ω_k` and any
operator at the far left that is a sum of squares for every pair of planes. -/
theorem theorem_F [NeZero d] {A K : Type} [Fintype A] [LinearOrder A] [Fintype K] [LinearOrder K] [Nonempty K]
    (e : A → ℝ) (e_sq : ∀ a, e a * e a = 1) (ω : K → A → ℝ) (ty : K → Bool) (g : K → ℝ) (g_nonneg : ∀ k, 0 ≤ g k)
    (G : K → Bil A) (top : Poly (Blk n × A)) (T : ∀ (μ : Fin d) (j : ZMod (2 * n μ)), Top (mirT (n := n) e e_sq ω ty g g_nonneg G top μ j)) (w : K → K → ℝ) (hw : ∀ k l, w k l = - w l k) (h : Bnd n → ℝ) :
    0 ≤ (torus n e e_sq ω ty g g_nonneg G top).Z ∧
      TKh (torus n e e_sq ω ty g g_nonneg G top) w h
        ≤ (1 / 2 : ℝ) * (torus n e e_sq ω ty g g_nonneg G top).wn w * (∑ b, h b ^ 2) * (torus n e e_sq ω ty g g_nonneg G top).Z := by
  set S := torus n e e_sq ω ty g g_nonneg G top
  haveI : Nonempty (Σ μ : Fin d, ZMod (2 * n μ)) := ⟨⟨0, 0⟩⟩
  have hcov : ∀ b : Bnd n, ∃ p : Σ μ : Fin d, ZMod (2 * n μ),
      (mirT (n := n) e e_sq ω ty g g_nonneg G top p.1 p.2).R.side b = 0 := by
    rintro ⟨B, ν⟩
    refine ⟨⟨ν, B ν⟩, ?_⟩
    show sideT ν (B ν) ⟨B, ν⟩ = 0
    have h1 : yT ν (B ν) B = -1 := by unfold yT; ring
    have h2 : (yT ν (B ν) B).val = 2 * n ν - 1 := (eq_neg_one_iff _).2 h1
    simp only [sideT, ite_true, h2, or_true]
  -- orientation: `X_B - X_{B'}` is `ε_B` times `X_even - X_odd`
  let o : Bnd n → ℝ := fun b => if evT b.1 then 1 else -1
  have ho : ∀ b, o b * o b = 1 := fun b => by simp only [o]; split_ifs <;> norm_num
  have main := finite_gaussian_domination (S := S) (fun p : Σ μ : Fin d, ZMod (2 * n μ) =>
    mirT (n := n) e e_sq ω ty g g_nonneg G top p.1 p.2) (fun p => T p.1 p.2) hcov w hw (fun b => o b * h b)
  refine ⟨main.1, ?_⟩
  have e1 : ∑ b, (o b * h b) ^ 2 = ∑ b, h b ^ 2 := sum_congr rfl fun b _ => by
    rw [mul_pow, sq (o b), ho, one_mul]
  have e2 : TKh S w h = ∑ b, ∑ b', o b * h b * (o b' * h b') * S.KK w b b' := by
    unfold TKh
    refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => ?_
    have hend : ∀ (F : Blk n → ℝ) (b : Bnd n), F (S.p b) - F (S.q b) = o b * (F b.1 - F (shift b.1 b.2)) := by
      intro F b
      show F (pT b) - F (qT b) = _
      simp only [pT, qT, o]; split_ifs <;> ring
    have k1 : S.KK w b b' = (S.XX w (S.p b) (S.p b') - S.XX w (S.q b) (S.p b'))
        - (S.XX w (S.p b) (S.q b') - S.XX w (S.q b) (S.q b')) := by unfold Sys.KK; ring
    rw [k1, hend (fun C => S.XX w C (S.p b')) b, hend (fun C => S.XX w C (S.q b')) b]
    have k2 := hend (S.XX w b.1) b'
    have k3 := hend (S.XX w (shift b.1 b.2)) b'
    have h1 := ho b
    have h2 := ho b'
    linear_combination (- (o b * o b * h b * o b' * h b')) * k2 + (o b * o b * h b * o b' * h b') * k3
      - (h b * h b' * (o b' * o b') * (S.XX w b.1 b'.1 - S.XX w b.1 (shift b'.1 b'.2)
        - S.XX w (shift b.1 b.2) b'.1 + S.XX w (shift b.1 b.2) (shift b'.1 b'.2))) * h1
      - (h b * h b' * (S.XX w b.1 b'.1 - S.XX w b.1 (shift b'.1 b'.2)
        - S.XX w (shift b.1 b.2) b'.1 + S.XX w (shift b.1 b.2) (shift b'.1 b'.2))) * h2
  rw [e2, ← e1]; exact main.2

end PG
