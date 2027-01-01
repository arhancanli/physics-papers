import Doped.Exchange

/-!
# Boundedly many exchanges

`Ch M n π`: the permutation `π` of the sites is a product of at most `n` exchanges of neighbours. `GG u x₁ x₂ y₁ y₂` is the amplitude
`⟨a_x₁ a_x₂ a*_y₁ a*_y₂⟩` in the state `u ≥ 0`. If it is small, it stays small after a bounded number of exchanges (`move`).
-/

open Finset BoseHubbard
open scoped Pointwise

namespace Doped
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

omit [Fintype Λ] in
theorem exch_arith {s ε w : ℝ} (hs : 0 < s) (h1 : s ≤ ε / 96) (hw : w ≤ (s * ε / 4) ^ 2) (hε : 0 < ε) : 2 / s * (√w + 24 * s ^ 2) ≤ ε := by
  have h2 : √w ≤ s * ε / 4 := (Real.sqrt_le_sqrt hw).trans (by rw [Real.sqrt_sq (by positivity)])
  calc 2 / s * (√w + 24 * s ^ 2) ≤ 2 / s * (s * ε / 4 + 24 * s ^ 2) := by gcongr
    _ = ε / 2 + 48 * s := by field_simp; ring
    _ ≤ ε := by linarith

inductive Ch (M : HB Λ) : ℕ → Equiv.Perm Λ → Prop
  | one (n : ℕ) : Ch M n 1
  | cons {n : ℕ} {a b : Λ} {π : Equiv.Perm Λ} : 1 ≤ M.t a b → Ch M n π → Ch M (n + 1) (Equiv.swap a b * π)

theorem Ch.mono {M : HB Λ} {n : ℕ} {π : Equiv.Perm Λ} (h : Ch M n π) : ∀ {m : ℕ}, n ≤ m → Ch M m π := by
  induction h with
  | one n => exact fun _ => Ch.one _
  | cons h1 _ ih =>
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact Ch.cons h1 (ih (by omega))

theorem Ch.append {M : HB Λ} {m n : ℕ} {π ρ : Equiv.Perm Λ} (h : Ch M m π) (k : Ch M n ρ) : Ch M (m + n) (π * ρ) := by
  induction h with
  | one m => rw [one_mul]; exact k.mono (by omega)
  | @cons m a b π h1 _ ih => rw [mul_assoc, show m + 1 + n = m + n + 1 by omega]; exact Ch.cons h1 ih

inductive Near (M : HB Λ) : ℕ → Λ → Λ → Prop
  | refl (n : ℕ) (x : Λ) : Near M n x x
  | cons {n : ℕ} {x y z : Λ} : 1 ≤ M.t x z → Near M n z y → Near M (n + 1) x y

theorem Near.mono {M : HB Λ} {n : ℕ} {x y : Λ} (h : Near M n x y) : ∀ {m : ℕ}, n ≤ m → Near M m x y := by
  induction h with
  | refl n x => exact fun _ => Near.refl _ _
  | cons h1 _ ih =>
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact Near.cons h1 (ih (by omega))

theorem Near.trans {M : HB Λ} {m n : ℕ} {x y z : Λ} (h : Near M m x y) (k : Near M n y z) : Near M (m + n) x z := by
  induction h with
  | refl m x => exact k.mono (by omega)
  | @cons m x y w h1 _ ih => rw [show m + 1 + n = m + n + 1 by omega]; exact Near.cons h1 (ih k)

theorem Near.symm {M : HB Λ} {n : ℕ} {x y : Λ} (h : Near M n x y) : Near M n y x := by
  induction h with
  | refl n x => exact Near.refl _ _
  | @cons n x y w h1 _ ih => exact ih.trans (Near.cons (M.symm x w ▸ h1) (Near.refl 0 _))

theorem Near.swap {M : HB Λ} {n : ℕ} {x y : Λ} (h : Near M n x y) : Ch M (2 * n) (Equiv.swap x y) := by
  induction h with
  | refl n x => rw [Equiv.swap_self]; exact Ch.one _
  | @cons n x y z h1 _ ih =>
    by_cases e1 : y = x
    · rw [e1, Equiv.swap_self]; exact Ch.one _
    have e3 : Ch M 1 (Equiv.swap x z) := by simpa using Ch.cons h1 (Ch.one 0)
    by_cases e2 : y = z
    · rw [e2]; exact e3.mono (by omega)
    have := Equiv.swap_mul_swap_mul_swap e2 e1
    rw [← this, Equiv.swap_comm z x, Equiv.swap_comm y z]
    exact ((e3.append ih).append e3).mono (by omega)

/-- Four different sites are brought to four other different sites. -/
theorem reach {M : HB Λ} {m : ℕ} {z x : Fin 4 → Λ} (hz : Function.Injective z) (hx : Function.Injective x) (h : ∀ i, Near M m (z i) (x i)) :
    ∃ π, Ch M (64 * m) π ∧ ∀ i, π (z i) = x i := by
  have key : ∀ k : ℕ, k ≤ 4 → ∃ π, Ch M (4 * (2 ^ k * m)) π ∧ (∀ i : Fin 4, (i : ℕ) < k → π (z i) = x i) ∧ ∀ i, Near M (2 ^ k * m) (π (z i)) (x i) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨1, Ch.one _, fun i hi => absurd hi (Nat.not_lt_zero _), fun i => by simpa using h i⟩
    | succ k ih =>
      intro hk
      obtain ⟨π, h1, h2, h3⟩ := ih (by omega)
      set i₀ : Fin 4 := ⟨k, by omega⟩ with hi₀
      set u := π (z i₀) with hu
      have e : 2 ^ (k + 1) * m = 2 ^ k * m + 2 ^ k * m := by ring
      refine ⟨Equiv.swap u (x i₀) * π, ((h3 i₀).swap.append h1).mono (by omega), fun i hi => ?_, fun i => ?_⟩
      · rw [Equiv.Perm.mul_apply]
        by_cases e1 : i = i₀
        · rw [e1, ← hu, Equiv.swap_apply_left]
        · have e2 : (i : ℕ) < k := by
            have : (i : ℕ) ≠ k := fun h => e1 (Fin.ext h)
            omega
          rw [Equiv.swap_apply_of_ne_of_ne, h2 i e2]
          · exact fun h => e1 (hz (π.injective h))
          · rw [h2 i e2]; exact fun h => e1 (hx h)
      · rw [Equiv.Perm.mul_apply, e]
        by_cases e1 : π (z i) = u
        · have : i = i₀ := hz (π.injective e1)
          rw [e1, Equiv.swap_apply_left, this]; exact Near.refl _ _
        by_cases e2 : π (z i) = x i₀
        · rw [e2, Equiv.swap_apply_right]
          exact (h3 i₀).trans (e2 ▸ h3 i)
        · rw [Equiv.swap_apply_of_ne_of_ne e1 e2]; exact (h3 i).mono (by omega)
  obtain ⟨π, h1, h2, -⟩ := key 4 le_rfl
  exact ⟨π, h1.mono (by omega), fun i => h2 i i.2⟩

noncomputable def GG (u : Finset Λ → ℝ) (x₁ x₂ y₁ y₂ : Λ) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset Λ => x₁ ∈ S ∧ x₂ ∈ S ∧ y₁ ∉ S ∧ y₂ ∉ S), u S * u ((Equiv.swap x₁ y₁ * Equiv.swap x₂ y₂) • S)

theorem GG_act (u : Finset Λ → ℝ) (π : Equiv.Perm Λ) (x₁ x₂ y₁ y₂ : Λ) : GG u (π x₁) (π x₂) (π y₁) (π y₂) =
    ∑ S ∈ univ.filter (fun S : Finset Λ => x₁ ∈ S ∧ x₂ ∈ S ∧ y₁ ∉ S ∧ y₂ ∉ S), u (π • S) * u (π • (Equiv.swap x₁ y₁ * Equiv.swap x₂ y₂) • S) := by
  rw [GG, sum_filter, sum_filter]
  conv_lhs => rw [← Equiv.sum_comp (MulAction.toPerm π)]
  refine sum_congr rfl fun S _ => ?_
  have e : ∀ z, (π z ∈ π • S) = (z ∈ S) := fun z => propext (Finset.smul_mem_smul_finset_iff π)
  simp only [MulAction.toPerm_apply, e]
  rw [Equiv.swap_apply_apply, Equiv.swap_apply_apply, smul_smul, smul_smul]
  congr 4
  group

/-- The symmetry between occupied and empty sites. -/
theorem GG_co (u : Finset Λ → ℝ) (x₁ x₂ y₁ y₂ : Λ) : GG (fun S => u Sᶜ) y₁ y₂ x₁ x₂ = GG u x₁ x₂ y₁ y₂ := by
  rw [GG, GG, sum_filter, sum_filter]
  conv_lhs => rw [← Equiv.sum_comp cpl]
  refine sum_congr rfl fun S _ => ?_
  have e : ∀ (ρ : Equiv.Perm Λ), (ρ • Sᶜ)ᶜ = ρ • S := fun ρ => by
    ext x
    rw [mem_compl, ← Finset.inv_smul_mem_iff, mem_compl, not_not, Finset.inv_smul_mem_iff]
  simp only [cpl_ap, mem_compl, not_not, compl_compl, e]
  rw [Equiv.swap_comm y₁ x₁, Equiv.swap_comm y₂ x₂]
  exact if_congr (by tauto) rfl rfl

variable {L : ℕ} [NeZero L]

/-- A set of small weight keeps a small weight after `n` exchanges, uniformly in the lattice. -/
theorem chain_small (deg : ∀ (L : ℕ) [NeZero L] (hL : 3 ≤ L) (x : Tor 3 L), ∑ y, (xy hL).t x y ≤ 6) : ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ (L : ℕ) [NeZero L] (hL : 3 ≤ L) (N : ℕ), N ≤ Fintype.card (Tor 3 L) → ∀ u, Low (xy hL) N u → ∀ π, Ch (xy hL) n π →
    ∀ A : Finset (Finset (Tor 3 L)), ∑ S ∈ A, u S ^ 2 ≤ η → ∑ S ∈ A, u (π • S) ^ 2 ≤ ε
  | 0, ε, hε => ⟨ε, hε, fun L _ hL N _ u _ π h A hA => by
      cases h; simpa only [one_smul] using hA⟩
  | n + 1, ε, hε => by
    set s := min (1 / 2) (ε / 96) with hs
    have s0 : 0 < s := lt_min (by norm_num) (by positivity)
    obtain ⟨η, h0, h⟩ := chain_small deg n (show 0 < (s * ε / 4) ^ 2 by positivity)
    refine ⟨min η ε, lt_min h0 hε, fun L _ hL N hN u hu π hπ A hA => ?_⟩
    cases hπ with
    | one => simp only [one_smul]; exact hA.trans (min_le_right _ _)
    | @cons _ a b π h1 h2 =>
      have h3 := h L hL N hN u hu π h2 A (hA.trans (min_le_left _ _))
      have inj : Set.InjOn (fun S : Finset (Tor 3 L) => π • S) A := fun S _ S' _ h => MulAction.injective π h
      have h4 := exchange (deg L hL) hN hu h1 s0 (min_le_left _ _) (A.image fun S => π • S)
      rw [sum_image inj, sum_image inj] at h4
      simp only [mul_smul]
      exact h4.trans (exch_arith s0 (min_le_right _ _) h3 hε)

theorem sum_sub_one {u : Finset Λ → ℝ} (h1 : ∑ S, u S ^ 2 = 1) (π : Equiv.Perm Λ) (A : Finset (Finset Λ)) : ∑ S ∈ A, u (π • S) ^ 2 ≤ 1 := by
  rw [← h1, ← sum_act π fun S => u S ^ 2]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

theorem cs_small {ι : Type*} (A : Finset ι) (f g : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hf : ∑ i ∈ A, f i ^ 2 ≤ ε ^ 2) (hg : ∑ i ∈ A, g i ^ 2 ≤ 1) :
    ∑ i ∈ A, f i * g i ≤ ε := by
  refine abs_le_of_sq_le_sq' ?_ hε |>.2
  refine (sum_mul_sq_le_sq_mul_sq A f g).trans ?_
  nlinarith [sum_nonneg fun i (_ : i ∈ A) => sq_nonneg (f i), sum_nonneg fun i (_ : i ∈ A) => sq_nonneg (g i)]

theorem move (deg : ∀ (L : ℕ) [NeZero L] (hL : 3 ≤ L) (x : Tor 3 L), ∑ y, (xy hL).t x y ≤ 6) (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧
    ∀ (L : ℕ) [NeZero L] (hL : 3 ≤ L) (N : ℕ), N ≤ Fintype.card (Tor 3 L) → ∀ u, Low (xy hL) N u → ∀ π, Ch (xy hL) n π →
    ∀ x₁ x₂ y₁ y₂, GG u x₁ x₂ y₁ y₂ ≤ η → GG u (π x₁) (π x₂) (π y₁) (π y₂) ≤ ε := by
  obtain ⟨η, h0, h⟩ := chain_small deg n (show 0 < (ε / 2) ^ 2 by positivity)
  refine ⟨η, h0, fun L _ hL N hN u hu π hπ x₁ x₂ y₁ y₂ hG => ?_⟩
  rw [GG_act]
  rw [GG] at hG
  set X := univ.filter (fun S : Finset (Tor 3 L) => x₁ ∈ S ∧ x₂ ∈ S ∧ y₁ ∉ S ∧ y₂ ∉ S)
  set ρ := Equiv.swap x₁ y₁ * Equiv.swap x₂ y₂
  have nn : ∀ S, 0 ≤ u S * u (ρ • S) := fun S => mul_nonneg (hu.pos _) (hu.pos _)
  have inj : Set.InjOn (fun S : Finset (Tor 3 L) => ρ • S) (X.filter fun S => ¬ u S ≤ u (ρ • S)) := fun S _ S' _ h => MulAction.injective ρ h
  have a1 := h L hL N hN u hu π hπ (X.filter fun S => u S ≤ u (ρ • S)) (le_trans (by
    refine (sum_le_sum fun S hS => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ X) fun S _ _ => nn S)
    have := (mem_filter.mp hS).2
    nlinarith [hu.pos S]) hG)
  have a2 := h L hL N hN u hu π hπ ((X.filter fun S => ¬ u S ≤ u (ρ • S)).image fun S => ρ • S) (le_trans (by
    rw [sum_image inj]
    refine (sum_le_sum fun S hS => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ X) fun S _ _ => nn S)
    have := (mem_filter.mp hS).2
    push_neg at this
    nlinarith [hu.pos (ρ • S)]) hG)
  rw [sum_image inj] at a2
  rw [← sum_filter_add_sum_filter_not X fun S => u S ≤ u (ρ • S)]
  have b1 := cs_small _ (fun S => u (π • S)) (fun S => u (π • ρ • S)) (half_pos hε).le a1 (by
    simpa only [mul_smul] using sum_sub_one hu.one (π * ρ) _)
  have b2 := cs_small _ (fun S => u (π • ρ • S)) (fun S => u (π • S)) (half_pos hε).le a2 (sum_sub_one hu.one π _)
  simp only [mul_comm (u (π • ρ • _))] at b2
  linarith

end Doped
