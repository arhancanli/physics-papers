import PGUnits

/-!
# Model A: the attractive Hubbard model on `ℤ³[K₅]`

Paper explicit-pair-order, Section 1, model A: the formulas for `𝖳`, `σ_xy`, `s_b` and `H_A`.  Block `B ∈ (ℤ/L)³` (here a torus with sides `2 n_μ`, `n_μ = L/2`), sites `(B,x)`, `x ∈ ℤ₅`, spin `s`.
-/

open GD Matrix Finset

noncomputable section

namespace PG

/-- Modes of a block: site `x ∈ ℤ₅` and spin (`true` = up). -/
def ModeA : Type := Fin 5 × Bool
instance : Fintype ModeA := inferInstanceAs (Fintype (Fin 5 × Bool))
instance : LinearOrder ModeA := LinearOrder.lift' (Fintype.equivFin ModeA) (Fintype.equivFin ModeA).injective

/-- The mode of site `x` and spin `s`. -/
def mA (x : Fin 5) (s : Bool) : ModeA := (x, s)

theorem sum_ModeA {M : Type} [AddCommMonoid M] (f : ModeA → M) : ∑ a, f a = ∑ x : Fin 5, ∑ s : Bool, f (mA x s) := Fintype.sum_prod_type f

/-- `σ_xy = 1` if `x - y = ±1`, `-1` if `x - y = ±2` modulo `5`, `0` if `x = y`. -/
def pentZ (x y : Fin 5) : ℤ := if x = y then 0 else if x - y = 1 ∨ y - x = 1 then 1 else -1
def pent (x y : Fin 5) : ℝ := pentZ x y

/-- `x ↦ 2x` modulo `5`. -/
def dbl : Fin 5 ≃ Fin 5 := ⟨fun x => 2 * x, fun x => 3 * x, by decide, by decide⟩

theorem pent_dbl (x y : Fin 5) : pent (dbl x) (dbl y) = - pent x y := by
  have h : ∀ x y : Fin 5, pentZ (2 * x) (2 * y) = - pentZ x y := by decide
  unfold pent; rw [show dbl x = 2 * x from rfl, show dbl y = 2 * y from rfl, h]; push_cast; ring
theorem pent_symm (x y : Fin 5) : pent x y = pent y x := by
  have h : ∀ x y : Fin 5, pentZ x y = pentZ y x := by decide
  unfold pent; rw [h]
theorem pent_self (x : Fin 5) : pent x x = 0 := by unfold pent pentZ; simp

variable {d : ℕ} {n : Fin d → ℕ} [hn : ∀ μ, NeZero (n μ)]

/-- **`H_A` as in the paper**: `-t ∑_B ∑_{x<y} σ_xy ∑_s (c*_{Bxs} c_{Bys} + c*_{Bys} c_{Bxs}) - λ ∑_b s_b ∑_{x,y} ∑_s (c*_{Bxs} c_{B+μ,ys} + c*_{B+μ,ys} c_{Bxs})
- |U| ∑_{B,x} (n_{Bx↑} n_{Bx↓} - N_{Bx}/2)`. -/
def HA (n : Fin d → ℕ) [∀ μ, NeZero (n μ)] (t lam U : ℝ) : FM n ModeA :=
  - t • ∑ B : Blk n, ∑ x : Fin 5, ∑ y : Fin 5, (if x < y then pent x y else 0) •
      ∑ s : Bool, (cs B (mA x s) * cc B (mA y s) + cs B (mA y s) * cc B (mA x s))
  - lam • ∑ b : Bnd n, sT b • ∑ x : Fin 5, ∑ y : Fin 5, ∑ s : Bool,
      (cs b.1 (mA x s) * cc (shift b.1 b.2) (mA y s) + cs (shift b.1 b.2) (mA y s) * cc b.1 (mA x s))
  - U • ∑ B : Blk n, ∑ x : Fin 5, (cs B (mA x true) * cc B (mA x true) * (cs B (mA x false) * cc B (mA x false))
      - (1 / 2 : ℝ) • (cs B (mA x true) * cc B (mA x true) + cs B (mA x false) * cc B (mA x false)))

/-- The hopping `∑_s (c*_{xs} c_{ys} + c*_{ys} c_{xs})` in a block. -/
def hopA (x y : Fin 5) : Bil ModeA := ∑ s : Bool, (EE (mA x s) (mA y s) + EE (mA y s) (mA x s))
/-- `n↑ n↓ - (n↑ + n↓)/2` on a site. -/
def intA (x : Fin 5) : Bil ModeA := EE (mA x true) (mA x true) * EE (mA x false) (mA x false)
  - (1 / 2 : ℝ) • (EE (mA x true) (mA x true) + EE (mA x false) (mA x false))
/-- The operator of one block. -/
def κA (t U : ℝ) : Bil ModeA := - t • ∑ x : Fin 5, ∑ y : Fin 5, (if x < y then pent x y else 0) • hopA x y - U • ∑ x : Fin 5, intA x

/-- The contact orbitals `a_s = ∑_x c_{xs}` (norm `√5`). -/
def ωA (s : Bool) (a : ModeA) : ℝ := if a.2 = s then 1 else 0

theorem orbA {M : Type} [Ring M] [Algebra ℝ M] (c : ModeA → M) (s : Bool) : orb ωA c s = ∑ x : Fin 5, c (mA x s) := by
  unfold orb ωA
  rw [sum_ModeA]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_eq_single s (fun s' hs => by simp [mA, hs])]; simp [mA]

theorem hop_sum {M : Type} [Ring M] (f g f' g' : Fin 5 → Bool → M) :
    ∑ s, ((∑ x, f x s) * (∑ y, g y s) + (∑ y, f' y s) * (∑ x, g' x s)) = ∑ x, ∑ y, ∑ s, (f x s * g y s + f' y s * g' x s) := by
  simp only [sum_mul_sum, sum_add_distrib]
  congr 1
  · rw [sum_comm]; exact sum_congr rfl fun x _ => sum_comm
  · have h : ∑ s, ∑ y, ∑ x, f' y s * g' x s = ∑ s, ∑ x, ∑ y, f' y s * g' x s := sum_congr rfl fun s _ => sum_comm
    rw [h, sum_comm]; exact sum_congr rfl fun x _ => sum_comm

/-- The Hamiltonian of the paper is of the form `Hlit`. -/
theorem HA_eq (t lam U : ℝ) : HA n t lam U = Hlit (κA t U) ωA (fun _ => lam) := by
  unfold HA Hlit
  have e1 : ∀ B : Blk n, evB (cc B) (cs B) (κA t U) = - t • ∑ x : Fin 5, ∑ y : Fin 5, (if x < y then pent x y else 0) •
      ∑ s : Bool, (cs B (mA x s) * cc B (mA y s) + cs B (mA y s) * cc B (mA x s))
      - U • ∑ x : Fin 5, ((cs B (mA x true) : FM n ModeA) * cc B (mA x true) * (cs B (mA x false) * cc B (mA x false))
      - (1 / 2 : ℝ) • (cs B (mA x true) * cc B (mA x true) + cs B (mA x false) * cc B (mA x false))) := fun B => by
    unfold κA hopA intA
    simp only [map_sub, map_smul, map_sum, map_add, map_mul, evB_EE]
  have e2 : ∀ b : Bnd n, (∑ s : Bool, lam • (orb ωA (cs b.1) s * orb ωA (cc (shift b.1 b.2)) s + orb ωA (cs (shift b.1 b.2)) s * orb ωA (cc b.1) s) : FM n ModeA)
      = lam • ∑ x : Fin 5, ∑ y : Fin 5, ∑ s : Bool,
      (cs b.1 (mA x s) * cc (shift b.1 b.2) (mA y s) + cs (shift b.1 b.2) (mA y s) * cc b.1 (mA x s)) := fun b => by
    rw [← smul_sum]
    simp only [orbA]
    rw [hop_sum (fun x s => cs b.1 (mA x s)) (fun y s => cc (shift b.1 b.2) (mA y s)) (fun y s => cs (shift b.1 b.2) (mA y s)) (fun x s => cc b.1 (mA x s))]
  simp only [e1, e2, sum_sub_distrib, ← smul_sum]
  have e3 : ∀ F : Bnd n → FM n ModeA, ∑ b, sT b • lam • F b = lam • ∑ b, sT b • F b := fun F => by
    rw [smul_sum]; exact sum_congr rfl fun b _ => smul_comm _ _ _
  rw [e3]; abel

/-- The renaming `x ↦ 2x` of the sites. -/
def πA : ModeA ≃ ModeA := Equiv.prodCongr dbl (Equiv.refl Bool)
theorem πA_apply (x : Fin 5) (s : Bool) : πA (mA x s) = mA (dbl x) s := rfl

theorem half_sum {M : Type} [AddCommGroup M] [Module ℝ M] (f : Fin 5 → Fin 5 → M) (hs : ∀ x y, f x y = f y x) (hd : ∀ x, f x x = 0) :
    ∑ x, ∑ y, (if x < y then f x y else 0) = (1 / 2 : ℝ) • ∑ x, ∑ y, f x y := by
  have h1 : ∑ x, ∑ y, f x y = ∑ x, ∑ y, (if x < y then f x y else 0) + ∑ x, ∑ y, (if y < x then f x y else 0) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]; refine sum_congr rfl fun y _ => ?_
    rcases lt_trichotomy x y with h | h | h
    · simp [h, h.not_gt]
    · subst h; simp [hd]
    · simp [h, h.not_gt]
  have h2 : ∑ x, ∑ y, (if y < x then f x y else 0) = ∑ x, ∑ y, (if x < y then f x y else 0) := by
    rw [sum_comm]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hs]
  rw [h1, h2, ← two_smul ℝ, smul_smul]; norm_num

theorem selfDual_A (t U : ℝ) : SelfDual (sperm πA (fun _ => 1)) (fun _ => 1) (κA t U) := by
  unfold κA
  refine SelfDual.sub (SelfDual.smul _ ?_) (SelfDual.smul _ ?_)
  · intro 𝓡 _ _ c d hc
    let H : Fin 5 → Fin 5 → 𝓡 := fun x y => ∑ s : Bool, (d (mA x s) * c (mA y s) + d (mA y s) * c (mA x s))
    have hH : ∀ x y, H x y = H y x := fun x y => sum_congr rfl fun s _ => add_comm _ _
    have e1 : ∀ x y, evB c d (hopA x y) = H x y := fun x y => by unfold hopA; simp only [map_sum, map_add, evB_EE]; rfl
    have e2 : ∀ x y, x ≠ y → evB (ren (sperm πA (fun _ => 1)) c) (ren (sperm πA (fun _ => 1)) d) (bet (fun _ => 1) (hopA x y)) = - H (dbl x) (dbl y) := by
      intro x y hxy
      unfold hopA
      rw [map_sum, map_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun s _ => ?_
      have hne : mA x s ≠ mA y s := fun h => hxy (congrArg Prod.fst h)
      rw [dual_hop πA (fun _ => 1) hc hne, mul_one, one_smul, πA_apply, πA_apply]
    simp only [map_sum, map_smul, e1]
    have l1 : ∑ x, ∑ y, (if x < y then pent x y else 0) • evB (ren (sperm πA (fun _ => 1)) c) (ren (sperm πA (fun _ => 1)) d) (bet (fun _ => 1) (hopA x y))
        = ∑ x, ∑ y, (if x < y then pent (dbl x) (dbl y) • H (dbl x) (dbl y) else 0) := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases h : x < y
      · rw [ite_eq_left h, ite_eq_left h, e2 x y h.ne, pent_dbl, smul_neg, neg_smul]
      · rw [ite_eq_right h, ite_eq_right h, zero_smul]
    have l2 : ∑ x, ∑ y, (if x < y then pent x y else 0) • H x y = ∑ x, ∑ y, (if x < y then pent x y • H x y else 0) :=
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => by split_ifs <;> simp
    rw [l1, l2, half_sum (fun x y => pent (dbl x) (dbl y) • H (dbl x) (dbl y)) (fun x y => by rw [pent_symm, hH]) (fun x => by rw [pent_self, zero_smul]),
      half_sum (fun x y => pent x y • H x y) (fun x y => by rw [pent_symm, hH]) (fun x => by rw [pent_self, zero_smul])]
    congr 1
    rw [← Equiv.sum_comp dbl (fun x => ∑ y, pent x y • H x y)]
    exact sum_congr rfl fun x _ => Equiv.sum_comp dbl (fun y => pent (dbl x) y • H (dbl x) y)
  · intro 𝓡 _ _ c d hc
    simp only [map_sum]
    rw [← Equiv.sum_comp dbl (fun x => evB c d (intA x))]
    refine sum_congr rfl fun x _ => ?_
    unfold intA
    simp only [map_sub, map_smul, map_add, map_mul, evB_EE, dual_n πA (fun _ => 1) hc (fun _ => by norm_num), πA_apply, sub_mul, mul_sub, one_mul, mul_one]
    module

theorem symm_A (t U : ℝ) : SymP (κA t U) := by
  unfold κA hopA intA
  exact ((SymP.sum _ _ fun x _ => SymP.sum _ _ fun y _ => (SymP.sum _ _ fun s _ => SymP.hop _ _).smul _).smul _).sub
    ((SymP.sum _ _ fun x _ => ((SymP.nn _).mul (SymP.nn _) (ComP.nn _ _)).sub (((SymP.nn _).add (SymP.nn _)).smul _)).smul _)

theorem num_A (t U : ℝ) : ComP NN (κA t U) := by
  unfold κA hopA intA
  exact ((ComP.sum _ _ fun x _ => ComP.sum _ _ fun y _ => (ComP.sum _ _ fun s _ => (ComP.NN_EE _ _).add (ComP.NN_EE _ _)).smul _).smul _).sub
    ((ComP.sum _ _ fun x _ => ((ComP.NN_EE _ _).mul (ComP.NN_EE _ _)).sub (((ComP.NN_EE _ _).add (ComP.NN_EE _ _)).smul _)).smul _)

theorem orth_A (s : Bool) (b : ModeA) : ∑ a, ωA s a * 1 * sperm πA (fun _ => 1) a b = ωA s b := by
  have h : ∀ a, ωA s a * 1 * sperm πA (fun _ => 1) a b = if πA a = b then ωA s b else 0 := fun a => by
    unfold sperm
    split_ifs with h
    · rw [← h, mul_one, mul_one]; rfl
    · simp
  simp only [h]
  rw [Fintype.sum_eq_single (πA.symm b) (fun a ha => ite_eq_right fun h' => ha (by rw [← h', Equiv.symm_apply_apply]))]
  simp

/-- Half filling: half of all modes is `5` electrons per block. -/
theorem half_A : Fintype.card (Blk n × ModeA) / 2 = 5 * Fintype.card (Blk n) := by
  have : Fintype.card ModeA = 10 := rfl
  rw [Fintype.card_prod, this]; omega

section Results
variable [NeZero d] (t U : ℝ) {lam : ℝ} (hl : 0 ≤ lam)
include hl

/-- **Model A, positive temperature** (`half = false`: all numbers of electrons; `half = true`: exactly `5 L³` electrons). -/
theorem GD_A (half : Bool) {β : ℝ} (hβ : 0 < β) {w : Bool ×ₗ Bool → Bool ×ₗ Bool → ℝ → ℝ → ℝ} (hw : Weight β w) (h : Bnd n → ℝ) :
    0 < trace (Qlit (n := n) (1 : Bil ModeA) half * NormedSpace.exp (-β • HA n t lam U)) ∧
    TKm epsB (fun _ => lam) (ψlit ωA) (fun X => (trace (Qlit (n := n) (1 : Bil ModeA) half * NormedSpace.exp (-β • HA n t lam U)))⁻¹
        * trace (Qlit (n := n) (1 : Bil ModeA) half * X)) (HA n t lam U) β w h
      ≤ (1 / 2 : ℝ) * wnm (fun _ : Bool ×ₗ Bool => lam) β w * ∑ b, h b ^ 2 := by
  rw [HA_eq]
  have G := Good.of_one (symm_A t U) (num_A t U) ωA
  have hne : (Clit (1 : Bil ModeA) : FM n ModeA) ≠ 0 := by rw [Clit_one]; exact one_ne_zero
  exact ⟨Z_pos (sperm_orth πA (fun _ => by norm_num)) (fun _ => by norm_num) (selfDual_A t U) SelfDual.one orth_A (fun _ => hl) G hne half hβ,
    GD_textbook (sperm_orth πA (fun _ => by norm_num)) (fun _ => by norm_num) (selfDual_A t U) SelfDual.one orth_A (fun _ => hl) G hne half hβ hw h⟩

/-- **Model A, ground states with `5 L³` electrons.**  `E0` is the lowest eigenvalue of `H_A` on the full Fock space (so `E(N) ≥ E(5L³)` for every `N`), `P0` projects onto the
eigenvectors with `5 L³` electrons, `P0 ≠ 0`, and Gaussian domination holds for the average over them. -/
theorem ground_A : ∃ (E0 : ℝ) (P0 : FM n ModeA), P0.IsSymm ∧ P0 * P0 = P0 ∧ 0 < trace P0 ∧
    (∀ v, P0 *ᵥ v = v ↔ (∀ ξ, ξ.card ≠ 5 * Fintype.card (Blk n) → v ξ = 0) ∧ HA n t lam U *ᵥ v = E0 • v) ∧
    (∀ v, E0 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (HA n t lam U *ᵥ v)) ∧
    ∀ τ : ℝ, 0 < τ → ∀ w : Bool ×ₗ Bool → Bool ×ₗ Bool → ℝ → ℝ → ℝ, Weight τ w → ∀ h : Bnd n → ℝ,
      TKm epsB (fun _ => lam) (ψlit ωA) (fun X => (trace P0)⁻¹ * trace (P0 * X)) (HA n t lam U - E0 • 1) τ w h
        ≤ (1 / 2 : ℝ) * wnm (fun _ : Bool ×ₗ Bool => lam) τ w * ∑ b, h b ^ 2 := by
  have G := Good.of_one (symm_A t U) (num_A t U) ωA
  have hne : (Clit (1 : Bil ModeA) : FM n ModeA) ≠ 0 := by rw [Clit_one]; exact one_ne_zero
  have h := GD_ground (n := n) (sperm_orth πA (fun _ => by norm_num)) (fun _ => by norm_num) (selfDual_A t U) SelfDual.one orth_A (fun _ => hl) G hne
  rw [← HA_eq, half_A, Clit_one] at h
  simpa only [one_mulVec, true_and, true_implies] using h

end Results

end PG
