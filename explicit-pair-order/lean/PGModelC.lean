import PGGlue

/-!
# The d-wave model: four polarisable plaquettes in every block

Paper explicit-dwave-order, Section 1: `h_u`, the contact orbitals `A_σ`, `E_σ`, the signs `s_b` and the Hamiltonian (1.2).  Block `B ∈ (ℤ/L)³` (sides `2 n_μ`, `n_μ = L/2`), plaquettes
`u = (B,x)`, `x = 1..4`; a plaquette has the sites `i = 0,1,2,3` in cyclic order with spin `σ` and two places `p`, `p'` for one localised electron.
-/

open GD Matrix Finset

noncomputable section

namespace PG

/-- Modes of a block: plaquette `x`, and there a site with spin, or a place of the localised electron (`true` = `p`, `false` = `p'`). -/
def ModeC : Type := Fin 4 × ((Fin 4 × Bool) ⊕ Bool)
instance : Fintype ModeC := inferInstanceAs (Fintype (Fin 4 × ((Fin 4 × Bool) ⊕ Bool)))
instance : LinearOrder ModeC := LinearOrder.lift' (Fintype.equivFin ModeC) (Fintype.equivFin ModeC).injective

/-- Site `i` with spin `s` of plaquette `x`. -/
def mC (x i : Fin 4) (s : Bool) : ModeC := (x, .inl (i, s))
/-- The place `p` of plaquette `x`. -/
def pC (x : Fin 4) : ModeC := (x, .inr true)
/-- The place `p'` of plaquette `x`. -/
def pC' (x : Fin 4) : ModeC := (x, .inr false)

theorem sum_ModeC {M : Type} [AddCommMonoid M] (f : ModeC → M) : ∑ a, f a = ∑ x : Fin 4, ((∑ i : Fin 4, ∑ s : Bool, f (mC x i s)) + (f (pC x) + f (pC' x))) := by
  refine (Fintype.sum_prod_type f).trans (sum_congr rfl fun x _ => ?_)
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]; rfl

section Unit
variable {𝓡 : Type} [Ring 𝓡] [Algebra ℝ 𝓡] (c d : ModeC → 𝓡)

/-- `N_u`, the number of mobile electrons of the plaquette. -/
def NC (x : Fin 4) : 𝓡 := ∑ i : Fin 4, ∑ s : Bool, d (mC x i s) * c (mC x i s)

/-- **`h_u` as in the paper**, `d = c*`: `-∑_{iσ} (c*_{iσ} c_{i+1,σ} + h.c.) + U ∑_i n_{i↑} n_{i↓} + V n_p (N - 4) - (U+V)/2 N - t_p (d_p* d_{p'} + d_{p'}* d_p)`. -/
def hC (U V tp : ℝ) (x : Fin 4) : 𝓡 :=
  - ∑ i : Fin 4, ∑ s : Bool, (d (mC x i s) * c (mC x (i + 1) s) + d (mC x (i + 1) s) * c (mC x i s))
  + U • ∑ i : Fin 4, d (mC x i true) * c (mC x i true) * (d (mC x i false) * c (mC x i false))
  + V • (d (pC x) * c (pC x) * (NC c d x - (4 : ℝ) • 1))
  - ((U + V) / 2) • NC c d x
  - tp • (d (pC x) * c (pC' x) + d (pC' x) * c (pC x))

/-- `A_σ = (c_{0σ} - c_{2σ})/√2`. -/
def AC (c : ModeC → 𝓡) (x : Fin 4) (s : Bool) : 𝓡 := (Real.sqrt 2)⁻¹ • (c (mC x 0 s) - c (mC x 2 s))
/-- `E_σ = (c_{1σ} - c_{3σ})/√2`. -/
def EC (c : ModeC → 𝓡) (x : Fin 4) (s : Bool) : 𝓡 := (Real.sqrt 2)⁻¹ • (c (mC x 1 s) - c (mC x 3 s))

end Unit

variable {d : ℕ} {n : Fin d → ℕ} [hn : ∀ μ, NeZero (n μ)]

/-- **The Hamiltonian of the paper**: `∑_u h_u - λ ∑_b s_b ∑_{x,y=1}^4 ∑_σ (A*_{Bxσ} A_{B+μ,yσ} + E*_{Bxσ} E_{B+μ,yσ} + h.c.)`. -/
def HC (n : Fin d → ℕ) [∀ μ, NeZero (n μ)] (U V tp lam : ℝ) : FM n ModeC :=
  ∑ B : Blk n, ∑ x : Fin 4, hC (cc B) (cs B) U V tp x
  - lam • ∑ b : Bnd n, sT b • ∑ x : Fin 4, ∑ y : Fin 4, ∑ s : Bool,
      (AC (cs b.1) x s * AC (cc (shift b.1 b.2)) y s + EC (cs b.1) x s * EC (cc (shift b.1 b.2)) y s
        + (AC (cs (shift b.1 b.2)) y s * AC (cc b.1) x s + EC (cs (shift b.1 b.2)) y s * EC (cc b.1) x s))

/-- `h_u` as an element of the algebra of the even operators of a block. -/
def kC (U V tp : ℝ) (x : Fin 4) : Bil ModeC :=
  - ∑ i : Fin 4, ∑ s : Bool, (EE (mC x i s) (mC x (i + 1) s) + EE (mC x (i + 1) s) (mC x i s))
  + U • ∑ i : Fin 4, EE (mC x i true) (mC x i true) * EE (mC x i false) (mC x i false)
  + V • (EE (pC x) (pC x) * (∑ i : Fin 4, ∑ s : Bool, EE (mC x i s) (mC x i s) - (4 : ℝ) • 1))
  - ((U + V) / 2) • ∑ i : Fin 4, ∑ s : Bool, EE (mC x i s) (mC x i s)
  - tp • (EE (pC x) (pC' x) + EE (pC' x) (pC x))

theorem evB_kC {𝓡 : Type} [Ring 𝓡] [Algebra ℝ 𝓡] (c d : ModeC → 𝓡) (U V tp : ℝ) (x : Fin 4) : evB c d (kC U V tp x) = hC c d U V tp x := by
  unfold kC hC NC
  simp only [map_sub, map_add, map_neg, map_smul, map_sum, map_mul, map_one, evB_EE]

/-- The operator of one block, `∑_x h_{(B,x)}`. -/
def κC (U V tp : ℝ) : Bil ModeC := ∑ x : Fin 4, kC U V tp x

/-- The constraint: exactly one localised electron on every plaquette. -/
def qC : Bil ModeC := glue pC pC'

/-- The four contact orbitals of a block: `(true, σ)` is `∑_x A_{xσ}`, `(false, σ)` is `∑_x E_{xσ}` (norm `2`). -/
def OrbC : Type := Bool × Bool
instance : Fintype OrbC := inferInstanceAs (Fintype (Bool × Bool))
instance : LinearOrder OrbC := LinearOrder.lift' (Fintype.equivFin OrbC) (Fintype.equivFin OrbC).injective
instance : Nonempty OrbC := ⟨(true, true)⟩

def cfC (m : Bool) (i : Fin 4) : ℝ := if m then ![1, 0, -1, 0] i else ![0, 1, 0, -1] i
def ωC (o : OrbC) (a : ModeC) : ℝ := match a.2 with
  | .inl (i, s) => if s = o.2 then (Real.sqrt 2)⁻¹ * cfC o.1 i else 0
  | .inr _ => 0

theorem ωC_m (o : OrbC) (x i : Fin 4) (s : Bool) : ωC o (mC x i s) = if s = o.2 then (Real.sqrt 2)⁻¹ * cfC o.1 i else 0 := rfl
theorem ωC_p (o : OrbC) (x : Fin 4) : ωC o (pC x) = 0 := rfl
theorem ωC_p' (o : OrbC) (x : Fin 4) : ωC o (pC' x) = 0 := rfl

theorem orbC {M : Type} [Ring M] [Algebra ℝ M] (c : ModeC → M) (o : OrbC) : orb ωC c o = ∑ x : Fin 4, if o.1 then AC c x o.2 else EC c x o.2 := by
  unfold orb
  rw [sum_ModeC]
  refine sum_congr rfl fun x _ => ?_
  simp only [ωC_m, ωC_p, ωC_p', zero_smul, add_zero]
  have h1 : ∀ i : Fin 4, ∑ s : Bool, (if s = o.2 then (Real.sqrt 2)⁻¹ * cfC o.1 i else 0) • c (mC x i s) = ((Real.sqrt 2)⁻¹ * cfC o.1 i) • c (mC x i o.2) := fun i => by
    rw [Fintype.sum_eq_single o.2 (fun s hs => by rw [ite_eq_right hs, zero_smul]), ite_eq_left rfl]
  simp only [h1, Fin.sum_univ_four]
  unfold AC EC cfC
  cases o.1
  · simp; module
  · simp; module

theorem hop_sumC {M : Type} [Ring M] (f g f' g' : Bool → Fin 4 → Bool → M) :
    ∑ o : OrbC, ((∑ x, f o.1 x o.2) * (∑ y, g o.1 y o.2) + (∑ y, f' o.1 y o.2) * (∑ x, g' o.1 x o.2))
      = ∑ x, ∑ y, ∑ s, (f true x s * g true y s + f false x s * g false y s + (f' true y s * g' true x s + f' false y s * g' false x s)) := by
  have h0 : ∀ F : OrbC → M, ∑ o, F o = ∑ m : Bool, ∑ s : Bool, F (m, s) := fun F => Fintype.sum_prod_type F
  rw [h0]
  have h1 : ∀ m : Bool, ∑ s, ((∑ x, f m x s) * (∑ y, g m y s) + (∑ y, f' m y s) * (∑ x, g' m x s)) = ∑ x, ∑ y, ∑ s, (f m x s * g m y s + f' m y s * g' m x s) := by
    intro m
    simp only [sum_mul_sum, sum_add_distrib]
    congr 1
    · rw [sum_comm]; exact sum_congr rfl fun x _ => sum_comm
    · have h : ∑ s, ∑ y, ∑ x, f' m y s * g' m x s = ∑ s, ∑ x, ∑ y, f' m y s * g' m x s := sum_congr rfl fun s _ => sum_comm
      rw [h, sum_comm]; exact sum_congr rfl fun x _ => sum_comm
  refine (sum_congr rfl fun m _ => h1 m).trans ?_
  rw [Fintype.sum_bool]
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun s _ => by abel

/-- The Hamiltonian of the paper is of the form `Hlit`. -/
theorem HC_eq (U V tp lam : ℝ) : HC n U V tp lam = Hlit (κC U V tp) ωC (fun _ => lam) := by
  unfold HC Hlit
  have e1 : ∀ B : Blk n, (evB (cc B) (cs B) (κC U V tp) : FM n ModeC) = ∑ x : Fin 4, hC (cc B) (cs B) U V tp x := fun B => by
    unfold κC; rw [map_sum]; exact sum_congr rfl fun x _ => evB_kC _ _ _ _ _ _
  simp only [e1]
  congr 1
  rw [smul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [smul_comm]
  congr 1
  rw [← smul_sum]
  congr 1
  simp only [orbC]
  exact (hop_sumC (fun m x s => if m then AC (cs b.1) x s else EC (cs b.1) x s) (fun m y s => if m then AC (cc (shift b.1 b.2)) y s else EC (cc (shift b.1 b.2)) y s)
    (fun m y s => if m then AC (cs (shift b.1 b.2)) y s else EC (cs (shift b.1 b.2)) y s) (fun m x s => if m then AC (cc b.1) x s else EC (cc b.1) x s)).symm

/-! ## The renaming `c₁ → -c₃`, `c₃ → -c₁`, `d_{p'} → -d_{p'}` -/

def πC : ModeC ≃ ModeC := Equiv.prodCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.prodCongr (Equiv.neg (Fin 4)) (Equiv.refl Bool)) (Equiv.refl Bool))
def εC (a : ModeC) : ℝ := match a.2 with
  | .inl (i, _) => if i = 1 ∨ i = 3 then -1 else 1
  | .inr b => if b then 1 else -1

theorem πC_m (x i : Fin 4) (s : Bool) : πC (mC x i s) = mC x (-i) s := rfl
theorem πC_p (x : Fin 4) : πC (pC x) = pC x := rfl
theorem πC_p' (x : Fin 4) : πC (pC' x) = pC' x := rfl
theorem εC_m (x i : Fin 4) (s : Bool) : εC (mC x i s) = if i = 1 ∨ i = 3 then -1 else 1 := rfl
theorem εC_p (x : Fin 4) : εC (pC x) = 1 := rfl
theorem εC_p' (x : Fin 4) : εC (pC' x) = -1 := rfl
theorem εC_sq (a : ModeC) : εC a * εC a = 1 := by
  obtain ⟨x, ⟨i, s⟩ | b⟩ := a
  · show (if i = 1 ∨ i = 3 then (-1 : ℝ) else 1) * (if i = 1 ∨ i = 3 then (-1 : ℝ) else 1) = 1
    split_ifs <;> norm_num
  · cases b
    · show (-1 : ℝ) * -1 = 1; norm_num
    · show (1 : ℝ) * 1 = 1; norm_num

theorem εC_edge (x i : Fin 4) (s : Bool) : εC (mC x i s) * εC (mC x (i + 1) s) = -1 := by
  rw [εC_m, εC_m]
  have h : ∀ i : Fin 4, (i = 1 ∨ i = 3) ↔ ¬ (i + 1 = 1 ∨ i + 1 = 3) := by decide
  by_cases h1 : i = 1 ∨ i = 3
  · rw [ite_eq_left h1, ite_eq_right ((h i).1 h1)]; norm_num
  · rw [ite_eq_right h1, ite_eq_left (by by_contra h2; exact h1 ((h i).2 h2))]; norm_num

theorem mC_ne (x : Fin 4) {i j : Fin 4} (h : i ≠ j) (s : Bool) : mC x i s ≠ mC x j s := fun h' => by
  have := Sum.inl.inj (Prod.mk.inj h').2
  exact h (Prod.mk.inj this).1
theorem pC_ne (x y : Fin 4) : pC x ≠ pC' y := fun h' => by
  have := Sum.inr.inj (Prod.mk.inj h').2
  exact absurd this (by decide)

theorem selfDual_kC (U V tp : ℝ) (x : Fin 4) : SelfDual (sperm πC εC) (fun _ => 1) (kC U V tp x) := by
  intro 𝓡 _ _ c d hc
  rw [evB_kC]
  unfold kC hC NC
  have hn1 := dual_n πC εC hc εC_sq
  have hh : ∀ i s, evB (ren (sperm πC εC) c) (ren (sperm πC εC) d) (bet (fun _ => 1) (EE (mC x i s) (mC x (i + 1) s) + EE (mC x (i + 1) s) (mC x i s)))
      = d (mC x (-(i + 1) + 1) s) * c (mC x (-(i + 1)) s) + d (mC x (-(i + 1)) s) * c (mC x (-(i + 1) + 1) s) := fun i s => by
    have h1 : i ≠ i + 1 := by revert i; decide
    have h2 : -(i + 1) + 1 = -i := by revert i; decide
    rw [dual_hop πC εC hc (mC_ne x h1 s), εC_edge, πC_m, πC_m, h2, neg_smul, one_smul, neg_neg]
  have hp : evB (ren (sperm πC εC) c) (ren (sperm πC εC) d) (bet (fun _ => 1) (EE (pC x) (pC' x) + EE (pC' x) (pC x)))
      = d (pC x) * c (pC' x) + d (pC' x) * c (pC x) := by
    rw [dual_hop πC εC hc (pC_ne x x), εC_p, εC_p', πC_p, πC_p', one_mul, neg_smul, one_smul, neg_neg]
  have hh' : ∑ i : Fin 4, ∑ s : Bool, (d (mC x (-(i + 1) + 1) s) * c (mC x (-(i + 1)) s) + d (mC x (-(i + 1)) s) * c (mC x (-(i + 1) + 1) s))
      = ∑ i : Fin 4, ∑ s : Bool, (d (mC x i s) * c (mC x (i + 1) s) + d (mC x (i + 1) s) * c (mC x i s)) := by
    refine Fintype.sum_equiv ((Equiv.addRight (1 : Fin 4)).trans (Equiv.neg (Fin 4))) _ _ fun i => ?_
    exact sum_congr rfl fun s _ => add_comm _ _
  have hN : ∑ i : Fin 4, ∑ s : Bool, (1 - d (mC x (-i) s) * c (mC x (-i) s)) = (8 : ℝ) • (1 : 𝓡) - ∑ i : Fin 4, ∑ s : Bool, d (mC x i s) * c (mC x i s) := by
    have h1 : ∑ i : Fin 4, ∑ s : Bool, (1 - d (mC x (-i) s) * c (mC x (-i) s)) = ∑ i : Fin 4, ∑ s : Bool, (1 - d (mC x i s) * c (mC x i s)) :=
      Fintype.sum_equiv (Equiv.neg (Fin 4)) _ _ fun i => rfl
    rw [h1]; simp only [sum_sub_distrib]
    congr 1
    simp only [Fin.sum_univ_four, Fintype.sum_bool]; module
  have hU : ∑ i : Fin 4, (1 - d (mC x (-i) true) * c (mC x (-i) true)) * (1 - d (mC x (-i) false) * c (mC x (-i) false))
      = (4 : ℝ) • (1 : 𝓡) - ∑ i : Fin 4, ∑ s : Bool, d (mC x i s) * c (mC x i s)
        + ∑ i : Fin 4, d (mC x i true) * c (mC x i true) * (d (mC x i false) * c (mC x i false)) := by
    have h1 : ∑ i : Fin 4, (1 - d (mC x (-i) true) * c (mC x (-i) true)) * (1 - d (mC x (-i) false) * c (mC x (-i) false))
        = ∑ i : Fin 4, (1 - d (mC x i true) * c (mC x i true)) * (1 - d (mC x i false) * c (mC x i false)) :=
      Fintype.sum_equiv (Equiv.neg (Fin 4)) _ _ fun i => rfl
    rw [h1]
    simp only [Fin.sum_univ_four, Fintype.sum_bool, sub_mul, mul_sub, one_mul, mul_one]; module
  let F : Bil ModeC →ₐ[ℝ] 𝓡 := (evB (ren (sperm πC εC) c) (ren (sperm πC εC) d)).comp (bet fun _ => 1)
  have a1 : F (∑ i : Fin 4, ∑ s : Bool, (EE (mC x i s) (mC x (i + 1) s) + EE (mC x (i + 1) s) (mC x i s)))
      = ∑ i : Fin 4, ∑ s : Bool, (d (mC x i s) * c (mC x (i + 1) s) + d (mC x (i + 1) s) * c (mC x i s)) := by
    rw [map_sum]
    exact (sum_congr rfl fun i _ => (map_sum F _ _).trans (sum_congr rfl fun s _ => hh i s)).trans hh'
  have a2 : F (∑ i : Fin 4, EE (mC x i true) (mC x i true) * EE (mC x i false) (mC x i false))
      = (4 : ℝ) • (1 : 𝓡) - ∑ i : Fin 4, ∑ s : Bool, d (mC x i s) * c (mC x i s)
        + ∑ i : Fin 4, d (mC x i true) * c (mC x i true) * (d (mC x i false) * c (mC x i false)) := by
    rw [map_sum]
    exact (sum_congr rfl fun i _ => (map_mul F _ _).trans (congrArg₂ (· * ·) (hn1 _) (hn1 _))).trans hU
  have a3 : F (∑ i : Fin 4, ∑ s : Bool, EE (mC x i s) (mC x i s)) = (8 : ℝ) • (1 : 𝓡) - ∑ i : Fin 4, ∑ s : Bool, d (mC x i s) * c (mC x i s) := by
    rw [map_sum]
    exact (sum_congr rfl fun i _ => (map_sum F _ _).trans (sum_congr rfl fun s _ => hn1 _)).trans hN
  have a4 : F (EE (pC x) (pC x)) = 1 - d (pC x) * c (pC x) := hn1 _
  have a5 : F (EE (pC x) (pC' x) + EE (pC' x) (pC x)) = d (pC x) * c (pC' x) + d (pC' x) * c (pC x) := hp
  show F _ = _
  rw [map_sub, map_sub, map_add, map_add, map_neg, a1, map_smul, a2, map_smul, map_mul, a4, map_sub, a3, map_smul, map_one, map_smul, a3, map_smul, a5]
  generalize ∑ i : Fin 4, ∑ s : Bool, (d (mC x i s) * c (mC x (i + 1) s) + d (mC x (i + 1) s) * c (mC x i s)) = S1
  generalize ∑ i : Fin 4, d (mC x i true) * c (mC x i true) * (d (mC x i false) * c (mC x i false)) = S2
  generalize ∑ i : Fin 4, ∑ s : Bool, d (mC x i s) * c (mC x i s) = S3
  generalize d (pC x) * c (pC x) = S4
  simp only [sub_mul, mul_sub, one_mul, mul_one, mul_smul_comm]
  module

theorem selfDual_C (U V tp : ℝ) : SelfDual (sperm πC εC) (fun _ => 1) (κC U V tp) := SelfDual.sum _ _ fun x _ => selfDual_kC U V tp x

theorem symm_C (U V tp : ℝ) : SymP (κC U V tp) := by
  unfold κC kC
  refine SymP.sum _ _ fun x _ => (((((SymP.sum _ _ fun i _ => SymP.sum _ _ fun s _ => SymP.hop _ _).neg).add
    ((SymP.sum _ _ fun i _ => (SymP.nn _).mul (SymP.nn _) (ComP.nn _ _)).smul _)).add (((SymP.nn _).mul
      ((SymP.sum _ _ fun i _ => SymP.sum _ _ fun s _ => SymP.nn _).sub (SymP.one.smul _))
      ((ComP.sum _ _ fun i _ => ComP.sum _ _ fun s _ => ComP.nn _ _).sub (ComP.one.smul _))).smul _)).sub
    ((SymP.sum _ _ fun i _ => SymP.sum _ _ fun s _ => SymP.nn _).smul _)).sub ((SymP.hop _ _).smul _)

theorem com_C {X : Bil ModeC} (h1 : ∀ x i j s, ComP X (EE (mC x i s) (mC x j s))) (h2 : ∀ x, ComP X (EE (pC x) (pC x))) (h3 : ∀ x, ComP X (EE (pC x) (pC' x)))
    (h4 : ∀ x, ComP X (EE (pC' x) (pC x))) (U V tp : ℝ) : ComP X (κC U V tp) := by
  unfold κC kC
  refine ComP.sum _ _ fun x _ => (((((ComP.sum _ _ fun i _ => ComP.sum _ _ fun s _ => (h1 _ _ _ _).add (h1 _ _ _ _)).neg).add
    ((ComP.sum _ _ fun i _ => (h1 _ _ _ _).mul (h1 _ _ _ _)).smul _)).add (((h2 _).mul
      ((ComP.sum _ _ fun i _ => ComP.sum _ _ fun s _ => h1 _ _ _ _).sub (ComP.one.smul _))).smul _)).sub
    ((ComP.sum _ _ fun i _ => ComP.sum _ _ fun s _ => h1 _ _ _ _).smul _)).sub (((h3 _).add (h4 _)).smul _)

theorem good_C (U V tp : ℝ) : Good (κC U V tp) qC ωC := by
  refine Good.of_glue (symm_C U V tp) (com_C (fun _ _ _ _ => ComP.NN_EE _ _) (fun _ => ComP.NN_EE _ _) (fun _ => ComP.NN_EE _ _) (fun _ => ComP.NN_EE _ _) U V tp)
    (fun y => ?_) (fun o x => ⟨rfl, rfl⟩)
  have m1 : ∀ x i s z, mC x i s ≠ pC z := fun x i s z h => by have := (Prod.mk.inj h).2; exact absurd this (by simp)
  have m2 : ∀ x i s z, mC x i s ≠ pC' z := fun x i s z h => by have := (Prod.mk.inj h).2; exact absurd this (by simp)
  have q1 : ∀ x z, pC x = pC z ↔ x = z := fun x z => ⟨fun h => (Prod.mk.inj h).1, fun h => by rw [h]⟩
  have q2 : ∀ x z, pC' x = pC' z ↔ x = z := fun x z => ⟨fun h => (Prod.mk.inj h).1, fun h => by rw [h]⟩
  have q3 : ∀ x z, pC' x ≠ pC z := fun x z => (pC_ne z x).symm
  refine com_C (fun x i j s => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) U V tp
  · exact ComP.pair_EE (pC_ne y y) _ _ (by simp [m1, m2])
  · exact ComP.pair_EE (pC_ne y y) _ _ Iff.rfl
  · exact ComP.pair_EE (pC_ne y y) _ _ (by simp [q1, q2, q3, pC_ne])
  · exact ComP.pair_EE (pC_ne y y) _ _ (by simp [q1, q2, q3, pC_ne])

theorem orth_C (o : OrbC) (b : ModeC) : ∑ a, ωC o a * 1 * sperm πC εC a b = ωC o b := by
  have h : ∀ a, ωC o a * 1 * sperm πC εC a b = if πC a = b then ωC o b else 0 := fun a => by
    unfold sperm
    split_ifs with h
    · rw [← h, mul_one]
      obtain ⟨x, ⟨i, s⟩ | g⟩ := a
      · show ωC o (mC x i s) * εC (mC x i s) = ωC o (mC x (-i) s)
        rw [ωC_m, ωC_m, εC_m]
        by_cases hs : s = o.2
        · rw [ite_eq_left hs, ite_eq_left hs, mul_assoc]; congr 1
          unfold cfC
          cases o.1 <;> fin_cases i <;> simp <;> decide
        · rw [ite_eq_right hs, ite_eq_right hs, zero_mul]
      · show (0 : ℝ) * _ = 0
        exact zero_mul _
    · simp
  simp only [h]
  rw [Fintype.sum_eq_single (πC.symm b) (fun a ha => ite_eq_right fun h' => ha (by rw [← h', Equiv.symm_apply_apply]))]
  simp

/-- Half of all modes is `20` electrons per block: `16` mobile and `4` localised ones. -/
theorem half_C : Fintype.card (Blk n × ModeC) / 2 = 20 * Fintype.card (Blk n) := by
  have : Fintype.card ModeC = 40 := rfl
  rw [Fintype.card_prod, this]; omega

section Results
variable [NeZero d] (U V tp : ℝ) {lam : ℝ} (hl : 0 ≤ lam)
include hl

/-- **The d-wave model, positive temperature**, on the states with one localised electron on each plaquette (`half = false`: all numbers of mobile electrons;
`half = true`: exactly `16 L³`). -/
theorem GD_C (half : Bool) {β : ℝ} (hβ : 0 < β) {w : OrbC ×ₗ Bool → OrbC ×ₗ Bool → ℝ → ℝ → ℝ} (hw : Weight β w) (h : Bnd n → ℝ) :
    0 < trace (Qlit (n := n) qC half * NormedSpace.exp (-β • HC n U V tp lam)) ∧
    TKm epsB (fun _ => lam) (ψlit ωC) (fun X => (trace (Qlit (n := n) qC half * NormedSpace.exp (-β • HC n U V tp lam)))⁻¹
        * trace (Qlit (n := n) qC half * X)) (HC n U V tp lam) β w h
      ≤ (1 / 2 : ℝ) * wnm (fun _ : OrbC ×ₗ Bool => lam) β w * ∑ b, h b ^ 2 := by
  rw [HC_eq]
  have hne : (Clit qC : FM n ModeC) ≠ 0 := Clit_glue_ne pC_ne
  have hq : SelfDual (sperm πC εC) (fun _ => 1) qC := selfDual_glue εC_sq πC_p πC_p'
  exact ⟨Z_pos (sperm_orth πC εC_sq) (fun _ => by norm_num) (selfDual_C U V tp) hq orth_C (fun _ => hl) (good_C U V tp) hne half hβ,
    GD_textbook (sperm_orth πC εC_sq) (fun _ => by norm_num) (selfDual_C U V tp) hq orth_C (fun _ => hl) (good_C U V tp) hne half hβ hw h⟩

/-- **The d-wave model, ground states with `16 L³` mobile electrons.**  `C = Clit qC` is the projection onto one localised electron on each plaquette; `20 L³` electrons in all.
`E0` is the lowest eigenvalue on ALL states with the constraint, so `E(N') ≥ E(16 L³)` for every `N'`. -/
theorem ground_C : ∃ (E0 : ℝ) (P0 : FM n ModeC), P0.IsSymm ∧ P0 * P0 = P0 ∧ 0 < trace P0 ∧
    (∀ v, P0 *ᵥ v = v ↔ (Clit qC : FM n ModeC) *ᵥ v = v ∧ (∀ ξ, ξ.card ≠ 20 * Fintype.card (Blk n) → v ξ = 0) ∧ HC n U V tp lam *ᵥ v = E0 • v) ∧
    (∀ v, (Clit qC : FM n ModeC) *ᵥ v = v → E0 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (HC n U V tp lam *ᵥ v)) ∧
    ∀ τ : ℝ, 0 < τ → ∀ w : OrbC ×ₗ Bool → OrbC ×ₗ Bool → ℝ → ℝ → ℝ, Weight τ w → ∀ h : Bnd n → ℝ,
      TKm epsB (fun _ => lam) (ψlit ωC) (fun X => (trace P0)⁻¹ * trace (P0 * X)) (HC n U V tp lam - E0 • 1) τ w h
        ≤ (1 / 2 : ℝ) * wnm (fun _ : OrbC ×ₗ Bool => lam) τ w * ∑ b, h b ^ 2 := by
  have hne : (Clit qC : FM n ModeC) ≠ 0 := Clit_glue_ne pC_ne
  have hq : SelfDual (sperm πC εC) (fun _ => 1) qC := selfDual_glue εC_sq πC_p πC_p'
  have h := GD_ground (n := n) (sperm_orth πC εC_sq) (fun _ => by norm_num) (selfDual_C U V tp) hq orth_C (fun _ => hl) (good_C U V tp) hne
  rw [← HC_eq, half_C] at h
  exact h

end Results

end PG
