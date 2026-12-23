import PGModelA
import PGGlue

/-!
# Model B: repulsive interactions and one localised electron on every site of `ℤ³[K₅]`

Paper explicit-pair-order, Section 1, model B: `H_B = 𝖳 + ∑ k_{Bx}`, `k = V n_p N + U n↑ n↓ - V n_p - (V+U)/2 N - t_p τ^x + const`, `𝖳` as in model A.
-/

open GD Matrix Finset

noncomputable section

namespace PG

/-! ## A constraint whose units are permuted by the renaming -/

theorem selfDual_glue_perm {A : Type} [Fintype A] [LinearOrder A] {k : ℕ} {p p' : Fin k → A} {π : A ≃ A} {ε : A → ℝ} (hε : ∀ a, ε a * ε a = 1)
    (ρ : Fin k ≃ Fin k) (h1 : ∀ x, π (p x) = p (ρ x)) (h2 : ∀ x, π (p' x) = p' (ρ x)) : SelfDual (sperm π ε) (fun _ => 1) (glue p p') := by
  intro 𝓡 _ _ c d hc
  let G : Fin k → 𝓡 := fun x => evB c d (one1 (p x) (p' x))
  have e1 : ∀ x, evB (ren (sperm π ε) c) (ren (sperm π ε) d) (bet (fun _ => 1) (one1 (p x) (p' x))) = G (ρ x) := fun x => by
    show _ = evB c d (one1 (p (ρ x)) (p' (ρ x)))
    unfold one1
    simp only [map_mul, map_sub, map_add, map_one, dual_n π ε hc hε, evB_EE, h1, h2]
    have : 1 - d (p (ρ x)) * c (p (ρ x)) + (1 - d (p' (ρ x)) * c (p' (ρ x))) - 1 = -(d (p (ρ x)) * c (p (ρ x)) + d (p' (ρ x)) * c (p' (ρ x)) - 1) := by abel
    rw [this, neg_mul_neg]
  have hcomm : ∀ x y, Commute (G x) (G y) := fun x y => one1_comm _ _ _ _ 𝓡 c d hc
  unfold glue
  rw [map_list_prod, map_list_prod, map_list_prod, List.map_map, List.map_map, List.map_map]
  have l1 : (List.finRange k).map ((⇑(evB (ren (sperm π ε) c) (ren (sperm π ε) d)) ∘ ⇑(bet fun _ => 1)) ∘ fun x => one1 (p x) (p' x))
      = ((List.finRange k).map ρ).map G := by
    rw [List.map_map]; exact List.map_congr_left fun x _ => e1 x
  have l2 : (List.finRange k).map (⇑(evB c d) ∘ fun x => one1 (p x) (p' x)) = (List.finRange k).map G := rfl
  have nd : ((List.finRange k).map ρ).Nodup := (List.nodup_finRange k).map ρ.injective
  have perm : ((List.finRange k).map ρ).Perm (List.finRange k) := by
    refine (List.perm_ext_iff_of_nodup nd (List.nodup_finRange k)).2 fun y => ?_
    simp only [List.mem_finRange, iff_true]
    exact List.mem_map.2 ⟨ρ.symm y, List.mem_finRange _, by simp⟩
  rw [l1, l2]
  refine (perm.map G).prod_eq' ?_
  rw [List.pairwise_map]
  exact nd.imp fun _ => hcomm _ _

/-! ## The model -/

/-- Modes of a block: site `x ∈ ℤ₅` with spin, or a place of its localised electron (`true` = `p`, `false` = `p'`). -/
def ModeB : Type := Fin 5 × (Bool ⊕ Bool)
instance : Fintype ModeB := inferInstanceAs (Fintype (Fin 5 × (Bool ⊕ Bool)))
instance : LinearOrder ModeB := LinearOrder.lift' (Fintype.equivFin ModeB) (Fintype.equivFin ModeB).injective

def mB (x : Fin 5) (s : Bool) : ModeB := (x, .inl s)
def pB (x : Fin 5) : ModeB := (x, .inr true)
def pB' (x : Fin 5) : ModeB := (x, .inr false)

theorem sum_ModeB {M : Type} [AddCommMonoid M] (f : ModeB → M) : ∑ a, f a = ∑ x : Fin 5, ((∑ s : Bool, f (mB x s)) + (f (pB x) + f (pB' x))) := by
  refine (Fintype.sum_prod_type f).trans (sum_congr rfl fun x _ => ?_)
  rw [Fintype.sum_sum_type]; congr 1; rw [Fintype.sum_bool]; rfl

/-- **`k` as in the paper**, `d = c*`: `V n_p N + U n↑ n↓ - V n_p - (V+U)/2 N - t_p (d_p* d_{p'} + d_{p'}* d_p) + const`. -/
def hB {𝓡 : Type} [Ring 𝓡] [Algebra ℝ 𝓡] (c d : ModeB → 𝓡) (V U tp C0 : ℝ) (x : Fin 5) : 𝓡 :=
  V • (d (pB x) * c (pB x) * (d (mB x true) * c (mB x true) + d (mB x false) * c (mB x false)))
  + U • (d (mB x true) * c (mB x true) * (d (mB x false) * c (mB x false)))
  - V • (d (pB x) * c (pB x))
  - ((V + U) / 2) • (d (mB x true) * c (mB x true) + d (mB x false) * c (mB x false))
  - tp • (d (pB x) * c (pB' x) + d (pB' x) * c (pB x))
  + C0 • 1

variable {d : ℕ} {n : Fin d → ℕ} [hn : ∀ μ, NeZero (n μ)]

/-- **`H_B` as in the paper**: the hopping `𝖳` of model A for the mobile electrons and `∑_{B,x} k_{Bx}`. -/
def HB (n : Fin d → ℕ) [∀ μ, NeZero (n μ)] (t lam V U tp C0 : ℝ) : FM n ModeB :=
  - t • ∑ B : Blk n, ∑ x : Fin 5, ∑ y : Fin 5, (if x < y then pent x y else 0) •
      ∑ s : Bool, (cs B (mB x s) * cc B (mB y s) + cs B (mB y s) * cc B (mB x s))
  - lam • ∑ b : Bnd n, sT b • ∑ x : Fin 5, ∑ y : Fin 5, ∑ s : Bool,
      (cs b.1 (mB x s) * cc (shift b.1 b.2) (mB y s) + cs (shift b.1 b.2) (mB y s) * cc b.1 (mB x s))
  + ∑ B : Blk n, ∑ x : Fin 5, hB (cc B) (cs B) V U tp C0 x

def hopB (x y : Fin 5) : Bil ModeB := ∑ s : Bool, (EE (mB x s) (mB y s) + EE (mB y s) (mB x s))
def kB (V U tp C0 : ℝ) (x : Fin 5) : Bil ModeB :=
  V • (EE (pB x) (pB x) * (EE (mB x true) (mB x true) + EE (mB x false) (mB x false)))
  + U • (EE (mB x true) (mB x true) * EE (mB x false) (mB x false))
  - V • EE (pB x) (pB x)
  - ((V + U) / 2) • (EE (mB x true) (mB x true) + EE (mB x false) (mB x false))
  - tp • (EE (pB x) (pB' x) + EE (pB' x) (pB x))
  + C0 • 1

/-- The operator of one block. -/
def κB (t V U tp C0 : ℝ) : Bil ModeB := - t • ∑ x : Fin 5, ∑ y : Fin 5, (if x < y then pent x y else 0) • hopB x y + ∑ x : Fin 5, kB V U tp C0 x
/-- Exactly one localised electron on every site. -/
def qB : Bil ModeB := glue pB pB'

def ωB (s : Bool) (a : ModeB) : ℝ := match a.2 with
  | .inl s' => if s' = s then 1 else 0
  | .inr _ => 0

theorem orbB {M : Type} [Ring M] [Algebra ℝ M] (c : ModeB → M) (s : Bool) : orb ωB c s = ∑ x : Fin 5, c (mB x s) := by
  unfold orb
  rw [sum_ModeB]
  refine sum_congr rfl fun x _ => ?_
  have h1 : ∀ s', ωB s (mB x s') = if s' = s then 1 else 0 := fun _ => rfl
  have h2 : ωB s (pB x) = 0 := rfl
  have h3 : ωB s (pB' x) = 0 := rfl
  simp only [h1, h2, h3, zero_smul, add_zero]
  rw [Fintype.sum_eq_single s (fun s' hs => by rw [ite_eq_right hs, zero_smul]), ite_eq_left rfl, one_smul]

theorem evB_kB {𝓡 : Type} [Ring 𝓡] [Algebra ℝ 𝓡] (c d : ModeB → 𝓡) (V U tp C0 : ℝ) (x : Fin 5) : evB c d (kB V U tp C0 x) = hB c d V U tp C0 x := by
  unfold kB hB
  simp only [map_sub, map_add, map_smul, map_mul, map_one, evB_EE]

/-- The Hamiltonian of the paper is of the form `Hlit`. -/
theorem HB_eq (t lam V U tp C0 : ℝ) : HB n t lam V U tp C0 = Hlit (κB t V U tp C0) ωB (fun _ => lam) := by
  unfold HB Hlit
  have e1 : ∀ B : Blk n, (evB (cc B) (cs B) (κB t V U tp C0) : FM n ModeB) = - t • ∑ x : Fin 5, ∑ y : Fin 5, (if x < y then pent x y else 0) •
      ∑ s : Bool, (cs B (mB x s) * cc B (mB y s) + cs B (mB y s) * cc B (mB x s)) + ∑ x : Fin 5, hB (cc B) (cs B) V U tp C0 x := fun B => by
    unfold κB hopB
    rw [map_add, map_smul]
    congr 1
    · simp only [map_smul, map_sum, map_add, evB_EE]
    · rw [map_sum]; exact sum_congr rfl fun x _ => evB_kB _ _ _ _ _ _ _
  have e2 : ∀ b : Bnd n, (∑ s : Bool, lam • (orb ωB (cs b.1) s * orb ωB (cc (shift b.1 b.2)) s + orb ωB (cs (shift b.1 b.2)) s * orb ωB (cc b.1) s) : FM n ModeB)
      = lam • ∑ x : Fin 5, ∑ y : Fin 5, ∑ s : Bool,
      (cs b.1 (mB x s) * cc (shift b.1 b.2) (mB y s) + cs (shift b.1 b.2) (mB y s) * cc b.1 (mB x s)) := fun b => by
    rw [← smul_sum]
    simp only [orbB]
    rw [hop_sum (fun x s => cs b.1 (mB x s)) (fun y s => cc (shift b.1 b.2) (mB y s)) (fun y s => cs (shift b.1 b.2) (mB y s)) (fun x s => cc b.1 (mB x s))]
  simp only [e1, e2, sum_add_distrib, ← smul_sum]
  have e3 : ∀ F : Bnd n → FM n ModeB, ∑ b, sT b • lam • F b = lam • ∑ b, sT b • F b := fun F => by
    rw [smul_sum]; exact sum_congr rfl fun b _ => smul_comm _ _ _
  rw [e3]; abel

/-- The renaming `x ↦ 2x`, with the sign `-1` on `d_{p'}` (this reverses `τ^x`). -/
def πB : ModeB ≃ ModeB := Equiv.prodCongr dbl (Equiv.refl _)
def εB (a : ModeB) : ℝ := match a.2 with
  | .inl _ => 1
  | .inr b => if b then 1 else -1

theorem πB_m (x : Fin 5) (s : Bool) : πB (mB x s) = mB (dbl x) s := rfl
theorem πB_p (x : Fin 5) : πB (pB x) = pB (dbl x) := rfl
theorem πB_p' (x : Fin 5) : πB (pB' x) = pB' (dbl x) := rfl
theorem εB_m (x : Fin 5) (s : Bool) : εB (mB x s) = 1 := rfl
theorem εB_p (x : Fin 5) : εB (pB x) = 1 := rfl
theorem εB_p' (x : Fin 5) : εB (pB' x) = -1 := rfl
theorem εB_sq (a : ModeB) : εB a * εB a = 1 := by
  obtain ⟨x, s | b⟩ := a
  · show (1 : ℝ) * 1 = 1; norm_num
  · cases b
    · show (-1 : ℝ) * -1 = 1; norm_num
    · show (1 : ℝ) * 1 = 1; norm_num
theorem pB_ne (x y : Fin 5) : pB x ≠ pB' y := fun h' => absurd (Sum.inr.inj (Prod.mk.inj h').2) (by decide)

theorem selfDual_B (t V U tp C0 : ℝ) : SelfDual (sperm πB εB) (fun _ => 1) (κB t V U tp C0) := by
  unfold κB
  refine SelfDual.add (SelfDual.smul _ ?_) ?_
  · intro 𝓡 _ _ c d hc
    let H : Fin 5 → Fin 5 → 𝓡 := fun x y => ∑ s : Bool, (d (mB x s) * c (mB y s) + d (mB y s) * c (mB x s))
    have hH : ∀ x y, H x y = H y x := fun x y => sum_congr rfl fun s _ => add_comm _ _
    have e1 : ∀ x y, evB c d (hopB x y) = H x y := fun x y => by unfold hopB; simp only [map_sum, map_add, evB_EE]; rfl
    have e2 : ∀ x y, x ≠ y → evB (ren (sperm πB εB) c) (ren (sperm πB εB) d) (bet (fun _ => 1) (hopB x y)) = - H (dbl x) (dbl y) := by
      intro x y hxy
      unfold hopB
      rw [map_sum, map_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun s _ => ?_
      have hne : mB x s ≠ mB y s := fun h => hxy (Prod.mk.inj h).1
      rw [dual_hop πB εB hc hne, εB_m, εB_m, mul_one, one_smul, πB_m, πB_m]
    simp only [map_sum, map_smul, e1]
    have l1 : ∑ x, ∑ y, (if x < y then pent x y else 0) • evB (ren (sperm πB εB) c) (ren (sperm πB εB) d) (bet (fun _ => 1) (hopB x y))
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
    rw [← Equiv.sum_comp dbl (fun x => evB c d (kB V U tp C0 x))]
    refine sum_congr rfl fun x _ => ?_
    let F : Bil ModeB →ₐ[ℝ] 𝓡 := (evB (ren (sperm πB εB) c) (ren (sperm πB εB) d)).comp (bet fun _ => 1)
    have a1 : ∀ a, F (EE a a) = 1 - d (πB a) * c (πB a) := fun a => dual_n πB εB hc εB_sq a
    have a5 : F (EE (pB x) (pB' x) + EE (pB' x) (pB x)) = d (pB (dbl x)) * c (pB' (dbl x)) + d (pB' (dbl x)) * c (pB (dbl x)) := by
      refine (dual_hop πB εB hc (pB_ne x x)).trans ?_
      rw [εB_p, εB_p', πB_p, πB_p', one_mul, neg_smul, one_smul, neg_neg]
    rw [evB_kB]
    show F _ = _
    unfold kB hB
    rw [map_add, map_sub, map_sub, map_sub, map_add, map_smul, map_mul, map_add, a1, a1, a1, map_smul, map_mul, a1, a1, map_smul, a1, map_smul, map_add, a1, a1,
      map_smul, a5, map_smul, map_one, πB_m, πB_m, πB_p]
    generalize d (mB (dbl x) true) * c (mB (dbl x) true) = S1
    generalize d (mB (dbl x) false) * c (mB (dbl x) false) = S2
    generalize d (pB (dbl x)) * c (pB (dbl x)) = S3
    simp only [sub_mul, mul_sub, mul_add, add_mul, one_mul, mul_one]
    module

theorem symm_B (t V U tp C0 : ℝ) : SymP (κB t V U tp C0) := by
  unfold κB hopB kB
  exact ((SymP.sum _ _ fun x _ => SymP.sum _ _ fun y _ => (SymP.sum _ _ fun s _ => SymP.hop _ _).smul _).smul _).add
    (SymP.sum _ _ fun x _ => (((((((SymP.nn _).mul ((SymP.nn _).add (SymP.nn _)) ((ComP.nn _ _).add (ComP.nn _ _))).smul _).add
      (((SymP.nn _).mul (SymP.nn _) (ComP.nn _ _)).smul _)).sub ((SymP.nn _).smul _)).sub (((SymP.nn _).add (SymP.nn _)).smul _)).sub
      ((SymP.hop _ _).smul _)).add (SymP.one.smul _))

theorem com_B {X : Bil ModeB} (h1 : ∀ x y s, ComP X (EE (mB x s) (mB y s))) (h2 : ∀ x, ComP X (EE (pB x) (pB x))) (h3 : ∀ x, ComP X (EE (pB x) (pB' x)))
    (h4 : ∀ x, ComP X (EE (pB' x) (pB x))) (t V U tp C0 : ℝ) : ComP X (κB t V U tp C0) := by
  unfold κB hopB kB
  exact ((ComP.sum _ _ fun x _ => ComP.sum _ _ fun y _ => (ComP.sum _ _ fun s _ => (h1 _ _ _).add (h1 _ _ _)).smul _).smul _).add
    (ComP.sum _ _ fun x _ => (((((((h2 _).mul ((h1 _ _ _).add (h1 _ _ _))).smul _).add (((h1 _ _ _).mul (h1 _ _ _)).smul _)).sub ((h2 _).smul _)).sub
      (((h1 _ _ _).add (h1 _ _ _)).smul _)).sub (((h3 _).add (h4 _)).smul _)).add (ComP.one.smul _))

theorem good_B (t V U tp C0 : ℝ) : Good (κB t V U tp C0) qB ωB := by
  refine Good.of_glue (symm_B t V U tp C0) (com_B (fun _ _ _ => ComP.NN_EE _ _) (fun _ => ComP.NN_EE _ _) (fun _ => ComP.NN_EE _ _) (fun _ => ComP.NN_EE _ _) t V U tp C0)
    (fun y => ?_) (fun o x => ⟨rfl, rfl⟩)
  have m1 : ∀ x s z, mB x s ≠ pB z := fun x s z h => absurd (Prod.mk.inj h).2 (by simp)
  have m2 : ∀ x s z, mB x s ≠ pB' z := fun x s z h => absurd (Prod.mk.inj h).2 (by simp)
  have q1 : ∀ x z, pB x = pB z ↔ x = z := fun x z => ⟨fun h => (Prod.mk.inj h).1, fun h => by rw [h]⟩
  have q2 : ∀ x z, pB' x = pB' z ↔ x = z := fun x z => ⟨fun h => (Prod.mk.inj h).1, fun h => by rw [h]⟩
  have q3 : ∀ x z, pB' x ≠ pB z := fun x z => (pB_ne z x).symm
  refine com_B (fun x i s => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) t V U tp C0
  · exact ComP.pair_EE (pB_ne y y) _ _ (by simp [m1, m2])
  · exact ComP.pair_EE (pB_ne y y) _ _ Iff.rfl
  · exact ComP.pair_EE (pB_ne y y) _ _ (by simp [q1, q2, q3, pB_ne])
  · exact ComP.pair_EE (pB_ne y y) _ _ (by simp [q1, q2, q3, pB_ne])

theorem orth_B (s : Bool) (b : ModeB) : ∑ a, ωB s a * 1 * sperm πB εB a b = ωB s b := by
  have h : ∀ a, ωB s a * 1 * sperm πB εB a b = if πB a = b then ωB s b else 0 := fun a => by
    unfold sperm
    split_ifs with h
    · rw [← h, mul_one]
      obtain ⟨x, s' | g⟩ := a
      · exact mul_one _
      · exact zero_mul _
    · simp
  simp only [h]
  rw [Fintype.sum_eq_single (πB.symm b) (fun a ha => ite_eq_right fun h' => ha (by rw [← h', Equiv.symm_apply_apply]))]
  simp

/-- Half of all modes is `10` electrons per block: `5` mobile and `5` localised ones. -/
theorem half_B : Fintype.card (Blk n × ModeB) / 2 = 10 * Fintype.card (Blk n) := by
  have : Fintype.card ModeB = 20 := rfl
  rw [Fintype.card_prod, this]; omega

/-- The number of mobile electrons in the basis state `ξ`. -/
def mobB (ξ : Finset (Blk n ×ₗ ModeB)) : ℝ := ∑ B : Blk n, ∑ x : Fin 5, ∑ s : Bool, if toLex (B, mB x s) ∈ ξ then 1 else 0

theorem card_B {ξ : Finset (Blk n ×ₗ ModeB)} (h : ∀ B x, occ pB pB' ξ B x = 1) : (ξ.card : ℝ) = mobB ξ + 5 * Fintype.card (Blk n) := by
  have h1 : (ξ.card : ℝ) = ∑ y : Blk n ×ₗ ModeB, if y ∈ ξ then (1 : ℝ) else 0 := by simp
  rw [h1, ← Equiv.sum_comp (toLex : Blk n × ModeB ≃ Blk n ×ₗ ModeB), Fintype.sum_prod_type]
  unfold mobB
  simp only [sum_ModeB, sum_add_distrib]
  congr 1
  have h2 : ∀ B : Blk n, ∑ x : Fin 5, (if toLex (B, pB x) ∈ ξ then (1 : ℝ) else 0) + ∑ x : Fin 5, (if toLex (B, pB' x) ∈ ξ then (1 : ℝ) else 0) = 5 := fun B => by
    rw [← sum_add_distrib]
    have : ∀ x : Fin 5, ((if toLex (B, pB x) ∈ ξ then (1 : ℝ) else 0) + if toLex (B, pB' x) ∈ ξ then (1 : ℝ) else 0) = 1 := fun x => h B x
    simp [this]
  rw [← sum_add_distrib]
  simp only [h2]
  simp [mul_comm]

/-- On states with the constraint, `10 L³` electrons in all is the same as `5 L³` mobile electrons. -/
theorem sector_B {v : Finset (Blk n ×ₗ ModeB) → ℝ} (hv : (Clit qB : FM n ModeB) *ᵥ v = v) :
    (∀ ξ, ξ.card ≠ 10 * Fintype.card (Blk n) → v ξ = 0) ↔ ∀ ξ, v ξ ≠ 0 → mobB ξ = 5 * Fintype.card (Blk n) := by
  constructor
  · intro h ξ hξ
    have h1 := card_B (Clit_glue_support hv hξ)
    have h2 : ξ.card = 10 * Fintype.card (Blk n) := by by_contra h3; exact hξ (h ξ h3)
    rw [h2] at h1; push_cast at h1; linarith
  · intro h ξ hξ
    by_contra h0
    have h1 := card_B (Clit_glue_support hv h0)
    rw [h ξ h0] at h1
    exact hξ (by have : (ξ.card : ℝ) = ((10 * Fintype.card (Blk n) : ℕ) : ℝ) := by rw [h1]; push_cast; ring
                 exact_mod_cast this)

section Results
variable [NeZero d] (t V U tp C0 : ℝ) {lam : ℝ} (hl : 0 ≤ lam)
include hl

/-- **Model B, positive temperature**, one localised electron on every site (`half = false`: all numbers of mobile electrons; `half = true`: exactly `5 L³`). -/
theorem GD_B (half : Bool) {β : ℝ} (hβ : 0 < β) {w : Bool ×ₗ Bool → Bool ×ₗ Bool → ℝ → ℝ → ℝ} (hw : Weight β w) (h : Bnd n → ℝ) :
    0 < trace (Qlit (n := n) qB half * NormedSpace.exp (-β • HB n t lam V U tp C0)) ∧
    TKm epsB (fun _ => lam) (ψlit ωB) (fun X => (trace (Qlit (n := n) qB half * NormedSpace.exp (-β • HB n t lam V U tp C0)))⁻¹
        * trace (Qlit (n := n) qB half * X)) (HB n t lam V U tp C0) β w h
      ≤ (1 / 2 : ℝ) * wnm (fun _ : Bool ×ₗ Bool => lam) β w * ∑ b, h b ^ 2 := by
  rw [HB_eq]
  have hne : (Clit qB : FM n ModeB) ≠ 0 := Clit_glue_ne pB_ne
  have hq : SelfDual (sperm πB εB) (fun _ => 1) qB := selfDual_glue_perm εB_sq dbl πB_p πB_p'
  exact ⟨Z_pos (sperm_orth πB εB_sq) (fun _ => by norm_num) (selfDual_B t V U tp C0) hq orth_B (fun _ => hl) (good_B t V U tp C0) hne half hβ,
    GD_textbook (sperm_orth πB εB_sq) (fun _ => by norm_num) (selfDual_B t V U tp C0) hq orth_B (fun _ => hl) (good_B t V U tp C0) hne half hβ hw h⟩

/-- **Model B, ground states with exactly `5 L³` mobile electrons and one localised electron on every site.** -/
theorem ground_B : ∃ (E0 : ℝ) (P0 : FM n ModeB), P0.IsSymm ∧ P0 * P0 = P0 ∧ 0 < trace P0 ∧
    (∀ v, P0 *ᵥ v = v ↔ (Clit qB : FM n ModeB) *ᵥ v = v ∧ (∀ ξ, v ξ ≠ 0 → mobB ξ = 5 * Fintype.card (Blk n)) ∧ HB n t lam V U tp C0 *ᵥ v = E0 • v) ∧
    (∀ v, (Clit qB : FM n ModeB) *ᵥ v = v → E0 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (HB n t lam V U tp C0 *ᵥ v)) ∧
    ∀ τ : ℝ, 0 < τ → ∀ w : Bool ×ₗ Bool → Bool ×ₗ Bool → ℝ → ℝ → ℝ, Weight τ w → ∀ h : Bnd n → ℝ,
      TKm epsB (fun _ => lam) (ψlit ωB) (fun X => (trace P0)⁻¹ * trace (P0 * X)) (HB n t lam V U tp C0 - E0 • 1) τ w h
        ≤ (1 / 2 : ℝ) * wnm (fun _ : Bool ×ₗ Bool => lam) τ w * ∑ b, h b ^ 2 := by
  have hne : (Clit qB : FM n ModeB) ≠ 0 := Clit_glue_ne pB_ne
  have hq : SelfDual (sperm πB εB) (fun _ => 1) qB := selfDual_glue_perm εB_sq dbl πB_p πB_p'
  have h := GD_ground (n := n) (sperm_orth πB εB_sq) (fun _ => by norm_num) (selfDual_B t V U tp C0) hq orth_B (fun _ => hl) (good_B t V U tp C0) hne
  rw [← HB_eq, half_B] at h
  obtain ⟨E0, P0, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨E0, P0, h1, h2, h3, fun v => ?_, h5, h6⟩
  rw [show (P0 *ᵥ v = v ↔ _) from h4 v]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨a, (sector_B a).1 b, c⟩
  · rintro ⟨a, b, c⟩; exact ⟨a, (sector_B a).2 b, c⟩

end Results

end PG
