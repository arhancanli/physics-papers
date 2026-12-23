import PGPaper
import PGModelB
import PGModelT

/-!
# Model B and the triangle model in textbook form, in the normalisation of the papers

`modelB_*`: paper explicit-pair-order, model B, inequality (A.4) and (5.3).  `tri_*`: paper pair-order-triangles, Theorem 5.1.
-/

open Matrix Finset MeasureTheory

noncomputable section

namespace Paper

/-! ## DEFINITIONS -/
section Models
variable {n : ℕ} [NeZero n] {R : Type} [Ring R] [Algebra ℝ R]

/-- One site of model B: `V n_p (N - 1) + U n↑ n↓ - (V+U)/2 N - t_p (f*_p f_p' + f*_p' f_p) + C0`. -/
def siteB (V U tp C0 : ℝ) (c c' f f' : Bool → R) : R :=
  V • (f' true * f true * (∑ s, c' s * c s - 1)) + U • (c' true * c true * (c' false * c false)) - ((V + U) / 2) • ∑ s, c' s * c s
  - tp • (f' true * f false + f' false * f true) + C0 • 1
/-- Model B: the hopping matrix of model A (`HamA` with `U = 0`) and the site terms. -/
def HamB (t lam V U tp C0 : ℝ) (c c' f f' : Lat n → Fin 5 → Bool → R) : R := HamA t lam 0 c c' + ∑ B, ∑ x, siteB V U tp C0 (c B x) (c' B x) (f B x) (f' B x)

/-- The amplitudes of the two triangles `0 1 3` and `0 2 4`: `1, 1, t'` and `-1, -1, -t'`. -/
def tri (t' : ℝ) (x y : Fin 5) : ℝ :=
  if (x = 0 ∧ (y = 1 ∨ y = 3)) ∨ (y = 0 ∧ (x = 1 ∨ x = 3)) then 1 else if (x = 0 ∧ (y = 2 ∨ y = 4)) ∨ (y = 0 ∧ (x = 2 ∨ x = 4)) then -1
  else if (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1) then t' else if (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 2) then -t' else 0
def om (w1 : ℝ) (x : Fin 5) : ℝ := if x = 0 then 1 else w1
/-- **The triangle model by its matrix of hopping amplitudes between sites**: `-T_xy` in a block, `-λ s_b ω_x ω_y` between neighbouring blocks. -/
def HamT (t' U e0 w1 lam : ℝ) (c c' : Lat n → Fin 5 → Bool → R) : R :=
  ∑ B, ∑ x, ∑ C, ∑ y, (-(if B = C then tri t' x y else 0) - lam * nb B C * (om w1 x * om w1 y)) • ∑ s : Bool, c' B x s * c C y s
  + U • ∑ B, ∑ x, (c' B x true * c B x true - (1 / 2 : ℝ) • 1) * (c' B x false * c B x false - (1 / 2 : ℝ) • 1) - ∑ _B : Lat n, e0 • 1
end Models

section Concrete
variable (n : ℕ) [NeZero n]
abbrev MB : Type := GD.Blk (fun _ : Fin 3 => n) ×ₗ PG.ModeB
def HB (t lam V U tp C0 : ℝ) : Matrix (Finset (MB n)) (Finset (MB n)) ℝ :=
  HamB (n := n) t lam V U tp C0 (fun B x s => ann (toLex (B, PG.mB x s))) (fun B x s => cre (toLex (B, PG.mB x s)))
    (fun B x p => ann (toLex (B, if p then PG.pB x else PG.pB' x))) (fun B x p => cre (toLex (B, if p then PG.pB x else PG.pB' x)))
def HT (t' U e0 w1 lam : ℝ) : Matrix (Finset (MA n)) (Finset (MA n)) ℝ :=
  HamT (n := n) t' U e0 w1 lam (fun B x s => ann (toLex (B, PG.mA x s))) (fun B x s => cre (toLex (B, PG.mA x s)))
/-- `â_{Bs} = 5^{-1/2} ∑_x c_{Bxs}`, mobile electrons of model B. -/
def aB (op : MB n → Matrix (Finset (MB n)) (Finset (MB n)) ℝ) (B : Lat n) (s : Bool) : Matrix (Finset (MB n)) (Finset (MB n)) ℝ := (Real.sqrt 5)⁻¹ • ∑ x : Fin 5, op (toLex (B, PG.mB x s))
/-- `a_{Bs} = c_{B0s} + ω₁ (c_{B1s} + ... + c_{B4s})`, not normalised, as in the paper. -/
def aTri (w1 : ℝ) (op : MA n → Matrix (Finset (MA n)) (Finset (MA n)) ℝ) (B : Lat n) (s : Bool) : Matrix (Finset (MA n)) (Finset (MA n)) ℝ := ∑ x : Fin 5, om w1 x • op (toLex (B, PG.mA x s))
variable {n}
/-- Exactly one localised electron on every site. -/
def oneSite (ξ : Finset (MB n)) : Prop := ∀ (B : Lat n) (x : Fin 5),
  ((toLex (B, PG.pB x) : MB n) ∈ ξ ∧ (toLex (B, PG.pB' x) : MB n) ∉ ξ) ∨ ((toLex (B, PG.pB x) : MB n) ∉ ξ ∧ (toLex (B, PG.pB' x) : MB n) ∈ ξ)
def mobSite (ξ : Finset (MB n)) : ℕ := (univ.filter fun q : Lat n × Fin 5 × Bool => (toLex (q.1, PG.mB q.2.1 q.2.2) : MB n) ∈ ξ).card
end Concrete

/-! ## AGREEMENT -/
section FormB
variable {n : ℕ} [NeZero n] {R : Type} [Ring R] [Algebra ℝ R]
theorem T_siteB (V U tp C0 : ℝ) (g g' : PG.ModeB → R) (x : Fin 5) :
    PG.hB g g' V U tp C0 x = siteB V U tp C0 (fun s => g (PG.mB x s)) (fun s => g' (PG.mB x s)) (fun p => g (if p then PG.pB x else PG.pB' x)) (fun p => g' (if p then PG.pB x else PG.pB' x)) := by
  unfold PG.hB siteB
  simp only [Fintype.sum_bool, mul_sub, mul_one, smul_sub, if_true, Bool.false_eq_true, if_false]
  abel
theorem T_HB (t lam V U tp C0 : ℝ) : PG.HB (fun _ : Fin 3 => n) t lam V U tp C0 = HB n t lam V U tp C0 := by
  have k := HamA_form (n := n) t lam 0 (fun B x s => (ann (toLex (B, PG.mB x s)) : Matrix (Finset (MB n)) (Finset (MB n)) ℝ)) (fun B x s => cre (toLex (B, PG.mB x s)))
  rw [zero_smul, sub_zero] at k
  unfold HB HamB; rw [← k]; unfold PG.HB
  simp only [bnd_sum, T_sgn, T_step, T_pen, T_siteB]
  simp only [← T_ann, ← T_cre]
  rfl

theorem T_tri (t' : ℝ) (x y : Fin 5) : PG.triT t' x y = tri t' x y := by fin_cases x <;> fin_cases y <;> simp [PG.triT, tri]
theorem T_om (w1 : ℝ) (x : Fin 5) : PG.triW w1 x = om w1 x := by fin_cases x <;> simp [PG.triW, om]

theorem HamT_form (t' U e0 w1 lam : ℝ) (g g' : Lat n → PG.ModeA → R) :
    ∑ B, PG.hT (g B) (g' B) t' U e0 - lam • ∑ B, ∑ μ : Fin 3, sgn B μ • ∑ s : Bool,
      (PG.aT w1 (g' B) s * PG.aT w1 (g (step B μ)) s + PG.aT w1 (g' (step B μ)) s * PG.aT w1 (g B) s)
    = HamT t' U e0 w1 lam (fun B x s => g B (PG.mA x s)) (fun B x s => g' B (PG.mA x s)) := by
  let G : Lat n → Fin 5 → Lat n → Fin 5 → R := fun B x C y => ∑ s : Bool, g' B (PG.mA x s) * g C (PG.mA y s)
  let F : Lat n → Lat n → R := fun B C => ∑ s : Bool, PG.aT w1 (g' B) s * PG.aT w1 (g C) s
  have swap : ∀ (a : Fin 5 → Fin 5 → ℝ) (Q : Bool → Fin 5 → Fin 5 → R), ∑ s, ∑ x, ∑ y, a x y • Q s x y = ∑ x, ∑ y, a x y • ∑ s, Q s x y := fun a Q => by
    rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun y _ => (smul_sum).symm
  have hF : ∀ B C, F B C = ∑ x, ∑ y, (om w1 x * om w1 y) • G B x C y := fun B C => by
    rw [← swap (fun x y => om w1 x * om w1 y) fun s x y => g' B (PG.mA x s) * g C (PG.mA y s)]
    refine sum_congr rfl fun s _ => ?_
    unfold PG.aT; rw [sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [smul_mul_smul_comm, T_om, T_om]
  have h1 : ∀ B, PG.hT (g B) (g' B) t' U e0 = - ∑ x, ∑ y, tri t' x y • G B x B y
      + U • ∑ x, (g' B (PG.mA x true) * g B (PG.mA x true) - (1 / 2 : ℝ) • 1) * (g' B (PG.mA x false) * g B (PG.mA x false) - (1 / 2 : ℝ) • 1) - e0 • 1 := fun B => by
    unfold PG.hT; simp only [T_tri]; rw [swap (tri t') fun s x y => g' B (PG.mA x s) * g B (PG.mA y s)]
  have h2 : ∀ B C, ∑ s : Bool, (PG.aT w1 (g' B) s * PG.aT w1 (g C) s + PG.aT w1 (g' C) s * PG.aT w1 (g B) s) = F B C + F C B := fun B C => sum_add_distrib
  have h3 : ∀ B, ∑ x, ∑ C, ∑ y, (if B = C then tri t' x y else 0) • G B x C y = ∑ x, ∑ y, tri t' x y • G B x B y := fun B => by
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun y _ => ?_
    simp only [ite_smul, zero_smul]; rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  have h4 : ∀ B, ∑ x, ∑ C, ∑ y, (lam * nb B C * (om w1 x * om w1 y)) • G B x C y = lam • ∑ C, nb B C • F B C := fun B => by
    rw [sum_comm, smul_sum]; refine sum_congr rfl fun C _ => ?_
    rw [hF, smul_smul, smul_sum]; refine sum_congr rfl fun x _ => ?_
    rw [smul_sum]; exact sum_congr rfl fun y _ => by rw [smul_smul]
  simp only [h1, h2]
  rw [← nb_sum F]
  show _ = ∑ B, ∑ x, ∑ C, ∑ y, (-(if B = C then tri t' x y else 0) - lam * nb B C * (om w1 x * om w1 y)) • G B x C y + _ - _
  simp only [sub_smul, neg_smul, sum_sub_distrib, sum_neg_distrib, sum_add_distrib, h3, h4, ← smul_sum]
  abel

theorem T_HT (t' U e0 w1 lam : ℝ) : PG.HT (fun _ : Fin 3 => n) t' U e0 w1 lam = HT n t' U e0 w1 lam := by
  have h := HamT_form (n := n) t' U e0 w1 lam (fun B a => (ann (toLex (B, a)) : Matrix (Finset (MA n)) (Finset (MA n)) ℝ)) (fun B a => cre (toLex (B, a)))
  unfold HT; rw [← h]; unfold PG.HT
  simp only [bnd_sum, T_sgn, T_step]
  simp only [← T_ann, ← T_cre]
  rfl
end FormB

section SectorB
variable {n : ℕ} [NeZero n]
theorem T_occB (ξ : Finset (MB n)) : oneSite ξ ↔ ∀ (B : Lat n) (x : Fin 5), PG.occ (n := fun _ : Fin 3 => n) PG.pB PG.pB' ξ B x = 1 := by
  unfold oneSite PG.occ
  refine forall_congr' fun B => forall_congr' fun x => ?_
  by_cases h1 : (toLex (B, PG.pB x) : MB n) ∈ ξ <;> by_cases h2 : (toLex (B, PG.pB' x) : MB n) ∈ ξ <;> simp [h1, h2]
theorem T_mobB (ξ : Finset (MB n)) : (mobSite ξ : ℝ) = PG.mobB (n := fun _ : Fin 3 => n) ξ := by
  unfold mobSite PG.mobB
  rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun B _ => ?_
  rw [Fintype.sum_prod_type]; refine sum_congr rfl fun x _ => sum_congr rfl fun s _ => ?_
  split_ifs <;> simp
theorem T_constraintB : (PG.Clit PG.qB : Matrix (Finset (MB n)) (Finset (MB n)) ℝ) = proj oneSite := by
  obtain ⟨c1, c2⟩ := PG.Clit_symm_idem (n := fun _ : Fin 3 => n) (PG.good_B 0 0 0 0 0)
  have hd : (proj oneSite : Matrix (Finset (MB n)) (Finset (MB n)) ℝ).IsSymm ∧ (proj oneSite : Matrix (Finset (MB n)) (Finset (MB n)) ℝ) * proj oneSite = proj oneSite := by
    unfold proj; refine ⟨isSymm_diagonal _, ?_⟩
    rw [diagonal_mul_diagonal]; refine congrArg diagonal (funext fun ξ => ?_); split_ifs <;> simp
  refine proj_unique c1 c2 hd.1 hd.2 fun v => ?_
  rw [diag_fix]
  constructor
  · intro h ξ hξ; exact (T_occB ξ).2 (PG.Clit_glue_support h hξ)
  · intro h
    have e : v = ∑ ξ, v ξ • Pi.single ξ (1 : ℝ) := by funext η; simp [Finset.sum_apply, Pi.single_apply]
    rw [e, mulVec_sum]; refine sum_congr rfl fun ξ _ => ?_
    rw [mulVec_smul]
    by_cases h0 : v ξ = 0
    · rw [h0, zero_smul, zero_smul]
    · congr 1; exact PG.Clit_glue_fix ((T_occB ξ).1 (h ξ h0))
theorem card_eqB {ξ : Finset (MB n)} (h : oneSite ξ) : ξ.card = mobSite ξ + 5 * (2 * n) ^ 3 := by
  have h1 := PG.card_B (n := fun _ : Fin 3 => n) ((T_occB ξ).1 h)
  rw [← T_mobB, card_Lat] at h1; exact_mod_cast h1
theorem T_QB (half : Bool) : (PG.Qlit PG.qB half : Matrix (Finset (MB n)) (Finset (MB n)) ℝ) = proj fun ξ => oneSite ξ ∧ (half = true → mobSite ξ = 5 * (2 * n) ^ 3) := by
  cases half
  · show PG.Clit PG.qB = _
    rw [T_constraintB]; congr 1; funext ξ; simp
  · show PG.Clit PG.qB * PG.cardP (Fintype.card (GD.Blk (fun _ : Fin 3 => n) × PG.ModeB) / 2) = _
    rw [T_constraintB, PG.half_B, card_Lat]
    unfold proj PG.cardP
    rw [diagonal_mul_diagonal]; refine congrArg diagonal (funext fun ξ => ?_)
    by_cases h : oneSite ξ
    · have hc := card_eqB h
      by_cases h2 : mobSite ξ = 5 * (2 * n) ^ 3
      · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left ⟨h, fun _ => h2⟩, one_mul]
      · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right fun h' => h2 (h'.2 rfl), one_mul]
    · rw [ite_eq_right h, zero_mul]; exact (ite_eq_right fun h' => h h'.1).symm
end SectorB

/-! ## The localised electron is a two-level system: `τˣ = f*_p f_p' + f*_p' f_p`, `τ = n_p - n_p'` -/
section Pauli
variable {R : Type} [Ring R] [Algebra ℝ R] {M : Type} [DecidableEq M] {c d : M → R}
/-- On `n_p + n_p' = 1` the operators `τ`, `τˣ` satisfy the Pauli relations (`(τˣ)² = τ² =` the projection `1 - (n_p + n_p' - 1)²`), and they commute with every other mode.
So the space of the paper, `ℝ²` for each localised electron, and the two fermion modes of the other files describe the same operators. -/
theorem pauli (h : GD.CAR c d) {a b : M} (hab : a ≠ b) :
    (d a * c b + d b * c a) * (d a * c b + d b * c a) = 1 - (d a * c a + d b * c b - 1) * (d a * c a + d b * c b - 1) ∧
    (d a * c a - d b * c b) * (d a * c a - d b * c b) = 1 - (d a * c a + d b * c b - 1) * (d a * c a + d b * c b - 1) ∧
    (d a * c b + d b * c a) * (d a * c a - d b * c b) + (d a * c a - d b * c b) * (d a * c b + d b * c a) = 0 := by
  have sq : ∀ x : R, x * x + x * x = 0 → x * x = 0 := fun x hx => by
    have : (2 : ℝ) • (x * x) = 0 := by rw [two_smul]; exact hx
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  have caa := sq _ (h.cc a a); have cbb := sq _ (h.cc b b); have daa := sq _ (h.dd a a); have dbb := sq _ (h.dd b b)
  have cba : c b * c a = - (c a * c b) := eq_neg_of_add_eq_zero_left (h.cc b a)
  have dba : d b * d a = - (d a * d b) := eq_neg_of_add_eq_zero_left (h.dd b a)
  have cda : c a * d a = 1 - d a * c a := by have := h.cd a a; rw [if_pos rfl] at this; exact eq_sub_of_add_eq this
  have cdb : c b * d b = 1 - d b * c b := by have := h.cd b b; rw [if_pos rfl] at this; exact eq_sub_of_add_eq this
  have cadb : c a * d b = - (d b * c a) := by have := h.cd a b; rw [if_neg hab] at this; exact eq_neg_of_add_eq_zero_left this
  have cbda : c b * d a = - (d a * c b) := by have := h.cd b a; rw [if_neg hab.symm] at this; exact eq_neg_of_add_eq_zero_left this
  have as : ∀ {x y z : R}, x * y = z → ∀ u, x * (y * u) = z * u := fun e u => by rw [← mul_assoc, e]
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_one, one_mul, caa, cbb, daa, dbb, cba, dba, cda, cdb, cadb, cbda, as caa, as cbb, as daa, as dbb, as cba, as dba, as cda, as cdb, as cadb, as cbda,
      mul_neg, neg_mul, neg_neg, mul_zero, zero_mul, neg_zero, add_zero, zero_add, sub_zero, zero_sub]
    abel
end Pauli

section Generic
variable {n : ℕ} [NeZero n]
theorem letter_gen {A S : Type} [Fintype A] [LinearOrder A] (z : ℝ) (ω : S → A → ℝ)
    (a a' : Lat n → S → Matrix (Finset (GD.Blk (fun _ : Fin 3 => n) ×ₗ A)) (Finset (GD.Blk (fun _ : Fin 3 => n) ×ₗ A)) ℝ)
    (e1 : ∀ B s, a B s = z • PG.orb ω (PG.cc B) s) (e2 : ∀ B s, a' B s = z • PG.orb ω (PG.cs B) s) :
    letter a a' = fun (B : Lat n) i => z • PG.ψlit (n := fun _ : Fin 3 => n) ω B i := by
  funext B i
  unfold letter PG.ψlit
  simp only [e1, e2]
  by_cases h : ((B 0).val + (B 1).val + (B 2).val) % 2 = 0
  · rw [ite_eq_left h, ite_eq_left ((even_iff B).2 h)]; split_ifs <;> rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((even_iff B).1 h')]; split_ifs
    · rfl
    · rw [smul_neg]

theorem T_letB : letter (aB n ann) (aB n cre) = fun (B : Lat n) i => (Real.sqrt 5)⁻¹ • PG.ψlit (n := fun _ : Fin 3 => n) PG.ωB B i :=
  letter_gen _ _ _ _ (fun B s => by rw [PG.orbB]; unfold aB; congr 1; exact sum_congr rfl fun x _ => (T_ann _).symm)
    (fun B s => by rw [PG.orbB]; unfold aB; congr 1; exact sum_congr rfl fun x _ => (T_cre _).symm)
theorem T_letT (w1 : ℝ) : letter (aTri n w1 ann) (aTri n w1 cre) = fun (B : Lat n) i => (1 : ℝ) • PG.ψlit (n := fun _ : Fin 3 => n) (PG.ωT w1) B i :=
  letter_gen _ _ _ _ (fun B s => by rw [PG.orbT, one_smul]; unfold aTri PG.aT; exact sum_congr rfl fun x _ => by rw [T_om, ← T_ann]; rfl)
    (fun B s => by rw [PG.orbT, one_smul]; unfold aTri PG.aT; exact sum_congr rfl fun x _ => by rw [T_om, ← T_cre]; rfl)

/-- From the form of the other files to the textbook form of the ground state statements. -/
theorem ground_text {m : Type} [Fintype m] [DecidableEq m] {H P : Matrix m m ℝ} {E0 : ℝ} {sec all : (m → ℝ) → Prop} (p2 : P * P = P) (p3 : 0 < trace P)
    (p4 : ∀ v, P *ᵥ v = v ↔ sec v ∧ H *ᵥ v = E0 • v) (p5 : ∀ v, all v → E0 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v)) :
    (∃ v, v ≠ 0 ∧ sec v ∧ H *ᵥ v = E0 • v) ∧ ∀ (E : ℝ) (v : m → ℝ), v ≠ 0 → all v → H *ᵥ v = E • v → E0 ≤ E := by
  constructor
  · have hP : P ≠ 0 := fun h0 => by rw [h0, trace_zero] at p3; exact lt_irrefl _ p3
    obtain ⟨u, hu⟩ : ∃ u, P *ᵥ u ≠ 0 := by by_contra hc; push Not at hc; exact hP (mat_ext fun v => by rw [hc v, zero_mulVec])
    exact ⟨_, hu, (p4 (P *ᵥ u)).1 (by rw [mulVec_mulVec, p2])⟩
  · intro E v hv ha hE
    have h5 := p5 v ha
    rw [hE, dotProduct_smul, smul_eq_mul] at h5
    have h6 : 0 < v ⬝ᵥ v := lt_of_le_of_ne (sum_nonneg fun j _ => mul_self_nonneg _) fun h => hv (dotProduct_self_eq_zero.1 h.symm)
    exact le_of_mul_le_mul_right h5 h6

theorem KK_ground {m I : Type} [Fintype m] [DecidableEq m] [Fintype I] {P H : Matrix m m ℝ} {E0 : ℝ} (q1 : P.IsSymm) (q2 : P * P = P) (hsym : H.IsSymm)
    (hE : ∀ v, P *ᵥ v = v → H *ᵥ v = E0 • v) (κ a r lam τ : ℝ) (hr : κ ^ 2 * a ^ 4 = lam ^ 4 * r ^ 2) (ψ : Lat n → I → Matrix m m ℝ) (w : I → I → ℝ → ℝ → ℝ) (h : Lat n → Fin 3 → ℝ) :
    PG.TKm (n := fun _ : Fin 3 => n) PG.epsB (fun _ => lam) ψ (fun X => (trace P)⁻¹ * trace (P * X)) (H - E0 • 1) τ (fun i j t t' => r * w i j t t') (fun b => h b.1 b.2)
      = KK (fun X => (trace P)⁻¹ * trace (P * X)) H κ τ (fun B i => a • ψ B i) w h := by
  have k := KK_eq P (H - E0 • 1) (trace P)⁻¹ κ a r lam τ hr ψ w h
  rwa [P0_exp q1 q2 hsym hE, KK_shift] at k

theorem s5 : (Real.sqrt 5)⁻¹ ^ 4 = 1 / 25 := by
  have : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [inv_pow, show Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 by ring, this]; norm_num
end Generic

/-! ## THE THEOREMS IN TEXTBOOK FORM -/
section Final
variable (n : ℕ) [NeZero n]

/-- **Model B, `T > 0`**: one localised electron on every site; `half = true`: exactly `5 L³` mobile electrons. Normalisation of the paper: `κ = (5λ)²`, letters `â`. -/
theorem modelB_GD (t V U tp C0 : ℝ) {lam : ℝ} (hl : 0 ≤ lam) (half : Bool) {Θ : ℝ} (hΘ : 0 < Θ) {w : Bool ×ₗ Bool → Bool ×ₗ Bool → ℝ → ℝ → ℝ} (hw : Allowed Θ w) (h : Lat n → Fin 3 → ℝ) :
    let P : Matrix (Finset (MB n)) (Finset (MB n)) ℝ := proj fun ξ => oneSite ξ ∧ (half = true → mobSite ξ = 5 * (2 * n) ^ 3)
    let Z := trace (P * NormedSpace.exp (-Θ • HB n t lam V U tp C0))
    0 < Z ∧ KK (fun X => Z⁻¹ * trace (P * NormedSpace.exp (-Θ • HB n t lam V U tp C0) * X)) (HB n t lam V U tp C0) ((5 * lam) ^ 2) Θ (letter (aB n ann) (aB n cre)) w h
      ≤ 1 / 2 * ((5 * lam) ^ 2 * sq Θ w) * ∑ B, ∑ μ, h B μ ^ 2 := by
  intro P Z
  obtain ⟨h1, h2⟩ := PG.GD_B (n := fun _ : Fin 3 => n) t V U tp C0 hl half hΘ (weight_smul hw 5) (fun b => h b.1 b.2)
  rw [T_QB, T_HB] at h1 h2
  refine ⟨h1, ?_⟩
  have k := KK_eq P (HB n t lam V U tp C0) Z⁻¹ ((5 * lam) ^ 2) (Real.sqrt 5)⁻¹ 5 lam Θ (by rw [s5]; ring) (PG.ψlit (n := fun _ : Fin 3 => n) PG.ωB) w h
  rw [T_letB]
  refine (k.ge.trans h2).trans (le_of_eq ?_); rw [sq_eq lam 5 Θ w, bnd_sum fun b => h b.1 b.2 ^ 2]; ring

/-- **The triangle model, `T > 0`** (Theorem 5.1 of its paper, in its normalisation: `λ² w`, letters `a_σ` not normalised); `half = true`: exactly `5 L³` electrons. -/
theorem tri_GD (t' U e0 w1 : ℝ) {lam : ℝ} (hl : 0 ≤ lam) (half : Bool) {Θ : ℝ} (hΘ : 0 < Θ) {w : Bool ×ₗ Bool → Bool ×ₗ Bool → ℝ → ℝ → ℝ} (hw : Allowed Θ w) (h : Lat n → Fin 3 → ℝ) :
    let P : Matrix (Finset (MA n)) (Finset (MA n)) ℝ := proj fun ξ => half = true → ξ.card = 5 * (2 * n) ^ 3
    let Z := trace (P * NormedSpace.exp (-Θ • HT n t' U e0 w1 lam))
    0 < Z ∧ KK (fun X => Z⁻¹ * trace (P * NormedSpace.exp (-Θ • HT n t' U e0 w1 lam) * X)) (HT n t' U e0 w1 lam) (lam ^ 2) Θ (letter (aTri n w1 ann) (aTri n w1 cre)) w h
      ≤ 1 / 2 * (lam ^ 2 * sq Θ w) * ∑ B, ∑ μ, h B μ ^ 2 := by
  intro P Z
  obtain ⟨h1, h2⟩ := PG.GD_T (n := fun _ : Fin 3 => n) t' U e0 w1 hl half hΘ (weight_smul hw 1) (fun b => h b.1 b.2)
  rw [T_QA, T_HT] at h1 h2
  refine ⟨h1, ?_⟩
  have k := KK_eq P (HT n t' U e0 w1 lam) Z⁻¹ (lam ^ 2) 1 1 lam Θ (by ring) (PG.ψlit (n := fun _ : Fin 3 => n) (PG.ωT w1)) w h
  rw [T_letT]
  refine (k.ge.trans h2).trans (le_of_eq ?_); rw [sq_eq lam 1 Θ w, bnd_sum fun b => h b.1 b.2 ^ 2]; ring

/-- **Model B, `T = 0`**: `E(N) ≥ E(5 L³)` for every number `N` of mobile electrons, one localised electron on every site; Gaussian domination for the average over the ground states with `5 L³`. -/
theorem modelB_ground (t V U tp C0 : ℝ) {lam : ℝ} (hl : 0 ≤ lam) : ∃ E0 : ℝ,
    (∃ v : Finset (MB n) → ℝ, v ≠ 0 ∧ (∀ ξ, v ξ ≠ 0 → oneSite ξ ∧ mobSite ξ = 5 * (2 * n) ^ 3) ∧ HB n t lam V U tp C0 *ᵥ v = E0 • v) ∧
    (∀ (E : ℝ) (v : Finset (MB n) → ℝ), v ≠ 0 → (∀ ξ, v ξ ≠ 0 → oneSite ξ) → HB n t lam V U tp C0 *ᵥ v = E • v → E0 ≤ E) ∧
    ∀ P0 : Matrix (Finset (MB n)) (Finset (MB n)) ℝ, P0.IsSymm → P0 * P0 = P0 →
      (∀ v, P0 *ᵥ v = v ↔ (∀ ξ, v ξ ≠ 0 → oneSite ξ ∧ mobSite ξ = 5 * (2 * n) ^ 3) ∧ HB n t lam V U tp C0 *ᵥ v = E0 • v) →
      0 < trace P0 ∧ ∀ τ : ℝ, 0 < τ → ∀ w : Bool ×ₗ Bool → Bool ×ₗ Bool → ℝ → ℝ → ℝ, Allowed τ w → ∀ h : Lat n → Fin 3 → ℝ,
        KK (fun X => (trace P0)⁻¹ * trace (P0 * X)) (HB n t lam V U tp C0) ((5 * lam) ^ 2) τ (letter (aB n ann) (aB n cre)) w h ≤ 1 / 2 * ((5 * lam) ^ 2 * sq τ w) * ∑ B, ∑ μ, h B μ ^ 2 := by
  obtain ⟨E0, P, p1, p2, p3, p4, p5, p6⟩ := PG.ground_B (n := fun _ : Fin 3 => n) t V U tp C0 hl
  rw [T_HB] at p4 p5 p6
  have hsec : ∀ v : Finset (MB n) → ℝ, ((PG.Clit PG.qB : Matrix (Finset (MB n)) (Finset (MB n)) ℝ) *ᵥ v = v ∧
      (∀ ξ, v ξ ≠ 0 → PG.mobB (n := fun _ : Fin 3 => n) ξ = 5 * Fintype.card (GD.Blk (fun _ : Fin 3 => n)))) ↔ ∀ ξ, v ξ ≠ 0 → oneSite ξ ∧ mobSite ξ = 5 * (2 * n) ^ 3 := fun v => by
    rw [T_constraintB, diag_fix, card_Lat, ← forall_and]
    refine forall_congr' fun ξ => ?_
    rw [← imp_and, ← T_mobB]
    refine imp_congr_right fun _ => and_congr_right fun _ => ?_
    exact_mod_cast Iff.rfl
  have hsym : (HB n t lam V U tp C0).IsSymm := by rw [← T_HB, PG.HB_eq]; exact PG.Hlit_symm (PG.good_B t V U tp C0) _
  have q4 : ∀ v, P *ᵥ v = v ↔ (∀ ξ, v ξ ≠ 0 → oneSite ξ ∧ mobSite ξ = 5 * (2 * n) ^ 3) ∧ HB n t lam V U tp C0 *ᵥ v = E0 • v := fun v => by rw [p4, ← hsec, and_assoc]
  obtain ⟨g1, g2⟩ := ground_text (all := fun v => ∀ ξ, v ξ ≠ 0 → oneSite ξ) p2 p3 q4 (fun v hv => p5 v (by rw [T_constraintB, diag_fix]; exact hv))
  refine ⟨E0, g1, g2, fun P0 q1 q2 q3 => ?_⟩
  obtain rfl : P0 = P := proj_unique q1 q2 p1 p2 fun v => by rw [q3, q4]
  refine ⟨p3, fun τ hτ w hw h => ?_⟩
  have h2 := p6 τ hτ _ (weight_smul hw 5) (fun b => h b.1 b.2)
  have k := KK_ground q1 q2 hsym (fun v hv => ((q3 v).1 hv).2) ((5 * lam) ^ 2) (Real.sqrt 5)⁻¹ 5 lam τ (by rw [s5]; ring) (PG.ψlit (n := fun _ : Fin 3 => n) PG.ωB) w h
  rw [T_letB]
  refine (k.ge.trans h2).trans (le_of_eq ?_); rw [sq_eq lam 5 τ w, bnd_sum fun b => h b.1 b.2 ^ 2]; ring

/-- **The triangle model, `T = 0`**: `E0` is the lowest eigenvalue on the full Fock space and is attained with `5 L³` electrons (`E_{1/2}(0) = E(0)` in the stiffness paper; `E(N) ≥ E(5 L³)`);
Gaussian domination for the average over the ground states with `5 L³` electrons. -/
theorem tri_ground (t' U e0 w1 : ℝ) {lam : ℝ} (hl : 0 ≤ lam) : ∃ E0 : ℝ,
    (∃ v : Finset (MA n) → ℝ, v ≠ 0 ∧ (∀ ξ, v ξ ≠ 0 → ξ.card = 5 * (2 * n) ^ 3) ∧ HT n t' U e0 w1 lam *ᵥ v = E0 • v) ∧
    (∀ (E : ℝ) (v : Finset (MA n) → ℝ), v ≠ 0 → HT n t' U e0 w1 lam *ᵥ v = E • v → E0 ≤ E) ∧
    ∀ P0 : Matrix (Finset (MA n)) (Finset (MA n)) ℝ, P0.IsSymm → P0 * P0 = P0 →
      (∀ v, P0 *ᵥ v = v ↔ (∀ ξ, v ξ ≠ 0 → ξ.card = 5 * (2 * n) ^ 3) ∧ HT n t' U e0 w1 lam *ᵥ v = E0 • v) →
      0 < trace P0 ∧ ∀ τ : ℝ, 0 < τ → ∀ w : Bool ×ₗ Bool → Bool ×ₗ Bool → ℝ → ℝ → ℝ, Allowed τ w → ∀ h : Lat n → Fin 3 → ℝ,
        KK (fun X => (trace P0)⁻¹ * trace (P0 * X)) (HT n t' U e0 w1 lam) (lam ^ 2) τ (letter (aTri n w1 ann) (aTri n w1 cre)) w h ≤ 1 / 2 * (lam ^ 2 * sq τ w) * ∑ B, ∑ μ, h B μ ^ 2 := by
  obtain ⟨E0, P, p1, p2, p3, p4, p5, p6⟩ := PG.ground_T (n := fun _ : Fin 3 => n) t' U e0 w1 hl
  rw [T_HT] at p4 p5 p6
  have hsec : ∀ v : Finset (MA n) → ℝ, (∀ ξ, ξ.card ≠ 5 * Fintype.card (GD.Blk (fun _ : Fin 3 => n)) → v ξ = 0) ↔ ∀ ξ, v ξ ≠ 0 → ξ.card = 5 * (2 * n) ^ 3 := fun v => by
    rw [card_Lat]; exact forall_congr' fun ξ => ⟨fun h h0 => by_contra fun h' => h0 (h h'), fun h h' => by_contra fun h0 => h' (h h0)⟩
  have hsym : (HT n t' U e0 w1 lam).IsSymm := by rw [← T_HT, PG.HT_eq]; exact PG.Hlit_symm (PG.Good.of_one (PG.symm_T t' U e0) (PG.num_T t' U e0) (PG.ωT w1)) _
  have q4 : ∀ v, P *ᵥ v = v ↔ (∀ ξ, v ξ ≠ 0 → ξ.card = 5 * (2 * n) ^ 3) ∧ HT n t' U e0 w1 lam *ᵥ v = E0 • v := fun v => by rw [p4, hsec]
  obtain ⟨g1, g2⟩ := ground_text (all := fun _ => True) p2 p3 q4 (fun v _ => p5 v)
  refine ⟨E0, g1, fun E v hv => g2 E v hv trivial, fun P0 q1 q2 q3 => ?_⟩
  obtain rfl : P0 = P := proj_unique q1 q2 p1 p2 fun v => by rw [q3, q4]
  refine ⟨p3, fun τ hτ w hw h => ?_⟩
  have h2 := p6 τ hτ _ (weight_smul hw 1) (fun b => h b.1 b.2)
  have k := KK_ground q1 q2 hsym (fun v hv => ((q3 v).1 hv).2) (lam ^ 2) 1 1 lam τ (by ring) (PG.ψlit (n := fun _ : Fin 3 => n) (PG.ωT w1)) w h
  rw [T_letT]
  refine (k.ge.trans h2).trans (le_of_eq ?_); rw [sq_eq lam 1 τ w, bnd_sum fun b => h b.1 b.2 ^ 2]; ring
end Final

end Paper
