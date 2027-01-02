import Heat.Approach
import Mathlib.Analysis.Matrix.PosDef

/-!
# The infrared bound (stage 1), without the coupling of the faces

`limit_ineq`: the limit `n → ∞` of `disc`, as an inequality between the double time integrals `Yt`. `infraredBound_zero : InfraredBound 0`.
-/

open Finset Matrix Filter Topology

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra Matrix.linfty_opNormOneClass

namespace Heat

/-- The two ends of a bond. -/
def en {d L : ℕ} (b : Bond d L) (e : Bool) : Site d L := if e = true then b.1 else head b

theorem sh_symm {I : Type} [DecidableEq I] (x : ℝ) (A A' : M2) (k p : I) : sh x A A' k p = sh x A' A p k := by
  funext i; unfold sh; by_cases h1 : i = k <;> by_cases h2 : i = p <;> simp [h1, h2]
  all_goals first | (subst h1; simp_all) | simp_all

theorem PK_symm {I : Type} [Fintype I] [DecidableEq I] (φ : I → ℝ) (x : ℝ) (A A' : M2) : PK φ x A A' = PK φ x A' A := by
  unfold PK; rw [sum_comm]; exact sum_congr rfl fun p _ => sum_congr rfl fun k _ => by rw [sh_symm, mul_comm]

section Limit
variable {d L : ℕ} [NeZero L] {s : Type} [Fintype s] [DecidableEq s] [Nonempty s]
variable (T₁ T₂ : Bool → Matrix s s ℂ) (lam β : ℝ)

/-- The double time integral with the spins at two vertices, at fixed `(g, c)`. -/
noncomputable def YY (g : Site d L → Bool) (c : Bond d L → SignType) (f : ℝ → ℝ) (x y : Site d L) : ℝ :=
  Yt (fun x => T₁ (g x)) (fun x => T₂ (g x)) (cp lam c) β f (site x (T₁ (g x))) (site y (T₁ (g y)))
/-- The partition function at fixed `(g, c)`. -/
noncomputable def ZZ (g : Site d L → Bool) (c : Bond d L → SignType) : ℝ := Zt (fun x => T₁ (g x)) (fun x => T₂ (g x)) (cp lam c) β

/-- The limit of the square bracket of one bond. -/
noncomputable def sqLim (g : Site d L → Bool) (c : Bond d L → SignType) (φ ψ : ℝ → ℝ) (b : Bond d L) : ℝ :=
  YY T₁ T₂ lam β g c φ b.1 b.1 * YY T₁ T₂ lam β g c ψ b.1 b.1 + YY T₁ T₂ lam β g c φ (head b) (head b) * YY T₁ T₂ lam β g c ψ (head b) (head b)
    - YY T₁ T₂ lam β g c φ b.1 (head b) * YY T₁ T₂ lam β g c ψ b.1 (head b)
    - (1 + if c b = 0 then 2 else 0) * (((c b : ℝ) * YY T₁ T₂ lam β g c φ b.1 (head b) + lam⁻¹ * (ZZ T₁ T₂ lam β g c * ∫ u in (0 : ℝ)..β, φ u ^ 2))
        * ((c b : ℝ) * YY T₁ T₂ lam β g c ψ b.1 (head b) + lam⁻¹ * (ZZ T₁ T₂ lam β g c * ∫ u in (0 : ℝ)..β, ψ u ^ 2)))

variable {lam β} (hre : ∀ (e : Bool) (n : ℕ) (M : Let n → ℕ), (vert (T₁ e) (T₂ e) M).im = 0) (hl : 0 < lam) (hβ : 0 < β)
include hre hβ

omit [Nonempty s] hre hβ in
theorem Ψ_end (T : Site d L → Matrix s s ℂ) (b : Bond d L) (e : Bool) : Ψ T (bm (if e = true then uu else uuᵀ) b) = site (en b e) (T (en b e)) := by
  unfold bm en; cases e
  · simp only [Bool.false_eq_true, if_false]; rw [bf_uuT, Ψ_X]
  · simp only [if_true]; rw [bf_uu, Ψ_X]

theorem lim_PK' (g : Site d L → Bool) (c : Bond d L → SignType) {f : ℝ → ℝ} (hf : Continuous f) (b : Bond d L) (e e' : Bool) :
    Tendsto (fun n : ℕ => TT T₁ T₂ g (put (base (n := n) (β / n * lam) c) b (PK (amp β f n) (β / n * lam * (c b : ℝ)) (if e = true then uu else uuᵀ) (if e' = true then uu else uuᵀ)))) atTop
      (𝓝 (YY T₁ T₂ lam β g c f (en b e) (en b e'))) := by
  have h := lim_PK T₁ T₂ hre g lam c hβ hf b (if e = true then uu else uuᵀ) (if e' = true then uu else uuᵀ)
  rw [Ψ_end, Ψ_end] at h; exact h

theorem YY_symm (g : Site d L → Bool) (c : Bond d L → SignType) {f : ℝ → ℝ} (hf : Continuous f) (b : Bond d L) :
    YY T₁ T₂ lam β g c f (head b) b.1 = YY T₁ T₂ lam β g c f b.1 (head b) := by
  have h1 := lim_PK' T₁ T₂ hre hβ (lam := lam) g c hf b true false
  have h2 := lim_PK' T₁ T₂ hre hβ (lam := lam) g c hf b false true
  exact tendsto_nhds_unique h2 (h1.congr fun n => by rw [PK_symm])

include hl in
theorem sq_limit (g : Site d L → Bool) (c : Bond d L → SignType) {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (b : Bond d L) :
    Tendsto (fun n : ℕ => sqTerm (fun _ X => TT T₁ T₂ g (put (base (n := n) (β / n * lam) c) b X)) (amp β φ n) (amp β ψ n) (β / n * lam) (c b)) atTop
      (𝓝 (sqLim T₁ T₂ lam β g c φ ψ b)) := by
  have t1 := fun {f : ℝ → ℝ} (hf : Continuous f) => lim_PK' T₁ T₂ hre hβ (lam := lam) g c hf b true true
  have t2 := fun {f : ℝ → ℝ} (hf : Continuous f) => lim_PK' T₁ T₂ hre hβ (lam := lam) g c hf b false false
  have t3 := fun {f : ℝ → ℝ} (hf : Continuous f) => (lim_PK' T₁ T₂ hre hβ (lam := lam) g c hf b true false).add (lim_ON1 T₁ T₂ hre g lam c hβ hf b e1)
  have t4 := fun {f : ℝ → ℝ} (hf : Continuous f) => ((lim_PK' T₁ T₂ hre hβ (lam := lam) g c hf b false true).const_mul (c b : ℝ)).add
    ((lim_ON0 T₁ T₂ hre g lam c hβ hf b).const_mul lam⁻¹)
  simp only [if_true, Bool.false_eq_true, if_false, en, add_zero, ← TT_put_add] at t1 t2 t3 t4
  have all := ((((t1 hφ).mul (t1 hψ)).add ((t2 hφ).mul (t2 hψ))).sub ((t3 hφ).mul (t3 hψ))).sub
    (((t4 hφ).mul (t4 hψ)).const_mul (1 + if c b = 0 then (2 : ℝ) else 0))
  rw [YY_symm T₁ T₂ hre hβ g c hφ b, YY_symm T₁ T₂ hre hβ g c hψ b] at all
  refine all.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hb := hβ.ne'
  have hl' := hl.ne'
  unfold sqTerm; congr 1
  simp only [TT_put_add, TT_put_smul]
  field_simp

include hl in
/-- **The limit of many time steps.** -/
theorem limit_ineq {r : ℕ} [NeZero r] (w : Bool → ℝ) {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (h : Bond d (2 * r) → ℝ) :
    ∑ g : Site d (2 * r) → Bool, ∑ c : Bond d (2 * r) → SignType, ((∏ x, w (g x)) * ∏ b, signProb (c b)) *
      (∑ b, h b ^ 2 * sqLim T₁ T₂ lam β g c φ ψ b + ∑ b, ∑ b' ∈ univ.erase b, h b * h b' * ∑ e : Bool, ∑ e' : Bool, eps e * eps e' *
          (YY T₁ T₂ lam β g c φ (en b e) (en b' e') * YY T₁ T₂ lam β g c ψ (en b e) (en b' e'))) ≤ 0 := by
  have key : Tendsto (fun n : ℕ => ∑ g : Site d (2 * r) → Bool, ∑ c : Bond d (2 * r) → SignType, ((∏ x, w (g x)) * ∏ b, signProb (c b)) *
      (∑ b, h b ^ 2 * sqTerm (fun _ X => TT T₁ T₂ g (put (base (n := n) (β / n * lam) c) b X)) (amp β φ n) (amp β ψ n) (β / n * lam) (c b)
        + ∑ b, ∑ b' ∈ univ.erase b, h b * h b' * ∑ e : Bool, ∑ e' : Bool, eps e * eps e' *
          (TT T₁ T₂ g (put (put (base (n := n) (β / n * lam) c) b (ins (amp β φ n) (β / n * lam * c b) e)) b' (ins (amp β φ n) (β / n * lam * c b') e'))
            * TT T₁ T₂ g (put (put (base (n := n) (β / n * lam) c) b (ins (amp β ψ n) (β / n * lam * c b) e)) b' (ins (amp β ψ n) (β / n * lam * c b') e'))))) atTop
      (𝓝 (∑ g : Site d (2 * r) → Bool, ∑ c : Bond d (2 * r) → SignType, ((∏ x, w (g x)) * ∏ b, signProb (c b)) *
        (∑ b, h b ^ 2 * sqLim T₁ T₂ lam β g c φ ψ b + ∑ b, ∑ b' ∈ univ.erase b, h b * h b' * ∑ e : Bool, ∑ e' : Bool, eps e * eps e' *
          (YY T₁ T₂ lam β g c φ (en b e) (en b' e') * YY T₁ T₂ lam β g c ψ (en b e) (en b' e'))))) := by
    refine tendsto_finset_sum _ fun g _ => tendsto_finset_sum _ fun c _ => Tendsto.const_mul _ (Tendsto.add ?_ ?_)
    · exact tendsto_finset_sum _ fun b _ => (sq_limit T₁ T₂ hre hl hβ g c hφ hψ b).const_mul _
    · refine tendsto_finset_sum _ fun b _ => tendsto_finset_sum _ fun b' hb' => Tendsto.const_mul _ (tendsto_finset_sum _ fun e _ => tendsto_finset_sum _ fun e' _ =>
        Tendsto.const_mul _ (Tendsto.mul ?_ ?_))
      · have := lim_two T₁ T₂ hre g lam c hβ hφ (ne_of_mem_erase hb') e e'
        rw [Ψ_end, Ψ_end] at this; exact this
      · have := lim_two T₁ T₂ hre g lam c hβ hψ (ne_of_mem_erase hb') e e'
        rw [Ψ_end, Ψ_end] at this; exact this
  refine le_of_tendsto key ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  exact disc T₁ T₂ w (by positivity) (amp β φ n) (amp β ψ n) h

end Limit

/-! ### Back to the statement -/
section Back
variable {d L : ℕ} [NeZero L] {s : Type} [Fintype s] [DecidableEq s]

/-- The matrix of a good or broken vertex. -/
def gd (S : Matrix s s ℂ) (e : Bool) : Matrix s s ℂ := if e = true then S else 0

/-- The traces of a vertex are real. -/
theorem vert_real {S₁ S₂ : Matrix s s ℂ} (hR : RealTraces S₁ S₂) (e : Bool) (n : ℕ) (M : Let n → ℕ) : (vert (gd S₁ e) (gd S₂ e) M).im = 0 := by
  unfold vert; cases e
  · have : ∀ (n : ℕ) (f f' : Fin n → ℕ), (ord fun k : Fin n => (gd S₁ false) ^ f k * (gd S₂ false) ^ f' k) = 0 ∨ (ord fun k : Fin n => (gd S₁ false) ^ f k * (gd S₂ false) ^ f' k) = 1 := by
      intro n; induction n with
      | zero => intro f f'; right; simp [ord]
      | succ n ih =>
        intro f f'; rw [ord_succ]
        have h0 : ∀ (S : Matrix s s ℂ) (m : ℕ), gd S false ^ m = 0 ∨ gd S false ^ m = 1 := fun S m => by
          rcases Nat.eq_zero_or_pos m with h | h
          · right; rw [h, pow_zero]
          · left; unfold gd; simp [zero_pow h.ne']
        rcases h0 S₁ (f 0) with h1 | h1 <;> rcases h0 S₂ (f' 0) with h2 | h2 <;> rcases ih (fun k => f k.succ) (fun k => f' k.succ) with h3 | h3 <;> rw [h1, h2, h3] <;> simp
    rcases this n (fun k => M (k, true)) (fun k => M (k, false)) with h | h <;> rw [h] <;> simp
  · have : ∀ (n : ℕ) (f f' : Fin n → ℕ), ∃ l : List Bool, (ord fun k : Fin n => (gd S₁ true) ^ f k * (gd S₂ true) ^ f' k) = (l.map fun a : Bool => if a then S₁ else S₂).prod := by
      intro n; induction n with
      | zero => intro f f'; exact ⟨[], by simp [ord]⟩
      | succ n ih =>
        intro f f'; rw [ord_succ]
        obtain ⟨l, hl⟩ := ih (fun k => f k.succ) (fun k => f' k.succ)
        refine ⟨List.replicate (f 0) true ++ List.replicate (f' 0) false ++ l, ?_⟩
        rw [hl]; simp [gd, mul_assoc]
    obtain ⟨l, hl⟩ := this n (fun k => M (k, true)) (fun k => M (k, false))
    rw [hl]; exact hR l

variable (S₁ S₂ : Matrix s s ℂ) (β lam : ℝ) (g : Site d L → Bool) (c : Bond d L → SignType)

theorem site_gd (S : Matrix s s ℂ) (x : Site d L) : site x (gd S (g x)) = ((on g x : ℝ) : ℂ) • site x S := by
  ext η ζ; rw [Matrix.smul_apply, smul_eq_mul]; unfold site gd on; cases g x <;> simp

theorem HH_eq : HH (fun x => gd S₁ (g x)) (fun x => gd S₂ (g x)) (cp lam c) = ((lam : ℝ) : ℂ) • hop S₁ S₂ g c := by
  unfold HH hp hop cp; rw [← sum_add_distrib, smul_sum]; refine sum_congr rfl fun b _ => ?_
  simp only [site_gd]
  simp only [smul_mul_smul_comm, smul_smul, ← smul_add]; congr 1; push_cast; ring

theorem Ex_eq (u : ℝ) : Ex (fun x => gd S₁ (g x)) (fun x => gd S₂ (g x)) (cp lam c) u = NormedSpace.exp (((u * lam : ℝ) : ℂ) • hop S₁ S₂ g c) := by
  unfold Ex; rw [HH_eq, real_smul_eq, smul_smul]; push_cast; rfl

theorem ZZ_eq : ZZ (gd S₁) (gd S₂) lam β g c = Zone S₁ S₂ β lam g c := by unfold ZZ Zt tr Zone; rw [Ex_eq]

theorem YY_eq (f : ℝ → ℝ) (x y : Site d L) : YY (gd S₁) (gd S₂) lam β g c f x y
    = on g x * on g y * ∫ u in (0 : ℝ)..β, ∫ v in (0 : ℝ)..β, f u * f v * timeOrdered S₁ S₂ β lam g c x y u v := by
  unfold YY Yt; rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  try simp only
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ => ?_
  have e : ∀ (x y : Site d L) (A B C : Big d L s), tr (A * site x (gd S₁ (g x)) * B * site y (gd S₁ (g y)) * C) = on g x * on g y * (A * site x S₁ * B * site y S₁ * C).trace.re := by
    intro x y A B C
    rw [site_gd, site_gd]; unfold tr
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring
  try simp only
  unfold Gt timeOrdered ordered
  simp only [e, Ex_eq]; split_ifs <;> ring

theorem site_herm {S : Matrix s s ℂ} (hS : S.IsHermitian) (x : Site d L) : (site x S).IsHermitian := by
  ext η ζ; rw [conjTranspose_apply]; unfold site
  by_cases h : ∀ y, y ≠ x → η y = ζ y
  · rw [if_pos h, if_pos fun y hy => (h y hy).symm]; exact congrFun (congrFun hS (η x)) (ζ x)
  · rw [if_neg h, if_neg fun h' => h fun y hy => (h' y hy).symm, star_zero]

theorem site_comm (S : Matrix s s ℂ) (x y : Site d L) : site x S * site y S = site y S * site x S := by
  rw [← Ψ_X (fun _ => S) x, ← Ψ_X (fun _ => S) y, ← map_mul, ← map_mul, mul_comm]

variable {S₁ S₂}

theorem hop_herm (h1 : S₁.IsHermitian) (h2 : S₂.IsHermitian) : (hop S₁ S₂ g c).IsHermitian := by
  unfold hop Matrix.IsHermitian; rw [conjTranspose_sum]; refine sum_congr rfl fun b _ => ?_
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, (site_herm h1 _).eq, (site_herm h1 _).eq, (site_herm h2 _).eq, (site_herm h2 _).eq,
    site_comm S₁ (head b), site_comm S₂ (head b)]
  congr 1; exact Complex.conj_ofReal _

/-- The trace of the exponential of a Hermitian matrix is positive. -/
theorem trace_exp_pos {m : Type} [Fintype m] [DecidableEq m] [Nonempty m] {A : Matrix m m ℂ} (hA : A.IsHermitian) : 0 < (NormedSpace.exp A).trace.re := by
  set B := NormedSpace.exp ((2 : ℂ)⁻¹ • A) with hB
  have hh : ((2 : ℂ)⁻¹ • A).IsHermitian := by
    unfold Matrix.IsHermitian; rw [conjTranspose_smul, hA.eq]; congr 1; simp
  have hBh : Bᴴ = B := (Matrix.IsHermitian.exp hh).eq
  have e : NormedSpace.exp A = Bᴴ * B := by
    rw [hBh, hB, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]; norm_num
  have hne : B ≠ 0 := by
    intro h0
    have h1 : B * NormedSpace.exp (-((2 : ℂ)⁻¹ • A)) = 1 := by
      have hc : Commute ((2 : ℂ)⁻¹ • A) (-((2 : ℂ)⁻¹ • A)) := (Commute.refl _).neg_right
      rw [hB, ← Matrix.exp_add_of_commute _ _ hc, add_neg_cancel, NormedSpace.exp_zero]
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  rw [e]
  have h2 : (Bᴴ * B).trace.re = ∑ i, ∑ j, Complex.normSq (B j i) := by
    unfold Matrix.trace; rw [Complex.re_sum]; refine sum_congr rfl fun i _ => ?_
    rw [diag_apply, Matrix.mul_apply, Complex.re_sum]; refine sum_congr rfl fun j _ => ?_
    rw [conjTranspose_apply]; change (starRingEnd ℂ (B j i) * B j i).re = _
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  rw [h2]
  have : ∃ j i, B j i ≠ 0 := by by_contra hc; push Not at hc; exact hne (by ext j i; exact hc j i)
  obtain ⟨j, i, hji⟩ := this
  refine sum_pos' (fun i _ => sum_nonneg fun j _ => Complex.normSq_nonneg _) ⟨i, mem_univ i, sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨j, mem_univ j, Complex.normSq_pos.2 hji⟩⟩

theorem Zone_pos [Nonempty s] (h1 : S₁.IsHermitian) (h2 : S₂.IsHermitian) : 0 < Zone S₁ S₂ β lam g c := by
  refine trace_exp_pos ?_
  unfold Matrix.IsHermitian; rw [conjTranspose_smul, (hop_herm g c h1 h2).eq]; congr 1; exact Complex.conj_ofReal _

end Back

/-- A mean with positive weights is linear. -/
theorem mean_algebra {P B : Type} [Fintype P] [Fintype B] (W : P → ℝ) (hW : 0 < ∑ p, W p) (F : P → ℝ) (h : B → ℝ) (lam : ℝ) (X Y U : B → P → ℝ)
    (key : ∑ p, W p * (F p - ∑ b, h b ^ 2 * ((1 + 2 * X b p) / lam ^ 2 + 1 / lam * Y b p - U b p)) ≤ 0) :
    (∑ p, W p * F p) / ∑ p, W p ≤ ∑ b, h b ^ 2 * ((1 + 2 * ((∑ p, W p * X b p) / ∑ p, W p)) / lam ^ 2 + 1 / lam * ((∑ p, W p * Y b p) / ∑ p, W p)
      - (∑ p, W p * U b p) / ∑ p, W p) := by
  have e : ∑ b, h b ^ 2 * ((1 + 2 * ((∑ p, W p * X b p) / ∑ p, W p)) / lam ^ 2 + 1 / lam * ((∑ p, W p * Y b p) / ∑ p, W p) - (∑ p, W p * U b p) / ∑ p, W p)
      = (∑ p, W p * ∑ b, h b ^ 2 * ((1 + 2 * X b p) / lam ^ 2 + 1 / lam * Y b p - U b p)) / ∑ p, W p := by
    have r : ∑ p, W p * ∑ b, h b ^ 2 * ((1 + 2 * X b p) / lam ^ 2 + 1 / lam * Y b p - U b p) = ∑ b, ∑ p, W p * (h b ^ 2 * ((1 + 2 * X b p) / lam ^ 2 + 1 / lam * Y b p - U b p)) := by
      simp only [mul_sum]; exact sum_comm
    rw [eq_div_iff hW.ne', sum_mul, r]; refine sum_congr rfl fun b _ => ?_
    have : ∀ p, W p * (h b ^ 2 * ((1 + 2 * X b p) / lam ^ 2 + 1 / lam * Y b p - U b p))
        = h b ^ 2 * (1 / lam ^ 2 * W p + 2 / lam ^ 2 * (W p * X b p) + 1 / lam * (W p * Y b p) - W p * U b p) := fun p => by ring
    simp only [this, ← mul_sum, sum_add_distrib, sum_sub_distrib]
    set D := ∑ p, W p
    have hD := hW.ne'
    field_simp
  rw [e]; refine div_le_div_of_nonneg_right ?_ hW.le
  rw [← sub_nonpos, ← sum_sub_distrib]; refine le_trans (le_of_eq (sum_congr rfl fun p _ => by ring)) key

/-- **Theorem A without the coupling of the faces.** -/
theorem infraredBound_zero : InfraredBound 0 := by
  intro d r _ s _ _ _ S₁ S₂ h1 h2 hR β lam w φ ψ hβ hl hw1 hw0 hφ hψ hφ1 hψ1 h
  have Zp : ∀ g c, 0 < Zone (d := d) (L := 2 * r) S₁ S₂ β lam g c := fun g c => Zone_pos β lam g c h1 h2
  have hW : ∀ g c, weight S₁ S₂ β lam 0 w g c = ((∏ x, w (g x)) * ∏ b : Bond d (2 * r), signProb (c b)) * Zone S₁ S₂ β lam g c ^ 2 := by
    intro g c; unfold weight; rw [mul_zero, zero_div, zero_mul, Real.exp_zero, mul_one]
  have w0 : ∀ e, 0 ≤ w e := fun e => by cases e; exacts [hw0, hw1.le]
  have sp : ∀ a, 0 < signProb a := fun a => by unfold signProb; split_ifs <;> norm_num
  have hpos : 0 < ∑ p : (Site d (2 * r) → Bool) × (Bond d (2 * r) → SignType), weight S₁ S₂ β lam 0 w p.1 p.2 := by
    refine sum_pos' (fun p _ => ?_) ⟨(fun _ => true, fun _ => 0), mem_univ _, ?_⟩
    · rw [hW]; exact mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => w0 _) (prod_nonneg fun _ _ => (sp _).le)) (sq_nonneg _)
    · rw [hW]; exact mul_pos (mul_pos (prod_pos fun _ _ => hw1) (prod_pos fun _ _ => sp _)) (pow_pos (Zp _ _) 2)
  have mp : ∀ f : (Site d (2 * r) → Bool) → (Bond d (2 * r) → SignType) → ℝ, mean S₁ S₂ β lam 0 w f
      = (∑ p : (Site d (2 * r) → Bool) × (Bond d (2 * r) → SignType), weight S₁ S₂ β lam 0 w p.1 p.2 * f p.1 p.2) / ∑ p : (Site d (2 * r) → Bool) × (Bond d (2 * r) → SignType), weight S₁ S₂ β lam 0 w p.1 p.2 := by
    intro f; unfold mean; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [mp]
  refine mean_algebra (fun p : (Site d (2 * r) → Bool) × (Bond d (2 * r) → SignType) => weight S₁ S₂ β lam 0 w p.1 p.2) hpos _ h lam
    (fun b p => if p.2 b = 0 then 1 else 0) (fun b p => (p.2 b : ℝ) * (two S₁ S₂ β lam φ p.1 p.2 b.1 (head b) + two S₁ S₂ β lam ψ p.1 p.2 b.1 (head b)))
    (fun b p => if p.2 b = 0 then pair S₁ S₂ β lam φ ψ p.1 p.2 b.1 (head b) else 0) ?_
  have lim := limit_ineq (gd S₁) (gd S₂) (vert_real hR) hl hβ w hφ hψ h
  rw [← Fintype.sum_prod_type'] at lim
  refine le_trans (le_of_eq (sum_congr rfl fun p _ => ?_)) lim
  obtain ⟨g, c⟩ := p
  simp only
  rw [hW, mul_assoc]; congr 1
  set z := Zone S₁ S₂ β lam g c with hz
  have hz0 : z ≠ 0 := (Zp g c).ne'
  have tY : ∀ f x y, YY (gd S₁) (gd S₂) lam β g c f x y = z * two S₁ S₂ β lam f g c x y := by
    intro f x y; rw [YY_eq]; unfold two; rw [← hz]; field_simp
  have sy : ∀ {f : ℝ → ℝ} (_ : Continuous f) (b : Bond d (2 * r)), two S₁ S₂ β lam f g c (head b) b.1 = two S₁ S₂ β lam f g c b.1 (head b) := by
    intro f hf b
    have := YY_symm (gd S₁) (gd S₂) (vert_real hR) hβ (lam := lam) g c hf b
    rw [tY, tY] at this; exact mul_left_cancel₀ hz0 this
  have split : ∀ X : Bond d (2 * r) → Bond d (2 * r) → ℝ, ∑ b, ∑ b', X b b' = ∑ b, X b b + ∑ b, ∑ b' ∈ univ.erase b, X b b' := fun X => by
    rw [← sum_add_distrib]; exact sum_congr rfl fun b _ => (add_sum_erase _ _ (mem_univ b)).symm
  rw [split, add_sub_right_comm, ← sum_sub_distrib, mul_add, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun b _ => ?_
    unfold sqLim pair; rw [ZZ_eq, ← hz, hφ1, hψ1]; simp only [tY, sy hφ, sy hψ]
    have hl' := hl.ne'
    have tri : ∀ a : SignType, a = 0 ∨ a = -1 ∨ a = 1 := by decide
    rcases tri (c b) with e | e | e
    · simp only [if_pos e]; rw [e, SignType.coe_zero]; field_simp; ring
    · have ne : c b ≠ 0 := by rw [e]; decide
      simp only [if_neg ne]; rw [e, SignType.coe_neg_one]; field_simp; ring
    · have ne : c b ≠ 0 := by rw [e]; decide
      simp only [if_neg ne]; rw [e, SignType.coe_one]; field_simp; ring
  · refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun b' _ => ?_
    unfold pair; simp only [tY, Fintype.sum_bool, eps, en, if_true, Bool.false_eq_true, if_false]; ring

end Heat
