import Heat.Signs
import Heat.StageOne

/-!
# The thermal traces as sums over the signs of the bonds

`AA`: what remains of `T_l + T_l⁺` on the spins of one group when the edge has been diagonalised, `2 (S¹ S¹ + S² S²)`. `Ξ c m`: the matrix `m` on the spins of both
groups, times the projection onto the signs `c`. `trace_signs`, `trace_signs_pair` are used in `Electron`.
-/

open Finset Matrix
open scoped symmDiff Kronecker

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

namespace Heat
open Slot

section Edge
/-- Turns the electron of an edge around. -/
def u2 : Matrix (Bool × Bool) (Bool × Bool) ℂ := fun p' p => if p.1 ≠ p.2 ∧ p'.1 = !p.1 ∧ p'.2 = !p.2 then 1 else 0
/-- The projection onto the eigenvalue `a` of `u2`. -/
noncomputable def qs (a : SignType) : Matrix (Bool × Bool) (Bool × Bool) ℂ := fun p' p =>
  if a = 0 then (if p' = p ∧ p.1 = p.2 then 1 else 0) else ((if p' = p ∧ p.1 ≠ p.2 then 1 else 0) + ((a : ℝ) : ℂ) * u2 p' p) / 2

theorem fl_sum : ∑ ε : Bool, flm ε ⊗ₖ flm (!ε) = u2 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Fintype.sum_bool, Matrix.add_apply, kroneckerMap_apply, kroneckerMap_apply]
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [flm, u2]

theorem sign_cases (a : SignType) : a = 0 ∨ a = -1 ∨ a = 1 := by revert a; decide
theorem m1_ne : (-1 : SignType) ≠ 0 := by decide
theorem p1_ne : (1 : SignType) ≠ 0 := by decide

theorem u2_qs (a : SignType) : u2 * qs a = ((a : ℝ) : ℂ) • qs a := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  rw [Matrix.mul_apply, Matrix.smul_apply, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  rcases sign_cases a with rfl | rfl | rfl <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> simp [qs, u2, m1_ne, p1_ne] <;> ring
theorem qs_sum : ∑ a, qs a = 1 := by
  have : (univ : Finset SignType) = {0, -1, 1} := by decide
  rw [this, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.one_apply]
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> simp [qs, u2, m1_ne, p1_ne] <;> norm_num
theorem qs_trace (a : SignType) : (qs a).trace = ((4 * signProb a : ℝ) : ℂ) := by
  unfold Matrix.trace; rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [Matrix.diag_apply]
  rcases sign_cases a with rfl | rfl | rfl <;> simp [qs, u2, signProb, m1_ne, p1_ne] <;> norm_num

end Edge

section Main
variable {M L : ℕ} [NeZero L]

/-- Two half-edges make a bond. -/
theorem edge_prod (v : Vertex L) (j : Fin 3) (hw : v ≠ v + unit j) (n n' : Matrix Bool Bool ℂ) :
    site v (site ((j, true) : Dir 3) n) * site (v + unit j) (site ((j, false) : Dir 3) n')
      = (site ((v, j) : Bond 3 L) (n ⊗ₖ n')).submatrix (halves (d := 3) (L := L) Bool) (halves (d := 3) (L := L) Bool) := by
  set w := v + unit j with hwd
  let m : Vertex L → Dir 3 → Matrix Bool Bool ℂ := fun x c => if x = v ∧ c = (j, true) then n else if x = w ∧ c = (j, false) then n' else 1
  have e1 : site v (site ((j, true) : Dir 3) n) * site w (site ((j, false) : Dir 3) n') = ten fun x => ten (m x) := by
    rw [site_ten v, site_ten w, ten_mul]; congr 1; funext x; rw [Pi.mul_apply]
    by_cases h1 : x = v
    · have h2 : ¬ x = w := fun h => hw (h1.symm.trans h)
      rw [if_pos h1, if_neg h2, Matrix.mul_one, site_ten]; congr 1; funext c; simp only [m, h1, true_and, hw, false_and, if_false]
    · rw [if_neg h1, Matrix.one_mul]
      by_cases h2 : x = w
      · rw [if_pos h2, site_ten]; congr 1; funext c; simp only [m, h1, h2, true_and, false_and, if_false, hw.symm]
      · rw [if_neg h2, ← ten_one]; congr 1; funext c; simp only [m, h1, h2, false_and, if_false]; rfl
  rw [e1, site_ten]
  ext η ζ
  rw [submatrix_apply]
  change ∏ x, ∏ c, m x c (η x c) (ζ x c) = ∏ b : Bond 3 L, (if b = (v, j) then n ⊗ₖ n' else 1) (halves Bool η b) (halves Bool ζ b)
  rw [prod_halves fun x c => m x c (η x c) (ζ x c)]
  refine prod_congr rfl fun b _ => ?_
  obtain ⟨x, k⟩ := b
  have hh : head ((x, k) : Bond 3 L) = x + unit k := rfl
  by_cases hb : ((x, k) : Bond 3 L) = (v, j)
  · rw [if_pos hb]; cases hb
    rw [hh, kroneckerMap_apply]; congr 1
    · simp [m, halves]
    · simp only [m, halves]; rw [if_neg (by simp), if_pos (by first | exact ⟨rfl, trivial⟩ | exact ⟨rfl, rfl⟩ | simp)]; rfl
  · rw [if_neg hb, hh]
    have h1 : m x (k, true) = 1 := by
      simp only [m]; rw [if_neg (by rintro ⟨h1, h2⟩; apply hb; simp at h2; rw [h1, h2]), if_neg (by simp)]
    have h2 : m (x + unit k) (k, false) = 1 := by
      simp only [m]; rw [if_neg (by simp), if_neg (by
        rintro ⟨h1, h2⟩; apply hb; simp at h2; subst h2; rw [add_right_cancel h1])]
    simp only [h1, h2]
    rw [← one_kronecker_one, kroneckerMap_apply]; rfl

/-- The configurations of all vertices: spins, and the edges. -/
noncomputable def PE : (Vertex L → Cf M) ≃ (Vertex L → Bool → Sp M) × (Vertex L → Dir 3 → Bool) where
  toFun a := (fun y => (E0 (a y)).1, fun y => (E0 (a y)).2)
  invFun z y := E0.symm (z.1 y, z.2 y)
  left_inv a := by funext y; exact E0.symm_apply_apply _
  right_inv z := by refine Prod.ext (funext fun y => ?_) (funext fun y => ?_) <;> simp
/-- The two groups apart. -/
def GE : (Vertex L → Bool → Sp M) ≃ (Vertex L → Sp M) × (Vertex L → Sp M) where
  toFun η := (fun y => η y false, fun y => η y true)
  invFun z y f := if f = true then z.2 y else z.1 y
  left_inv η := by funext y f; cases f <;> rfl
  right_inv z := rfl
/-- Spins of the two groups, and bonds. -/
noncomputable def XG : (Vertex L → Cf M) ≃ ((Vertex L → Sp M) × (Vertex L → Sp M)) × (Bond 3 L → Bool × Bool) :=
  PE.trans (Equiv.prodCongr GE (halves (d := 3) (L := L) Bool))

/-- A matrix of one group on the spins of both. -/
def pf (f : Bool) (m : Matrix (Vertex L → Sp M) (Vertex L → Sp M) ℂ) : Matrix ((Vertex L → Sp M) × (Vertex L → Sp M)) ((Vertex L → Sp M) × (Vertex L → Sp M)) ℂ :=
  if f = true then 1 ⊗ₖ m else m ⊗ₖ 1

omit [NeZero L] in
theorem grp [NeZero L] (v : Vertex L) (f : Bool) (n : Matrix (Sp M) (Sp M) ℂ) : site v (site f n) = (pf f (site v n)).submatrix GE GE := by
  ext η ζ
  rw [submatrix_apply]
  have key : ∀ g : Bool, g ≠ f → ((∀ y, y ≠ v → η y = ζ y) ∧ (∀ f', f' ≠ f → η v f' = ζ v f') ↔ (∀ y, y ≠ v → η y f = ζ y f) ∧ (fun y => η y g) = fun y => ζ y g) := by
    intro g hg
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun y hy => by rw [h1 y hy], funext fun y => ?_⟩
      by_cases hy : y = v
      · subst hy; exact h2 g hg
      · rw [h1 y hy]
    · rintro ⟨h1, h2⟩
      have h3 : ∀ f', f' ≠ f → f' = g := by intro f' hf'; cases f <;> cases g <;> cases f' <;> simp_all
      refine ⟨fun y hy => funext fun f' => ?_, fun f' hf' => by rw [h3 f' hf']; exact congrFun h2 v⟩
      by_cases hf : f' = f
      · rw [hf]; exact h1 y hy
      · rw [h3 f' hf]; exact congrFun h2 y
  have hl : site v (site f n) η ζ = if (∀ y, y ≠ v → η y = ζ y) ∧ (∀ f', f' ≠ f → η v f' = ζ v f') then n (η v f) (ζ v f) else 0 := by
    unfold site; split_ifs <;> simp_all
  rw [hl]
  cases f
  · rw [if_congr (key true (by simp)) rfl rfl]
    have hpf : pf false (site v n) = site v n ⊗ₖ (1 : Matrix (Vertex L → Sp M) (Vertex L → Sp M) ℂ) := if_neg (by simp)
    rw [hpf, kroneckerMap_apply, Matrix.one_apply]
    change _ = site v n (fun y => η y false) (fun y => ζ y false) * if (fun y => η y true) = (fun y => ζ y true) then 1 else 0
    unfold site; split_ifs <;> simp_all
  · rw [if_congr (key false (by simp)) rfl rfl]
    have hpf : pf true (site v n) = (1 : Matrix (Vertex L → Sp M) (Vertex L → Sp M) ℂ) ⊗ₖ site v n := if_pos rfl
    rw [hpf, kroneckerMap_apply, Matrix.one_apply]
    change _ = (if (fun y => η y false) = (fun y => ζ y false) then 1 else 0) * site v n (fun y => η y true) (fun y => ζ y true)
    unfold site; split_ifs <;> simp_all

theorem pf_mul (f : Bool) (A B : Matrix (Vertex L → Sp M) (Vertex L → Sp M) ℂ) : pf f A * pf f B = pf f (A * B) := by
  unfold pf; split_ifs <;> rw [← mul_kronecker_mul, Matrix.one_mul]
theorem pf_add (f : Bool) (A B : Matrix (Vertex L → Sp M) (Vertex L → Sp M) ℂ) : pf f (A + B) = pf f A + pf f B := by
  unfold pf; split_ifs
  · exact kronecker_add _ _ _
  · exact add_kronecker _ _ _
theorem pf_smul (f : Bool) (r : ℂ) (A : Matrix (Vertex L → Sp M) (Vertex L → Sp M) ℂ) : pf f (r • A) = r • pf f A := by
  unfold pf; split_ifs
  · exact kronecker_smul _ _ _
  · exact smul_kronecker _ _ _
theorem pf_sum {E : Type} (f : Bool) (S : Finset E) (A : E → Matrix (Vertex L → Sp M) (Vertex L → Sp M) ℂ) : pf f (∑ e ∈ S, A e) = ∑ e ∈ S, pf f (A e) := by
  classical
  induction S using Finset.induction_on with
  | empty => unfold pf; split_ifs <;> simp
  | insert a S ha ih => rw [sum_insert ha, sum_insert ha, pf_add, ih]

/-- `S⁺` and `S⁻` are sums of the raising and lowering matrices. -/
theorem raise_sum : ∑ i : Fin M, site i (flm false) = spin₁ M + Complex.I • spin₂ M := by
  unfold spin₁ spin₂; rw [smul_sum, ← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
  rw [← site_smul, ← site_add]; congr 1
  ext a b; rw [Matrix.add_apply, Matrix.smul_apply]
  cases a <;> cases b <;> simp [flm, half₁, half₂, mul_div_assoc'] <;> norm_num
theorem lower_sum : ∑ i : Fin M, site i (flm true) = spin₁ M - Complex.I • spin₂ M := by
  unfold spin₁ spin₂; rw [smul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun i _ => ?_
  rw [← site_smul, sub_eq_add_neg, ← neg_one_smul ℂ (site i (Complex.I • half₂)), ← site_smul, ← site_add]; congr 1
  ext a b; rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
  cases a <;> cases b <;> simp [flm, half₁, half₂, mul_div_assoc'] <;> norm_num

/-- `c_l X_l` without the sign. -/
noncomputable def xx (b : Bond 3 L) : Matrix (Vertex L → Sp M) (Vertex L → Sp M) ℂ :=
  site b.1 (spin₁ M) * site (head b) (spin₁ M) + site b.1 (spin₂ M) * site (head b) (spin₂ M)

theorem rai_low (v w : Vertex L) : ∑ i : Fin M, ∑ i' : Fin M, (site v (site i (flm false)) * site w (site i' (flm true)) + site v (site i (flm true)) * site w (site i' (flm false)))
    = (2 : ℂ) • (site v (spin₁ M) * site w (spin₁ M) + site v (spin₂ M) * site w (spin₂ M)) := by
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, ← site_sumA, raise_sum, lower_sum]
  have e : spin₁ M - Complex.I • spin₂ M = spin₁ M + (-Complex.I) • spin₂ M := by rw [neg_smul, sub_eq_add_neg]
  have h1 : Complex.I * -Complex.I = 1 := by simp
  have h2 : -Complex.I * Complex.I = 1 := by simp
  rw [e]; simp only [site_add, site_smul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, h1, h2]; module

theorem gm_smul {s : Type} (n : Matrix s s ℂ) (g : Vertex L → Bool) (v : Vertex L) : gm n (g v) = ((on g v : ℝ) : ℂ) • n := by
  unfold gm on; cases g v <;> simp

theorem rai_eq (f : Bool) (i : Fin M) (j : Fin 3) (ε : Bool) : rai f i j ε = (site f (site i (flm false)) ⊗ₖ site ((j, true) : Dir 3) (flm ε)).submatrix E0 E0 := by
  rw [← tg_eq f i (j, true) (fwd j) (by simp) false ε]; unfold rai tg; ext a' a; simp
theorem low_eq (f : Bool) (i : Fin M) (j : Fin 3) (ε : Bool) : low f i j ε = (site f (site i (flm true)) ⊗ₖ site ((j, false) : Dir 3) (flm (!ε))).submatrix E0 E0 := by
  rw [← tg_eq f i (j, false) (bwd j) (by simp) true (!ε)]; unfold low tg; ext a' a; simp

/-- Products of matrices at the two ends of a bond, in the new coordinates. -/
theorem two_ends (v : Vertex L) (j : Fin 3) (hw : v ≠ v + unit j) (f : Bool) (A B : Matrix (Sp M) (Sp M) ℂ) (n n' : Matrix Bool Bool ℂ) :
    site v ((site f A ⊗ₖ site ((j, true) : Dir 3) n).submatrix E0 E0) * site (v + unit j) ((site f B ⊗ₖ site ((j, false) : Dir 3) n').submatrix E0 E0)
      = (pf f (site v A * site (v + unit j) B) ⊗ₖ site ((v, j) : Bond 3 L) (n ⊗ₖ n')).submatrix XG XG := by
  rw [site_kron, site_kron]
  change (Matrix.submatrix _ PE PE) * (Matrix.submatrix _ PE PE) = _
  rw [submatrix_mul_equiv, ← mul_kronecker_mul, edge_prod v j hw, grp, grp, submatrix_mul_equiv, pf_mul]
  rfl

theorem hopC_eq (g : Vertex L → Bool) (v : Vertex L) (j : Fin 3) (hw : v ≠ v + unit j) :
    hopC (M := M) g v j = ((((on g v * on g (v + unit j) : ℝ) : ℂ) • ∑ f : Bool, pf f ((2 : ℂ) • xx (v, j))) ⊗ₖ site ((v, j) : Bond 3 L) u2).submatrix XG XG := by
  let sg : Matrix (((Vertex L → Sp M) × (Vertex L → Sp M)) × (Bond 3 L → Bool × Bool)) (((Vertex L → Sp M) × (Vertex L → Sp M)) × (Bond 3 L → Bool × Bool)) ℂ →ₗ[ℂ]
      Matrix (Vertex L → Cf M) (Vertex L → Cf M) ℂ := { toFun := fun X => X.submatrix XG XG, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have t : ∀ (f : Bool) (i i' : Fin M) (ε : Bool), site v (gm (rai f i j ε) (g v)) * site (v + unit j) (gm (low f i' j ε) (g (v + unit j)))
      + site v (gm (rai f i j ε).conjTranspose (g v)) * site (v + unit j) (gm (low f i' j ε).conjTranspose (g (v + unit j)))
      = ((on g v * on g (v + unit j) : ℝ) : ℂ) • (sg (pf f (site v (site i (flm false)) * site (v + unit j) (site i' (flm true))) ⊗ₖ site ((v, j) : Bond 3 L) (flm ε ⊗ₖ flm (!ε)))
        + sg (pf f (site v (site i (flm true)) * site (v + unit j) (site i' (flm false))) ⊗ₖ site ((v, j) : Bond 3 L) (flm (!ε) ⊗ₖ flm (!(!ε))))) := by
    intro f i i' ε
    simp only [gm_smul, site_smul, smul_mul_smul_comm, ← smul_add, ← Complex.ofReal_mul]
    congr 2
    · rw [rai_eq, low_eq, two_ends v j hw]; rfl
    · rw [rai_eq, low_eq, conjTranspose_submatrix, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_kronecker]
      simp only [site_conj, flm_conj, Bool.not_false, Bool.not_true]
      rw [two_ends v j hw]; rfl
  have ks : ∀ (A : Matrix ((Vertex L → Sp M) × (Vertex L → Sp M)) ((Vertex L → Sp M) × (Vertex L → Sp M)) ℂ), ∑ ε : Bool, A ⊗ₖ site ((v, j) : Bond 3 L) (flm ε ⊗ₖ flm (!ε)) = A ⊗ₖ site ((v, j) : Bond 3 L) u2 := by
    intro A; rw [← fl_sum, site_sumA, Fintype.sum_bool, Fintype.sum_bool, kronecker_add]
  have sk : ∀ {E : Type} (S : Finset E) (F : E → Matrix ((Vertex L → Sp M) × (Vertex L → Sp M)) ((Vertex L → Sp M) × (Vertex L → Sp M)) ℂ) (B : Matrix (Bond 3 L → Bool × Bool) (Bond 3 L → Bool × Bool) ℂ),
      ∑ e ∈ S, F e ⊗ₖ B = (∑ e ∈ S, F e) ⊗ₖ B := fun S F B => by
    ext a b; rw [kroneckerMap_apply, Matrix.sum_apply, Matrix.sum_apply, sum_mul]; rfl
  have inner : ∀ (f : Bool) (i i' : Fin M), ∑ ε : Bool, (sg (pf f (site v (site i (flm false)) * site (v + unit j) (site i' (flm true))) ⊗ₖ site ((v, j) : Bond 3 L) (flm ε ⊗ₖ flm (!ε)))
        + sg (pf f (site v (site i (flm true)) * site (v + unit j) (site i' (flm false))) ⊗ₖ site ((v, j) : Bond 3 L) (flm (!ε) ⊗ₖ flm (!(!ε)))))
      = sg (pf f (site v (site i (flm false)) * site (v + unit j) (site i' (flm true)) + site v (site i (flm true)) * site (v + unit j) (site i' (flm false))) ⊗ₖ site ((v, j) : Bond 3 L) u2) := by
    intro f i i'
    have e2 : ∀ A : Matrix ((Vertex L → Sp M) × (Vertex L → Sp M)) ((Vertex L → Sp M) × (Vertex L → Sp M)) ℂ, ∑ ε : Bool, A ⊗ₖ site ((v, j) : Bond 3 L) (flm (!ε) ⊗ₖ flm (!(!ε))) = A ⊗ₖ site ((v, j) : Bond 3 L) u2 := by
      intro A; rw [← ks A, Fintype.sum_bool, Fintype.sum_bool, add_comm]; rfl
    rw [sum_add_distrib, ← map_sum, ← map_sum, ks, e2, ← map_add, ← add_kronecker, ← pf_add]
  have goal' : hopC (M := M) g v j = ((on g v * on g (v + unit j) : ℝ) : ℂ) • sg ((∑ f : Bool, pf f ((2 : ℂ) • xx (v, j))) ⊗ₖ site ((v, j) : Bond 3 L) u2) := by
    unfold hopC
    simp only [t, ← smul_sum, inner, ← map_sum, sk]
    congr 4
    funext f
    have := rai_low (M := M) v (v + unit j)
    rw [show xx (M := M) ((v, j) : Bond 3 L) = site v (spin₁ M) * site (v + unit j) (spin₁ M) + site v (spin₂ M) * site (v + unit j) (spin₂ M) from rfl, ← this]
    simp only [pf_sum]
  rw [goal', ← map_smul, ← smul_kronecker]; rfl

end Main
end Heat
