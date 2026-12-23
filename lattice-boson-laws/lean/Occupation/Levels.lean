import Occupation.Waves

/-!
# Theorem 2 with multiplicities

* `ham_act`, `eig_ham`, `energy_eq`: the matrix `ham` of `BoseConvex/Model.lean` is the matrix of `H` in the occupation basis, and `energy` is its lowest
  eigenvalue `E(N)`, also on complex wave functions.
* `gaps_mult`: **the first inequality of Theorem 2.** `λ_i` are the eigenvalues of `H_N`, counted with multiplicity. For `i ≠ j`
  `λ_i + λ_j > E(N + 1) + E(N - 1)`. For the two lowest ones: `E'(N) - E(N) > E(N + 1) + E(N - 1) - 2 E(N)`.
* `convex`: the second inequality, `E(N + 1) + E(N - 1) ≥ 2 E(N)`. It needs no connected graph.
* `ground_ex`: there is a ground state, so the theorems are not empty. At the end: tests with numbers.

`U_x` is finite everywhere.
-/

open Finset
open scoped ComplexConjugate

namespace Occupation

variable {V : Type*} [Fintype V] [DecidableEq V]
open BoseHubbard (Conf)

/-- **The matrix `ham` is the matrix of the textbook Hamiltonian in the occupation basis.** -/
theorem ham_act (t : V → V → ℝ) (v U : V → ℝ) (N : ℕ) (ψ : Wave V) (n : Conf V N) :
    hamil t v U ψ n.1 = ∑ m : Conf V N, (BoseHubbard.ham t v U N n m : ℂ) * ψ m.1 := by
  have hop : ∀ x y, x ≠ y → cre x (ann y ψ) n.1
      = ∑ m : Conf V N, if n.1 + Pi.single y 1 = m.1 + Pi.single x 1 then ((√((m.1 y : ℝ) * (m.1 x + 1)) : ℝ) : ℂ) * ψ m.1 else 0 := by
    intro x y hxy
    by_cases h : n.1 x = 0
    · rw [cre_zero x _ _ h, sum_eq_zero]
      intro m _
      rw [if_neg]
      intro h1
      have := congrFun h1 x
      simp [h, hxy] at this
    · obtain ⟨k, hk⟩ := split_at n.1 x h
      have hs : ∑ z, (k + Pi.single y 1 : V → ℕ) z = N := by
        have := n.2
        rw [hk] at this
        simpa [sum_add_distrib] using this
      rw [sum_eq_single ⟨k + Pi.single y 1, hs⟩]
      · rw [hk, if_pos (add_right_comm _ _ _), cre_add, ann, ← mul_assoc, ← Complex.ofReal_mul]
        congr 2
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        simp [hxy]
        ring
      · intro m _ hm
        rw [if_neg]
        intro h1
        refine hm (Subtype.ext ?_)
        rw [hk, add_right_comm] at h1
        exact (add_right_cancel h1).symm
      · simp
  have h1 : ∀ m : Conf V N, (BoseHubbard.ham t v U N n m : ℂ) * ψ m.1
      = (if n = m then (∑ x, ((v x * n.1 x + U x * n.1 x * (n.1 x - 1) / 2 : ℝ) : ℂ)) * ψ m.1 else 0)
        - ∑ x, ∑ y, if x ≠ y then (t x y : ℂ) * (if n.1 + Pi.single y 1 = m.1 + Pi.single x 1 then ((√((m.1 y : ℝ) * (m.1 x + 1)) : ℝ) : ℂ) * ψ m.1 else 0) else 0 := by
    intro m
    rw [BoseHubbard.ham, Complex.ofReal_sub, sub_mul]
    congr 1
    · split_ifs <;> simp
    · rw [Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun y _ => ?_
      by_cases hxy : x = y
      · simp [hxy]
      · by_cases h2 : n.1 + Pi.single y 1 = m.1 + Pi.single x 1
        · rw [if_pos ⟨hxy, h2⟩, if_pos hxy, if_pos h2]; push_cast; ring
        · rw [if_neg fun h' => h2 h'.2, if_pos hxy, if_neg h2]; simp
  simp only [h1]
  rw [sum_sub_distrib, sum_ite_eq, if_pos (mem_univ _)]
  have h2 : ∑ m : Conf V N, ∑ x, ∑ y, (if x ≠ y then (t x y : ℂ) * (if n.1 + Pi.single y 1 = m.1 + Pi.single x 1 then ((√((m.1 y : ℝ) * (m.1 x + 1)) : ℝ) : ℂ) * ψ m.1 else 0) else 0)
      = ∑ x, ∑ y, if x ≠ y then (t x y : ℂ) * cre x (ann y ψ) n.1 else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    by_cases hxy : x ≠ y
    · simp only [if_pos hxy]
      rw [hop x y hxy, mul_sum]
    · simp only [if_neg hxy, sum_const_zero]
  rw [h2, hamil]
  have h3 : (∑ x, ((v x * n.1 x + U x * n.1 x * (n.1 x - 1) / 2 : ℝ) : ℂ)) * ψ n.1
      = ∑ x, (v x : ℂ) * nop x ψ n.1 + ∑ x, ((U x / 2 : ℝ) : ℂ) * nop x (fun k => nop x ψ k - ψ k) n.1 := by
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [nop_apply, nop_apply, nop_apply]; push_cast; ring
  rw [h3]; ring

/-- `H` does not leave the sector. -/
theorem hamil_sec (t : V → V → ℝ) (v U : V → ℝ) (N : ℕ) (ψ : Wave V) (h : InSec N ψ) : InSec N (hamil t v U ψ) := by
  obtain ⟨f, rfl⟩ := wv_surj N ψ h
  intro n hn
  have h0 : ∀ x, nop x (wv f) n = 0 := fun x => by rw [nop_apply, h n hn, mul_zero]
  have h1 : ∀ x y, cre x (ann y (wv f)) n = 0 := by
    intro x y
    by_cases hx : n x = 0
    · exact cre_zero x _ n hx
    · obtain ⟨k, hk⟩ := split_at n x hx
      rw [hk, cre_add, ann, h (k + Pi.single y 1) fun h2 => hn ?_]
      · simp
      · rw [← h2, hk]; simp [sum_add_distrib]
  rw [hamil, sum_eq_zero fun x _ => sum_eq_zero fun y _ => by rw [h1]; simp, sum_eq_zero fun x _ => by rw [h0]; simp,
    sum_eq_zero fun x _ => by rw [nop_apply, h0, h n hn]; simp]
  simp

/-- A vector on the configurations as a wave function. -/
noncomputable def ext (N : ℕ) (φ : Conf V N → ℝ) : Wave V := fun n => if h : ∑ x, n x = N then (φ ⟨n, h⟩ : ℂ) else 0

theorem ext_val (N : ℕ) (φ : Conf V N → ℝ) (n : Conf V N) : ext N φ n.1 = φ n := by rw [ext, dif_pos n.2]
theorem ext_sec (N : ℕ) (φ : Conf V N → ℝ) : InSec N (ext N φ) := fun n hn => dif_neg hn

theorem ext_eig (t : V → V → ℝ) (v U : V → ℝ) (N : ℕ) (φ : Conf V N → ℝ) (e : ℝ) (h : (BoseHubbard.ham t v U N).mulVec φ = e • φ) :
    hamil t v U (ext N φ) = fun n => (e : ℂ) * ext N φ n := by
  funext n
  by_cases hn : ∑ x, n x = N
  · have h1 := ham_act t v U N (ext N φ) ⟨n, hn⟩
    have h2 := congrFun h ⟨n, hn⟩
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    rw [h1, show ext N φ n = φ ⟨n, hn⟩ from ext_val N φ ⟨n, hn⟩, ← Complex.ofReal_mul, ← h2, Complex.ofReal_sum]
    exact sum_congr rfl fun m _ => by rw [ext_val, Complex.ofReal_mul]
  · rw [hamil_sec t v U N _ (ext_sec N φ) n hn, ext_sec N φ n hn, mul_zero]

/-- The eigenvalues of the real matrix `ham` are the eigenvalues of `H` on complex wave functions. -/
theorem eig_ham (t : V → V → ℝ) (v U : V → ℝ) (N : ℕ) :
    EigSet t v U N = {e : ℝ | ∃ φ : Conf V N → ℝ, φ ≠ 0 ∧ (BoseHubbard.ham t v U N).mulVec φ = e • φ} := by
  ext e
  constructor
  · rintro ⟨ψ, h0, h1, h2⟩
    have h3 : ∀ n : Conf V N, ∑ m : Conf V N, (BoseHubbard.ham t v U N n m : ℂ) * ψ m.1 = (e : ℂ) * ψ n.1 := fun n => by rw [← ham_act, h2]
    by_cases hr : (fun n : Conf V N => (ψ n.1).re) = 0
    · refine ⟨fun n => (ψ n.1).im, fun hi => h0 (funext fun n => ?_), funext fun n => ?_⟩
      · by_cases hn : ∑ x, n x = N
        · exact Complex.ext (congrFun hr ⟨n, hn⟩) (congrFun hi ⟨n, hn⟩)
        · exact h1 n hn
      · have := congrArg Complex.im (h3 n)
        simpa [Matrix.mulVec, dotProduct, Complex.im_sum] using this
    · refine ⟨fun n => (ψ n.1).re, hr, funext fun n => ?_⟩
      have := congrArg Complex.re (h3 n)
      simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using this
  · rintro ⟨φ, h0, h1⟩
    refine ⟨ext N φ, fun h => h0 (funext fun n => ?_), ext_sec N φ, ext_eig t v U N φ e h1⟩
    change φ n = 0
    have h2 : (φ n : ℂ) = 0 := (ext_val N φ n).symm.trans (congrFun h n.1)
    exact_mod_cast h2

/-- **`energy` is the lowest eigenvalue `E(N)`** on complex wave functions. -/
theorem energy_eq [Nonempty V] (t : V → V → ℝ) (v U : V → ℝ) (hs : ∀ x y, t x y = t y x) (h0 : ∀ x y, 0 ≤ t x y) (N : ℕ) :
    IsLeast (EigSet t v U N) (BoseHubbard.energy t v U N) := by
  rw [eig_ham]; exact BoseHubbard.energy_isLeast t v U hs h0 N

/-- **Theorem 2, second inequality** (finite `U`, no assumption on the graph). -/
theorem convex [Nonempty V] (t : V → V → ℝ) (v U : V → ℝ) (hs : ∀ x y, t x y = t y x) (h0 : ∀ x y, 0 ≤ t x y) (hU : ∀ x, 0 ≤ U x) (N : ℕ) (hN : 1 ≤ N)
    (Em E Ep : ℝ) (hm : IsLeast (EigSet t v U (N - 1)) Em) (hE : IsLeast (EigSet t v U N) E) (hp : IsLeast (EigSet t v U (N + 1)) Ep) :
    2 * E ≤ Ep + Em := by
  have := BoseHubbard.energy_convex t v U hs h0 hU N hN
  rwa [(energy_eq t v U hs h0 _).unique hm, (energy_eq t v U hs h0 _).unique hE, (energy_eq t v U hs h0 _).unique hp] at this

/-- There is a ground state. -/
theorem ground_ex [Nonempty V] (t : V → V → ℝ) (v U : V → ℝ) (h : Hyp t U) (N : ℕ) : ∃ E ψ, IsGround t v U N E ψ := by
  obtain ⟨ψ, h1, h2, h3, -⟩ := (h.model.bh v).exists_pos_ground N
  have h4 : IsLeast (EigSet t v U N) ((h.model.bh v).E N) := by
    rw [eig_eq, Laws.eigen_eq h.model]; exact (h.model.bh v).E_least N
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial V ℂ, f = ψ := ⟨ψ, rfl⟩
  have h5 : Laws.Has N f := by rw [hf]; exact (Laws.has_iff N ψ).mp h1
  have h6 : Laws.Ham (td t) v U f = MvPolynomial.C (((h.model.bh v).E N : ℝ) : ℂ) * f := by rw [hf]; exact (Laws.eig_iff h.model ψ _).mp h3
  have h7 : Laws.IP f f = 1 := by
    have h8 : Laws.IP (V := V) ψ ψ = 1 := by rw [← Laws.ip_eq, inner_self_eq_norm_sq_to_K, h2]; norm_num
    rw [hf]; exact h8
  refine ⟨_, wv f, h4, (sec_iff N f).mpr h5, by rw [← ip_eq N f f h5, h7], ?_⟩
  rw [← wv_ham, h6, MvPolynomial.C_mul', map_smul]; rfl

theorem ham_herm (t : V → V → ℝ) (v U : V → ℝ) (hs : ∀ x y, t x y = t y x) (N : ℕ) : (BoseHubbard.ham t v U N).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simpa using BoseConvex.ham_symm t v U hs N j i

/-- **Theorem 2, first inequality, with multiplicities** (finite `U`). `λ_i` are the eigenvalues of the matrix `H_N`, counted with multiplicity (one for each configuration). Any two of them
have a sum larger than `E(N + 1) + E(N - 1)`. For the two lowest ones this is `E'(N) + E(N) > E(N + 1) + E(N - 1)`. -/
theorem gaps_mult [Nonempty V] (t : V → V → ℝ) (v U : V → ℝ) (h : Hyp t U) (N : ℕ) (hN : 1 ≤ N) (i j : Conf V N) (hij : i ≠ j) :
    BoseHubbard.energy t v U (N + 1) + BoseHubbard.energy t v U (N - 1)
      < (ham_herm t v U h.symm N).eigenvalues i + (ham_herm t v U h.symm N).eigenvalues j := by
  set hH := ham_herm t v U h.symm N
  have hE := energy_eq t v U h.symm h.nonneg N
  have vec : ∀ i : Conf V N, (BoseHubbard.ham t v U N).mulVec (hH.eigenvectorBasis i) = hH.eigenvalues i • (⇑(hH.eigenvectorBasis i) : Conf V N → ℝ) :=
    fun i => hH.mulVec_eigenvectorBasis i
  have ne : ∀ i : Conf V N, (⇑(hH.eigenvectorBasis i) : Conf V N → ℝ) ≠ 0 := fun i h0 =>
    hH.eigenvectorBasis.orthonormal.ne_zero i (by ext n; exact congrFun h0 n)
  have mem : ∀ i, hH.eigenvalues i ∈ EigSet t v U N := fun i => by rw [eig_ham]; exact ⟨_, ne i, vec i⟩
  have g : ∀ k, hH.eigenvalues k ≠ BoseHubbard.energy t v U N →
      BoseHubbard.energy t v U (N + 1) + BoseHubbard.energy t v U (N - 1) < hH.eigenvalues k + BoseHubbard.energy t v U N := fun k hk => by
    have := gaps t v U h N hN _ _ _ (energy_eq t v U h.symm h.nonneg (N - 1)) hE (energy_eq t v U h.symm h.nonneg (N + 1)) _ (mem k) hk
    linarith
  by_cases h1 : hH.eigenvalues i = BoseHubbard.energy t v U N
  · by_cases h2 : hH.eigenvalues j = BoseHubbard.energy t v U N
    · exfalso
      have a1 := ext_eig t v U N _ _ (vec i)
      have a2 := ext_eig t v U N _ _ (vec j)
      rw [h1] at a1
      rw [h2] at a2
      have nz : ∀ i : Conf V N, ext N (⇑(hH.eigenvectorBasis i) : Conf V N → ℝ) ≠ 0 := fun i h0 => ne i (funext fun n => by
        change (hH.eigenvectorBasis i) n = 0
        have h2 : (((hH.eigenvectorBasis i) n : ℝ) : ℂ) = 0 := (ext_val N _ n).symm.trans (congrFun h0 n.1)
        exact_mod_cast h2)
      obtain ⟨r, hr⟩ := simple t v U h N _ hE _ _ (ext_sec N _) (ext_sec N _) (nz j) a1 a2
      have h3 : ∀ n, ((hH.eigenvectorBasis i n : ℝ) : ℂ) = r * (hH.eigenvectorBasis j n : ℝ) := fun n => by
        have := congrFun hr n.1
        rwa [ext_val, ext_val] at this
      have o1 : ∑ n, hH.eigenvectorBasis i n * hH.eigenvectorBasis j n = 0 := by
        have : inner ℝ (hH.eigenvectorBasis i) (hH.eigenvectorBasis j) = 0 := hH.eigenvectorBasis.orthonormal.2 hij
        rw [PiLp.inner_apply] at this
        simpa [mul_comm] using this
      have o2 : ∑ n, hH.eigenvectorBasis j n * hH.eigenvectorBasis j n = 1 := by
        have := hH.eigenvectorBasis.orthonormal.1 j
        have h4 := real_inner_self_eq_norm_sq (hH.eigenvectorBasis j)
        rw [this, PiLp.inner_apply] at h4
        simpa [← sq] using h4
      have o3 : r = 0 := by
        have e1 : ((∑ n, hH.eigenvectorBasis i n * hH.eigenvectorBasis j n : ℝ) : ℂ) = r * ((∑ n, hH.eigenvectorBasis j n * hH.eigenvectorBasis j n : ℝ) : ℂ) := by
          push_cast; rw [mul_sum]; exact sum_congr rfl fun n _ => by rw [h3 n]; ring
        rw [o1, o2] at e1; simpa using e1.symm
      refine ne i (funext fun n => ?_)
      change (hH.eigenvectorBasis i) n = 0
      have := h3 n
      rw [o3, zero_mul] at this
      exact_mod_cast this
    · have := g j h2; rw [h1]; linarith
  · have h3 := g i h1
    have h4 : BoseHubbard.energy t v U N ≤ hH.eigenvalues j := hE.2 (mem j)
    linarith

/-! ## Tests with numbers -/

/-- No particle: the only eigenvalue is `0`. -/
theorem no_particle (t : V → V → ℝ) (v U : V → ℝ) : EigSet t v U 0 = {0} := by
  ext e
  have hz : ∀ ψ : Wave V, hamil t v U ψ 0 = 0 := fun ψ => by
    simp [hamil, nop, cre]
  constructor
  · rintro ⟨ψ, h0, h1, h2⟩
    have h3 := congrFun h2 0
    rw [hz] at h3
    have h4 : ψ 0 ≠ 0 := fun h4 => h0 (funext fun n => by
      by_cases hn : ∑ x, n x = 0
      · rw [show n = 0 from funext fun x => (sum_eq_zero_iff.mp hn) x (mem_univ x), h4]; rfl
      · exact h1 n hn)
    have := (mul_eq_zero.mp h3.symm).resolve_right h4
    exact_mod_cast this
  · rintro rfl
    refine ⟨fun n => if n = 0 then 1 else 0, fun h => by simpa using congrFun h 0, fun n hn => if_neg ?_, funext fun n => ?_⟩
    · rintro rfl; simp at hn
    · by_cases hn : n = 0
      · rw [hn, hz]; simp
      · have := hamil_sec t v U 0 (fun n => if n = 0 then 1 else 0) (fun n hn => if_neg (by rintro rfl; simp at hn)) n
          (fun h => hn (funext fun x => (sum_eq_zero_iff.mp h) x (mem_univ x)))
        rw [this]; simp

/-- One site: `E(N) = v N + U N (N - 1) / 2`, and there is no other eigenvalue. -/
theorem one_site (t : Unit → Unit → ℝ) (v U : Unit → ℝ) (N : ℕ) : EigSet t v U N = {v () * N + U () * N * (N - 1) / 2} := by
  have hh : ∀ (ψ : Wave Unit) n, hamil t v U ψ n = ((v () * n () + U () * n () * (n () - 1) / 2 : ℝ) : ℂ) * ψ n := fun ψ n => by
    simp only [hamil, univ_unique, sum_singleton, nop_apply]
    simp; ring
  ext e
  constructor
  · rintro ⟨ψ, h0, h1, h2⟩
    obtain ⟨n, hn⟩ := Function.ne_iff.mp h0
    have h3 : n () = N := by by_contra h; exact hn (h1 n (by simpa using h))
    have h4 := congrFun h2 n
    rw [hh, h3] at h4
    have := mul_right_cancel₀ hn h4
    exact Set.mem_singleton_iff.mpr (Complex.ofReal_injective this).symm
  · rintro rfl
    refine ⟨fun n => if n () = N then 1 else 0, fun h => by simpa using congrFun h fun _ => N, fun n hn => if_neg (by simpa using hn), funext fun n => ?_⟩
    rw [hh]
    by_cases h : n () = N
    · simp only [h, if_true]
    · simp [h]

/-- Two sites, two particles: `⟨2,0| H |1,1⟩ = -√2 t`, `⟨1,1| H |1,1⟩ = v_0 + v_1`, `⟨2,0| H |2,0⟩ = 2 v_0 + U_0`. -/
theorem two_sites (t : Fin 2 → Fin 2 → ℝ) (v U : Fin 2 → ℝ) :
    hamil t v U (fun n => if n = ![1, 1] then 1 else 0) ![2, 0] = -((√2 : ℝ) : ℂ) * t 0 1 ∧
    hamil t v U (fun n => if n = ![1, 1] then 1 else 0) ![1, 1] = v 0 + v 1 ∧
    hamil t v U (fun n => if n = ![2, 0] then 1 else 0) ![2, 0] = 2 * v 0 + U 0 := by
  have a : (![2, 0] : Fin 2 → ℕ) = ![1, 0] + Pi.single 0 1 := by ext i; fin_cases i <;> simp
  have b : (![1, 1] : Fin 2 → ℕ) = ![1, 0] + Pi.single 1 1 := by ext i; fin_cases i <;> simp
  have c : (![1, 1] : Fin 2 → ℕ) = ![0, 1] + Pi.single 0 1 := by ext i; fin_cases i <;> simp
  have n1 : (![2, 0] : Fin 2 → ℕ) ≠ ![1, 1] := fun h => by simpa using congrFun h 0
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ∀ ψ : Wave (Fin 2), cre 0 (ann 1 ψ) ![2, 0] = ((√2 : ℝ) : ℂ) * ψ ![1, 1] := fun ψ => by
      rw [a, cre_add, ann, ← b]; norm_num
    have h2 : ∀ ψ : Wave (Fin 2), cre 1 (ann 0 ψ) ![2, 0] = 0 := fun ψ => cre_zero _ _ _ (by simp)
    simp only [hamil, Fin.sum_univ_two, h1, h2, nop_apply]
    simp [n1]; ring
  · have h1 : ∀ ψ : Wave (Fin 2), cre 0 (ann 1 ψ) ![1, 1] = ((√2 : ℝ) : ℂ) * ψ ![0, 2] := fun ψ => by
      rw [c, cre_add, ann, show (![0, 1] + Pi.single 1 1 : Fin 2 → ℕ) = ![0, 2] by ext i; fin_cases i <;> simp]; norm_num
    have h2 : ∀ ψ : Wave (Fin 2), cre 1 (ann 0 ψ) ![1, 1] = ((√2 : ℝ) : ℂ) * ψ ![2, 0] := fun ψ => by
      rw [b, cre_add, ann, ← a]; norm_num
    have n2 : (![0, 2] : Fin 2 → ℕ) ≠ ![1, 1] := fun h => by simpa using congrFun h 0
    simp only [hamil, Fin.sum_univ_two, h1, h2, nop_apply]
    simp [n1, n2]
  · have h1 : ∀ ψ : Wave (Fin 2), cre 0 (ann 1 ψ) ![2, 0] = ((√2 : ℝ) : ℂ) * ψ ![1, 1] := fun ψ => by
      rw [a, cre_add, ann, ← b]; norm_num
    have h2 : ∀ ψ : Wave (Fin 2), cre 1 (ann 0 ψ) ![2, 0] = 0 := fun ψ => cre_zero _ _ _ (by simp)
    simp only [hamil, Fin.sum_univ_two, h1, h2, nop_apply]
    simp [n1.symm]; ring

/-- Two sites, one particle: the eigenvalues are the zeros of `(v_0 - e)(v_1 - e) = t²`; for `v = 0` they are `±t`. -/
theorem two_sites_one (s : ℝ) (v U : Fin 2 → ℝ) : EigSet (fun _ _ => s) v U 1 = {e | (v 0 - e) * (v 1 - e) = s ^ 2} := by
  have h10 : ∀ ψ : Wave (Fin 2), hamil (fun _ _ => s) v U ψ ![1, 0] = -(s : ℂ) * ψ ![0, 1] + v 0 * ψ ![1, 0] := fun ψ => by
    have h1 : cre 0 (ann 1 ψ) ![1, 0] = ψ ![0, 1] := by
      rw [show (![1, 0] : Fin 2 → ℕ) = 0 + Pi.single 0 1 by ext i; fin_cases i <;> simp, cre_add, ann,
        show (0 + Pi.single 1 1 : Fin 2 → ℕ) = ![0, 1] by ext i; fin_cases i <;> simp]; simp
    have h2 : cre 1 (ann 0 ψ) ![1, 0] = 0 := cre_zero _ _ _ (by simp)
    simp only [hamil, Fin.sum_univ_two, h1, h2, nop_apply]
    simp
  have h01 : ∀ ψ : Wave (Fin 2), hamil (fun _ _ => s) v U ψ ![0, 1] = -(s : ℂ) * ψ ![1, 0] + v 1 * ψ ![0, 1] := fun ψ => by
    have h1 : cre 1 (ann 0 ψ) ![0, 1] = ψ ![1, 0] := by
      rw [show (![0, 1] : Fin 2 → ℕ) = 0 + Pi.single 1 1 by ext i; fin_cases i <;> simp, cre_add, ann,
        show (0 + Pi.single 0 1 : Fin 2 → ℕ) = ![1, 0] by ext i; fin_cases i <;> simp]; simp
    have h2 : cre 0 (ann 1 ψ) ![0, 1] = 0 := cre_zero _ _ _ (by simp)
    simp only [hamil, Fin.sum_univ_two, h1, h2, nop_apply]
    simp
  have two : ∀ n : Fin 2 → ℕ, ∑ x, n x = 1 → n = ![1, 0] ∨ n = ![0, 1] := fun n hn => by
    rw [Fin.sum_univ_two] at hn
    rcases (by omega : (n 0 = 1 ∧ n 1 = 0) ∨ (n 0 = 0 ∧ n 1 = 1)) with h | h
    · left; ext i; fin_cases i <;> simp [h]
    · right; ext i; fin_cases i <;> simp [h]
  ext e
  constructor
  · rintro ⟨ψ, h0, h1, h2⟩
    have e1 := congrFun h2 ![1, 0]
    have e2 := congrFun h2 ![0, 1]
    rw [h10] at e1
    rw [h01] at e2
    have k1 : (((v 0 : ℂ) - e) * (v 1 - e) - s ^ 2) * ψ ![1, 0] = 0 := by linear_combination ((v 1 : ℂ) - e) * e1 + s * e2
    have k2 : (((v 0 : ℂ) - e) * (v 1 - e) - s ^ 2) * ψ ![0, 1] = 0 := by linear_combination ((v 0 : ℂ) - e) * e2 + s * e1
    have h3 : ((v 0 : ℂ) - e) * (v 1 - e) - s ^ 2 = 0 := by
      by_contra h3
      refine h0 (funext fun n => ?_)
      by_cases hn : ∑ x, n x = 1
      · rcases two n hn with rfl | rfl
        · exact (mul_eq_zero.mp k1).resolve_left h3
        · exact (mul_eq_zero.mp k2).resolve_left h3
      · exact h1 n hn
    change (v 0 - e) * (v 1 - e) = s ^ 2
    have h4 : (((v 0 - e) * (v 1 - e) : ℝ) : ℂ) = ((s ^ 2 : ℝ) : ℂ) := by push_cast; linear_combination h3
    exact_mod_cast h4
  · intro he
    have he : (v 0 - e) * (v 1 - e) = s ^ 2 := he
    have hc : ((v 0 : ℂ) - e) * (v 1 - e) = (s : ℂ) ^ 2 := by exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) he
    have ne : (![1, 0] : Fin 2 → ℕ) ≠ ![0, 1] := fun h => by simpa using congrFun h 0
    have mk : ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) → -(s : ℂ) * b + v 0 * a = e * a → -(s : ℂ) * a + v 1 * b = e * b → e ∈ EigSet (fun _ _ => s) v U 1 := by
      intro a b hab e1 e2
      set ψ : Wave (Fin 2) := fun n => if n = ![1, 0] then a else if n = ![0, 1] then b else 0 with hψ
      have p1 : ψ ![1, 0] = a := by simp [hψ]
      have p2 : ψ ![0, 1] = b := by simp [hψ, ne.symm]
      have hsec : InSec 1 ψ := fun n hn => by
        rw [hψ]
        have q1 : n ≠ ![1, 0] := by rintro rfl; simp at hn
        have q2 : n ≠ ![0, 1] := by rintro rfl; simp at hn
        simp [q1, q2]
      refine ⟨ψ, fun h => ?_, hsec, funext fun n => ?_⟩
      · rcases hab with h1 | h1
        · exact h1 (by rw [← p1, h]; rfl)
        · exact h1 (by rw [← p2, h]; rfl)
      · by_cases hn : ∑ x, n x = 1
        · rcases two n hn with rfl | rfl
          · rw [h10, p1, p2, e1]
          · rw [h01, p1, p2, e2]
        · rw [hamil_sec _ v U 1 ψ hsec n hn, hsec n hn, mul_zero]
    by_cases hs : (s : ℂ) = 0
    · rw [hs] at hc
      rcases mul_eq_zero.mp (hc.trans (by simp)) with h | h
      · exact mk 1 0 (Or.inl one_ne_zero) (by linear_combination h) (by rw [hs]; ring)
      · exact mk 0 1 (Or.inr one_ne_zero) (by rw [hs]; ring) (by linear_combination h)
    · exact mk s (v 0 - e) (Or.inl hs) (by ring) (by linear_combination hc)

/-- The hypotheses can be satisfied, and the conclusions are not empty: two sites, `t = 1`, `U = 3`: `E(0) = 0`, `E(1) = -1`, `E(2) = -1`. -/
theorem hyp_two : Hyp (fun _ _ : Fin 2 => 1) (fun _ => 3) where
  symm _ _ := rfl
  nonneg _ _ := zero_le_one
  conn := by
    have : SimpleGraph.fromRel (fun _ _ : Fin 2 => (0 : ℝ) < 1) = ⊤ := by ext a b; simp
    rw [this]; exact SimpleGraph.connected_top
  rep _ := by norm_num

end Occupation
