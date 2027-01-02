import Handover.OneCut
import Handover.Ladder

/-! The device that reaches the constant `c n`.  Basis states `|a⟩_A |k⟩_S |j⟩_I`.  With `m` quanta in the input the
device turns `|k⟩_S |m⟩_I` into `|0⟩ |m + k⟩_B`; `sg` is this rule, completed to a permutation of the basis that
conserves `k + j`. -/

open scoped InnerProductSpace

noncomputable section

namespace Handover

abbrev Xn (n : ℕ) : Type := ℕ × Fin (n + 1) × ℕ

def sg (n m : ℕ) (w : Fin (n + 1) × ℕ) : Fin (n + 1) × ℕ :=
  if w.2 = m then (0, m + w.1) else
    if h : (w.1 : ℕ) = 0 ∧ m < w.2 ∧ w.2 ≤ m + n then (⟨w.2 - m, by omega⟩, m) else w

lemma sg_m (n m : ℕ) (k : Fin (n + 1)) : sg n m (k, m) = (0, m + k) := by simp [sg]

lemma sg_0 (n m k : ℕ) (h0 : 0 < k) (hk : k ≤ n) : sg n m (0, m + k) = (⟨k, by omega⟩, m) := by
  have h1 : ¬ (m + k = m) := by omega
  have h2 : ((0 : Fin (n + 1)) : ℕ) = 0 ∧ m < m + k ∧ m + k ≤ m + n := ⟨rfl, by omega, by omega⟩
  simp only [sg, if_neg h1, dif_pos h2]
  exact Prod.ext (Fin.ext (by simp)) rfl

lemma sg_sg (n m : ℕ) (w : Fin (n + 1) × ℕ) : sg n m (sg n m w) = w := by
  obtain ⟨k, j⟩ := w
  by_cases h1 : j = m
  · subst h1
    rw [sg_m]
    rcases Nat.eq_zero_or_pos (k : ℕ) with h | h
    · have : k = 0 := Fin.ext h
      subst this; exact sg_m n j 0
    · rw [sg_0 n j k h (by omega)]
  · by_cases h2 : (k : ℕ) = 0 ∧ m < j ∧ j ≤ m + n
    · have e : sg n m (k, j) = (⟨j - m, by omega⟩, m) := by simp only [sg, if_neg h1, dif_pos h2]
      rw [e, sg_m]
      exact Prod.ext (Fin.ext (by simp [h2.1])) (by simp only; omega)
    · have e : sg n m (k, j) = (k, j) := by simp only [sg, if_neg h1, dif_neg h2]
      rw [e, e]

lemma sg_total (n m : ℕ) (w : Fin (n + 1) × ℕ) : ((sg n m w).1 : ℕ) + (sg n m w).2 = w.1 + w.2 := by
  unfold sg
  split_ifs with h1 h2
  · simp [h1]; omega
  · simp only; omega
  · rfl

/-- Photons of `A`. -/
def ladA (n : ℕ) : Ladder (Xn n) where
  L x := x.1
  u x := (x.1 + 1, x.2)
  d x := (x.1 - 1, x.2)
  Lu _ := rfl
  du _ := rfl
  ud x h := Prod.ext (Nat.sub_add_cancel h) rfl

/-- Photons of `B`: those of the second factor after the device has acted. -/
def ladB (n m : ℕ) : Ladder (Xn n) where
  L x := (sg n m x.2).2
  u x := (x.1, sg n m ((sg n m x.2).1, (sg n m x.2).2 + 1))
  d x := (x.1, sg n m ((sg n m x.2).1, (sg n m x.2).2 - 1))
  Lu x := by simp only [sg_sg]
  du x := by simp only [sg_sg, Nat.add_sub_cancel, Prod.mk.eta]
  ud x h := by simp only [sg_sg, Nat.sub_add_cancel h, Prod.mk.eta]

lemma ladB_total (n m : ℕ) (x : Xn n) :
    ((((ladB n m).u x).2.1 : ℕ) : ℤ) + ((ladB n m).u x).2.2 = ((x.2.1 : ℕ) : ℤ) + x.2.2 + 1 := by
  have h1 := sg_total n m ((sg n m x.2).1, (sg n m x.2).2 + 1)
  have h2 := sg_total n m x.2
  simp only [ladB]
  simp only at h1
  omega

lemma coord_zero {X : Type} (p : X → Prop) [DecidablePred p] (h : ∀ x, ¬ p x) : coord p = 0 := by
  ext φ x; rw [coord_apply, if_neg (h x)]; rfl

lemma total_coord (n : ℕ) (M : ℤ) :
    total (fun k => coord fun x : Xn n => x.2.1 = k) (fun j => coord fun x : Xn n => (x.2.2 : ℤ) = j) M
      = coord fun x : Xn n => ((x.2.1 : ℕ) : ℤ) + x.2.2 = M := by
  ext φ x
  rw [total, sum_apply, coord_apply, Finset.sum_eq_single x.2.1]
  · rw [coord_mul]
    exact if_congr ⟨fun h => by omega, fun h => ⟨rfl, by omega⟩⟩ rfl rfl
  · intro k _ hk
    rw [coord_mul, if_neg fun h => hk h.1.symm]
  · simp

/-- The cut of the device. -/
def devCut (n m : ℕ) : Cut n (Space n) where
  A := (ladA n).mode
  B := (ladB n m).mode
  P k := coord fun x : Xn n => x.2.1 = k
  Q j := coord fun x : Xn n => (x.2.2 : ℤ) = j
  P_proj _ := coord_proj _
  P_orth j k h := by
    ext φ x
    rw [coord_mul, if_neg fun e => h (e.1.symm.trans e.2)]; rfl
  P_sum := by
    ext φ x
    rw [sum_apply, Finset.sum_eq_single x.2.1]
    · rw [coord_apply, if_pos rfl]; rfl
    · intro k _ hk; rw [coord_apply, if_neg fun h => hk h.symm]
    · simp
  Q_proj _ := coord_proj _
  Q_orth j k h := by
    ext φ x
    rw [coord_mul, if_neg fun e => h (e.1.symm.trans e.2)]; rfl
  P_Q k j := by
    show _ * _ = _ * _
    ext φ x
    rw [coord_mul, coord_mul]; exact if_congr and_comm rfl rfl
  A_P _ := (ladA n).commutes _ fun _ => Iff.rfl
  A_Q _ := (ladA n).commutes _ fun _ => Iff.rfl
  A_B x y hx hx' hy hy' :=
    Ladder.commute (ladA n) (ladB n m) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ⟨x, hx⟩ ⟨y, hy⟩
  charge M φ := by
    rw [total_coord, total_coord]
    refine ⟨coord_fin _ φ.2, ?_⟩
    ext x
    show ((√((ladB n m).L x + 1) : ℝ) : ℂ) * (if (((((ladB n m).u x).2.1 : ℕ) : ℤ) + ((ladB n m).u x).2.2 = M)
        then (φ : L2 (Xn n)) ((ladB n m).u x) else 0)
      = if (((x.2.1 : ℕ) : ℤ) + x.2.2 = M - 1) then ((√((ladB n m).L x + 1) : ℝ) : ℂ)
        * (φ : L2 (Xn n)) ((ladB n m).u x) else 0
    have h := ladB_total n m x
    by_cases e : ((x.2.1 : ℕ) : ℤ) + x.2.2 = M - 1
    · rw [if_pos e, if_pos (by omega)]
    · rw [if_neg e, if_neg (by omega), mul_zero]

/-! ### The state -/

def D (n : ℕ) : ℝ := ∑ k : Fin (n + 1), s n k ^ 2

lemma D_pos (n : ℕ) : 0 < D n :=
  Finset.sum_pos (fun k _ => pow_pos (s_pos (Nat.lt_succ_iff.mp k.2)) 2) Finset.univ_nonempty

def amp (n k : ℕ) : ℝ := s n k / √(D n)

lemma amp_sq (n k : ℕ) : amp n k ^ 2 = s n k ^ 2 / D n := by rw [amp, div_pow, Real.sq_sqrt (D_pos n).le]

lemma sum_amp (n : ℕ) : ∑ k : Fin (n + 1), amp n k ^ 2 = 1 := by
  simp_rw [amp_sq]; rw [← Finset.sum_div]; exact div_self (D_pos n).ne'

lemma s_symm {n k : ℕ} (h : k ≤ n) : s n (n - k) = s n k := by
  rw [s, s, ← Real.sin_pi_sub]
  congr 1; push_cast [Nat.cast_sub h]; field_simp; ring

lemma mean_amp (n : ℕ) : ∑ k : Fin (n + 1), (k : ℝ) * amp n k ^ 2 = n / 2 := by
  have h : ∑ k : Fin (n + 1), (k : ℝ) * amp n k ^ 2 = ∑ k : Fin (n + 1), ((n : ℝ) - k) * amp n k ^ 2 := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.2
    have e : ((Fin.revPerm k : Fin (n + 1)) : ℕ) = n - k := by simp [Fin.val_rev]
    rw [e, amp_sq, amp_sq, s_symm hk, Nat.cast_sub hk]
  have h2 : ∑ k : Fin (n + 1), ((n : ℝ) - k) * amp n k ^ 2
      = n * ∑ k : Fin (n + 1), amp n k ^ 2 - ∑ k : Fin (n + 1), (k : ℝ) * amp n k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h2, sum_amp] at h; linarith

lemma corr_amp (n : ℕ) : ∑ k : Fin n, amp n k * amp n (k + 1) = c n := by
  have h := tel n fun k => s n k ^ 2
  have e1 : ∀ k : Fin n, s n (k + 1) / s n k * s n (k.castSucc : Fin (n + 1)) ^ 2 = s n k * s n (k + 1) := fun k => by
    have := (s_pos k.2.le).ne'
    simp only [Fin.val_castSucc]; field_simp
  have e2 : ∀ k : Fin n, s n k / s n (k + 1) * s n (k.succ : Fin (n + 1)) ^ 2 = s n k * s n (k + 1) := fun k => by
    have := (s_pos k.2).ne'
    simp only [Fin.val_succ]; field_simp
  simp only [e1, e2] at h
  have e3 : ∀ k : Fin n, amp n k * amp n (k + 1) = s n k * s n (k + 1) / D n := fun k => by
    rw [amp, amp, div_mul_div_comm, Real.mul_self_sqrt (D_pos n).le]
  simp_rw [e3]
  rw [← Finset.sum_div, div_eq_iff (D_pos n).ne', D]; linarith

def psi (n m : ℕ) (x : Xn n) : ℂ := if x.2.2 = m ∧ x.1 + x.2.1 = m + n then ((amp n x.2.1 : ℝ) : ℂ) else 0

/-- The basis states that occur: `m + n - k` photons in `A`, `k` quanta in the store, `m` in the input. -/
def pt (n m : ℕ) (k : Fin (n + 1)) : Xn n := (m + n - k, k, m)

lemma pt_inj (n m : ℕ) : Function.Injective (pt n m) := fun _ _ h => congrArg (fun x : Xn n => x.2.1) h

lemma psi_pt (n m : ℕ) (k : Fin (n + 1)) : psi n m (pt n m k) = ((amp n k : ℝ) : ℂ) :=
  if_pos ⟨rfl, by simp only [pt]; omega⟩

lemma psi_support (n m : ℕ) : Function.support (psi n m) ⊆ Set.range (pt n m) := by
  intro x hx
  have h : x.2.2 = m ∧ x.1 + x.2.1 = m + n := by
    by_contra e; exact hx (if_neg e)
  exact ⟨x.2.1, Prod.ext (by simp only [pt]; omega) (Prod.ext rfl h.1.symm)⟩

lemma psi_fin (n m : ℕ) : (Function.support (psi n m)).Finite := (Set.finite_range _).subset (psi_support n m)

lemma tsum_psi (n m : ℕ) (L : Xn n → ℝ) :
    ∑' x, L x * ‖ofFin (psi n m) (psi_fin n m) x‖ ^ 2 = ∑ k, L (pt n m k) * amp n k ^ 2 := by
  rw [← (pt_inj n m).tsum_eq, tsum_fintype]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [ofFin_apply, psi_pt, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · intro x hx
    exact psi_support n m fun e => hx (by simp [ofFin_apply, e])

lemma norm_sq_L2 {X : Type} (φ : L2 X) : ‖φ‖ ^ 2 = ∑' x, ‖φ x‖ ^ 2 := by
  have h' : ((‖φ‖ ^ 2 : ℝ) : ℂ) = ((∑' x, ‖φ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [sq_inner, lp.inner_eq_tsum, Complex.ofReal_tsum]
    exact tsum_congr fun x => (sq_inner _).symm
  exact Complex.ofReal_injective h'

lemma psi_norm (n m : ℕ) : ‖ofFin (psi n m) (psi_fin n m)‖ ^ 2 = 1 := by
  have h := tsum_psi n m fun _ => 1
  simp only [one_mul] at h
  rw [norm_sq_L2, h, sum_amp]

/-- The state of the device. -/
def devState (n m : ℕ) : State (devCut n m) Unit where
  Ψ _ := ofFin (psi n m) (psi_fin n m)
  inA _ := psi_fin n m
  inB _ := psi_fin n m
  norm := by
    have := hasSum_fintype fun _ : Unit => ‖ofFin (psi n m) (psi_fin n m)‖ ^ 2
    simpa [psi_norm] using this
  finA := summable_of_hasFiniteSupport (Set.toFinite _)
  finB := summable_of_hasFiniteSupport (Set.toFinite _)
  charge _ := ⟨m, by
    ext x
    show (if (x.2.2 : ℤ) = m then psi n m x else 0) = psi n m x
    by_cases e : x.2.2 = m
    · rw [if_pos (by exact_mod_cast e)]
    · rw [if_neg (by exact_mod_cast e), psi, if_neg fun h => e h.1]⟩

lemma dev_NA (n m : ℕ) : (devState n m).NA = m + n / 2 := by
  rw [State.NA, tsum_fintype, Fintype.sum_unique]
  refine ((ladA n).norm_a _).trans ((tsum_psi n m _).trans ?_)
  have e : ∀ k : Fin (n + 1), (((ladA n).L (pt n m k) : ℕ) : ℝ) * amp n k ^ 2
      = ((m : ℝ) + n) * amp n k ^ 2 - k * amp n k ^ 2 := fun k => by
    simp only [ladA, pt]
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_amp, mean_amp]; ring

lemma dev_NB (n m : ℕ) : (devState n m).NB = m + n / 2 := by
  rw [State.NB, tsum_fintype, Fintype.sum_unique]
  refine ((ladB n m).norm_a _).trans ((tsum_psi n m _).trans ?_)
  have e : ∀ k : Fin (n + 1), (((ladB n m).L (pt n m k) : ℕ) : ℝ) * amp n k ^ 2
      = (m : ℝ) * amp n k ^ 2 + k * amp n k ^ 2 := fun k => by
    simp only [ladB, pt, sg_m]
    push_cast; ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_amp, mean_amp]; ring

/-- The basis states that carry the coherence. -/
def ps (n m : ℕ) (k : Fin n) : Xn n := (m + n - k - 1, k.castSucc, m)

lemma dev_coh (n m : ℕ) : (devState n m).coh
    = ((∑ k : Fin n, √((m + n - k : ℝ)) * √((m + k + 1 : ℝ)) * (amp n k * amp n (k + 1)) : ℝ) : ℂ) := by
  have uB : ∀ k : Fin n, (ladB n m).u (ps n m k) = pt n m k.succ := fun k => by
    have e := sg_0 n m (k + 1) (by omega) k.2
    simp only [ladB, ps, sg_m, pt, Fin.val_castSucc]
    rw [add_assoc, e]
    exact Prod.ext (by simp only [Fin.val_succ]; omega) rfl
  have uA : ∀ k : Fin n, (ladA n).u (ps n m k) = pt n m k.castSucc := fun k => by
    refine Prod.ext ?_ rfl
    simp only [ladA, ps, pt, Fin.val_castSucc]; omega
  have inj : Function.Injective (ps n m) := fun a b h =>
    Fin.castSucc_injective n (congrArg (fun x : Xn n => x.2.1) h)
  rw [State.coh, tsum_fintype, Fintype.sum_unique]
  refine (lp.inner_eq_tsum _ _).trans ?_
  rw [← inj.tsum_eq, tsum_fintype, Complex.ofReal_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have a1 : ((devCut n m).A.a ⟨(devState n m).Ψ default, (devState n m).inA default⟩ : Space n) (ps n m k)
        = ((√((m + n - k : ℝ)) : ℝ) : ℂ) * ((amp n k : ℝ) : ℂ) := by
      refine ((ladA n).a_apply _ _).trans ?_
      rw [uA]
      refine congrArg₂ _ ?_ (psi_pt n m _)
      have : (((ladA n).L (ps n m k) : ℕ) : ℝ) + 1 = m + n - k := by
        simp only [ladA, ps]
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]
    have b1 : ((devCut n m).B.a ⟨(devState n m).Ψ default, (devState n m).inB default⟩ : Space n) (ps n m k)
        = ((√((m + k + 1 : ℝ)) : ℝ) : ℂ) * ((amp n (k + 1) : ℝ) : ℂ) := by
      refine ((ladB n m).a_apply _ _).trans ?_
      rw [uB]
      refine congrArg₂ _ ?_ (psi_pt n m _)
      have : (((ladB n m).L (ps n m k) : ℕ) : ℝ) + 1 = m + k + 1 := by
        simp only [ladB, ps, sg_m, Fin.val_castSucc]; push_cast; ring
      rw [this]
    rw [a1, b1]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    push_cast; ring
  · intro x hx
    obtain ⟨a, k, j⟩ := x
    have hA : psi n m ((ladA n).u (a, k, j)) ≠ 0 := fun e => hx (by
      show ⟪((√((ladA n).L (a, k, j) + 1) : ℝ) : ℂ) * psi n m ((ladA n).u (a, k, j)),
        ((√((ladB n m).L (a, k, j) + 1) : ℝ) : ℂ) * psi n m ((ladB n m).u (a, k, j))⟫_ℂ = 0
      rw [e]; simp)
    have hB : psi n m ((ladB n m).u (a, k, j)) ≠ 0 := fun e => hx (by
      show ⟪((√((ladA n).L (a, k, j) + 1) : ℝ) : ℂ) * psi n m ((ladA n).u (a, k, j)),
        ((√((ladB n m).L (a, k, j) + 1) : ℝ) : ℂ) * psi n m ((ladB n m).u (a, k, j))⟫_ℂ = 0
      rw [e]; simp)
    have h1 : j = m ∧ a + 1 + k = m + n := by
      by_contra e; exact hA (if_neg e)
    obtain ⟨rfl, h2⟩ := h1
    have hk : (k : ℕ) < n := by
      by_contra hn
      have hk : (k : ℕ) = n := by omega
      have e : sg n j (0, j + k + 1) = (0, j + k + 1) := by
        have c1 : ¬ (j + (k : ℕ) + 1 = j) := by omega
        have c2 : ¬ (((0 : Fin (n + 1)) : ℕ) = 0 ∧ j < j + (k : ℕ) + 1 ∧ j + (k : ℕ) + 1 ≤ j + n) := by omega
        simp only [sg, if_neg c1, dif_neg c2]
      refine hB (if_neg fun h => ?_)
      have h3 := h.1
      simp only [ladB, sg_m, e] at h3
      omega
    exact ⟨⟨k, hk⟩, Prod.ext (by simp only [ps]; omega) rfl⟩

lemma dev_bound (n m : ℕ) (hn : 1 ≤ n) :
    c n * ((m + n / 2 : ℝ) + 1 / 2) * √(1 - ((n - 1) / (2 * (m + n / 2 : ℝ) + 1)) ^ 2) ≤ ‖(devState n m).coh‖ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [dev_coh, Complex.norm_real]
  refine le_trans ?_ (le_abs_self _)
  rw [← corr_amp n, mul_assoc, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  have a0 : 0 ≤ amp n k * amp n (k + 1) :=
    mul_nonneg (div_nonneg (s_pos k.2.le).le (Real.sqrt_nonneg _)) (div_nonneg (s_pos k.2).le (Real.sqrt_nonneg _))
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ a0
  have p : (0 : ℝ) < (m + n / 2 : ℝ) + 1 / 2 := by positivity
  rw [← Real.sqrt_mul (by linarith)]
  conv_lhs => rw [← Real.sqrt_sq p.le]
  rw [← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  have e : ((m + n / 2 : ℝ) + 1 / 2) ^ 2 * (1 - ((n - 1) / (2 * (m + n / 2 : ℝ) + 1)) ^ 2)
      = ((m + n / 2 : ℝ) + 1 / 2) ^ 2 - ((n - 1) / 2) ^ 2 := by
    have : 2 * (m + n / 2 : ℝ) + 1 = 2 * ((m + n / 2 : ℝ) + 1 / 2) := by ring
    rw [this]; field_simp
  rw [e]
  nlinarith [mul_nonneg hk0 (sub_nonneg.mpr hk)]

theorem device : Device := by
  intro n hn m
  refine ⟨devCut n m, devState n m, fun k φ x => coord_apply _ φ x, fun j φ x => coord_apply _ φ x,
    fun φ x => (ladA n).a_apply φ x, fun _ => ?_, dev_NA n m, dev_NB n m, dev_bound n m hn⟩
  obtain ⟨j, hj⟩ := (devState n m).charge ()
  ext x
  show (if (x.2.2 : ℤ) = m then psi n m x else 0) = psi n m x
  by_cases e : x.2.2 = m
  · rw [if_pos (by exact_mod_cast e)]
  · rw [if_neg (by exact_mod_cast e), psi, if_neg fun h => e h.1]

end Handover
