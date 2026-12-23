/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VZero.Three

/-! Squares.  `m_(k,D) = P0(R_k) c(R_k)^D Φ`, `F_(a,D) = ∑_k d(R_k)^a m_(k,D)`.  The Gram matrix of `Φ` and the `F_(a,D)` in normal order:
`<Φ,Φ>`, the weights of three particles, and four-body terms in the vectors `v_(d,e) = P0(Q) c(Q)^e m_(k,d)`, `Q = e_i+e_j+e_k-3e_l`.
The exchange of `k` and `l` is the reflection `Sc (e_k - e_l) (-1)`. -/

namespace VZero
open Finset Matrix
open scoped ComplexConjugate InnerProductSpace
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem cV_add (v w : ι → ℝ) (f : Fock ι) : cV (v + w) f = cV v f + cV w f := by
  simp only [cV_apply, Pi.add_apply]; push_cast; simp only [add_smul, sum_add_distrib]

/-- `Deg n f`: every `n`-fold derivative of `f` vanishes (degree less than `n`). -/
def Deg : ℕ → Fock ι → Prop
  | 0, f => f = 0
  | n + 1, f => ∀ v, Deg n (cV v f)

theorem Deg.zero (n : ℕ) : Deg n (0 : Fock ι) := by
  induction n with
  | zero => rfl
  | succ n ih => intro v; rw [map_zero]; exact ih
theorem Deg.succ {n : ℕ} : ∀ {f : Fock ι}, Deg n f → Deg (n + 1) f := by
  induction n with
  | zero => intro f h v; rw [show f = 0 from h, map_zero]; exact Deg.zero 0
  | succ n ih => intro f h v; exact ih (h v)
theorem Deg.mono {n m : ℕ} (h : n ≤ m) {f : Fock ι} (hf : Deg n f) : Deg m f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih.succ
theorem Deg.add {n : ℕ} : ∀ {f g : Fock ι}, Deg n f → Deg n g → Deg n (f + g) := by
  induction n with
  | zero => intro f g h1 h2; rw [show f = 0 from h1, show g = 0 from h2, add_zero]; exact Deg.zero 0
  | succ n ih => intro f g h1 h2 v; rw [map_add]; exact ih (h1 v) (h2 v)
theorem Deg.smul (r : ℂ) {n : ℕ} : ∀ {f : Fock ι}, Deg n f → Deg n (r • f) := by
  induction n with
  | zero => intro f h; rw [show f = 0 from h, smul_zero]; exact Deg.zero 0
  | succ n ih => intro f h v; rw [map_smul]; exact ih (h v)
theorem Deg.dF (x : ι) {n : ℕ} : ∀ {f : Fock ι}, Deg n f → Deg (n + 1) (dF x f) := by
  induction n with
  | zero => intro f h; rw [show f = 0 from h, map_zero]; exact Deg.zero 1
  | succ n ih => intro f h v; rw [cV_dF]; exact (ih (h v)).add (h.smul _)
theorem exists_deg (f : Fock ι) : ∃ n, Deg n f := by
  induction f using fock_induction with
  | h0 => exact ⟨1, fun v => by rw [cV_vac]; exact Deg.zero 0⟩
  | hs r f hf => obtain ⟨n, h⟩ := hf; exact ⟨n, h.smul r⟩
  | ha f g hf hg => obtain ⟨n, h⟩ := hf; obtain ⟨k, h'⟩ := hg; exact ⟨max n k, (h.mono (le_max_left _ _)).add (h'.mono (le_max_right _ _))⟩
  | hd x f hf => obtain ⟨n, h⟩ := hf; exact ⟨n + 1, h.dF x⟩
theorem Deg.sb (A : Matrix ι ι ℝ) (b : ι → ℂ) {n : ℕ} : ∀ {f : Fock ι}, Deg n f → Deg n (Sb A b f) := by
  induction n with
  | zero => intro f h; rw [show f = 0 from h, map_zero]; exact Deg.zero 0
  | succ n ih => intro f h v; rw [cV_Sb]; exact ih (h _)
theorem Deg.pow {n : ℕ} (v : ι → ℝ) (k : ℕ) : ∀ {f : Fock ι}, Deg (n + k) f → Deg n ((cV v ^ k) f) := by
  induction k with
  | zero => intro f h; exact h
  | succ k ih => intro f h; rw [pow_succ, Module.End.mul_apply]; exact ih (h v)
theorem Deg.eq_zero {n k : ℕ} {f : Fock ι} (hf : Deg n f) (h : n ≤ k) (v : ι → ℝ) : (cV v ^ k) f = 0 :=
  Deg.pow (n := 0) v k ((zero_add k).symm ▸ hf.mono h)

theorem taylor_deg {v : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) {N : ℕ} {f : Fock ι} (hf : Deg N f) (q : ℝ) : tay v q N f = Sc v q f := by
  obtain ⟨n₀, h⟩ := taylor hv q f
  rw [← h (max n₀ N) (le_max_left _ _), tay_apply, tay_apply]
  refine sum_subset (fun x hx => mem_range.2 (lt_of_lt_of_le (mem_range.1 hx) (le_max_right _ _))) fun k _ hk => ?_
  rw [hf.eq_zero (not_lt.1 fun h => hk (mem_range.2 h)), map_zero, map_zero, smul_zero]

theorem taylor_one {v : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) {N : ℕ} {f : Fock ι} (hf : Deg N f) :
    f = ∑ k ∈ range N, (((1 / (v ⬝ᵥ v)) ^ k / k.factorial : ℝ) : ℂ) • (dV v ^ k) (P0 v ((cV v ^ k) f)) := by
  conv_lhs => rw [← Sc_one (v := v) f, ← taylor_deg hv hf, tay_apply]

/-- What does not depend on the component along `v` is not changed by a scaling. -/
theorem Sc_ker {v : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) {w : Fock ι} (h : cV v w = 0) (q : ℝ) : Sc v q w = w := by
  have key : ∀ q, Sc v q w = P0 v w := fun q => by
    obtain ⟨n₀, h0⟩ := taylor hv q w
    rw [← h0 (n₀ + 1) (by omega), tay_apply, sum_range_succ', sum_eq_zero, zero_add]
    · simp
    · intro k _; rw [pow_succ (cV v), Module.End.mul_apply, h, map_zero, map_zero, map_zero, smul_zero]
  rw [key q, ← key 1, Sc_one]

theorem mode_orth {v : ι → ℝ} {x y : Fock ι} (hx : cV v x = 0) (hy : cV v y = 0) (k l : ℕ) :
    ⟪(dV v ^ k) x, (dV v ^ l) y⟫_ℂ = if k = l then ((k.factorial * (v ⬝ᵥ v) ^ k : ℝ) : ℂ) * ⟪x, y⟫_ℂ else 0 := by
  have e : ∀ m g, (dV v ^ (m + 1)) g = dV v ((dV v ^ m) g) := fun m g => by rw [pow_succ', Module.End.mul_apply]
  induction k generalizing l with
  | zero =>
    cases l with
    | zero => simp
    | succ l => rw [e l, pow_zero, Module.End.one_apply, ← cV_adj, hx, inner_zero_left, if_neg (by omega)]
  | succ k ih =>
    cases l with
    | zero => rw [e k, pow_zero, Module.End.one_apply, dV_adj, hy, inner_zero_right, if_neg (by omega)]
    | succ l =>
      rw [e k, dV_adj, cV_dV_pow, hy, map_zero, zero_add, inner_smul_right, ih]
      by_cases h : k = l
      · subst h; rw [if_pos rfl, if_pos rfl, Nat.factorial_succ]; push_cast; ring
      · rw [if_neg h, if_neg (by omega), mul_zero]

/-! ### Reflections -/
theorem Sb_mul (A B : Matrix ι ι ℝ) (f : Fock ι) : Sb A 0 (Sb B 0 f) = Sb (B * A) 0 f := by
  rw [Sb_Sb]; congr 2; funext x; simp

theorem refl_mulVec {e : ι → ℝ} (he : e ⬝ᵥ e ≠ 0) (w : ι → ℝ) : scM e (-1) *ᵥ w = w - (2 * (e ⬝ᵥ w) / (e ⬝ᵥ e)) • e := by
  rw [scM_mulVec he]; norm_num

theorem refl_invol {e : ι → ℝ} (he : e ⬝ᵥ e ≠ 0) (w : ι → ℝ) : scM e (-1) *ᵥ (scM e (-1) *ᵥ w) = w := by
  ext x
  simp only [refl_mulVec he, dotProduct_sub, dotProduct_smul, smul_eq_mul, Pi.sub_apply, Pi.smul_apply]
  field_simp; ring

/-- A reflection carries `P0 v` to `P0` of the reflected vector. -/
theorem refl_P0 {e : ι → ℝ} (he : e ⬝ᵥ e ≠ 0) {v : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) (f : Fock ι) :
    Sc e (-1) (P0 v f) = P0 (scM e (-1) *ᵥ v) (Sc e (-1) f) := by
  have h1 : (scM e (-1) *ᵥ v) ⬝ᵥ (scM e (-1) *ᵥ v) = v ⬝ᵥ v := by
    rw [refl_mulVec he]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm v e]
    field_simp; ring
  have h2 : scM v 0 * scM e (-1) = scM e (-1) * scM (scM e (-1) *ᵥ v) 0 := by
    refine Matrix.mulVec_injective (funext fun w => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, scM_mulVec hv, scM_mulVec (v := scM e (-1) *ᵥ v) (by rw [h1]; exact hv), h1]
    simp only [refl_mulVec he]
    ext x
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm v e, Pi.sub_apply, Pi.smul_apply]
    field_simp; ring
  rw [P0, P0, Sc, Sc, Sc, Sb_mul, Sb_mul, h2]

theorem refl_dV_pow {e : ι → ℝ} (w : ι → ℝ) (k : ℕ) (f : Fock ι) :
    Sc e (-1) ((dV w ^ k) f) = (dV (scM e (-1) *ᵥ w) ^ k) (Sc e (-1) f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [pow_succ, Module.End.mul_apply, ih, Sc_dV, pow_succ, Module.End.mul_apply]

theorem refl_cV_pow {e : ι → ℝ} (he : e ⬝ᵥ e ≠ 0) (w : ι → ℝ) (k : ℕ) (f : Fock ι) :
    Sc e (-1) ((cV w ^ k) f) = (cV (scM e (-1) *ᵥ w) ^ k) (Sc e (-1) f) := by
  have h : ∀ f, Sc e (-1) (cV w f) = cV (scM e (-1) *ᵥ w) (Sc e (-1) f) := fun f => by
    rw [cV_Sc, refl_invol he]
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [pow_succ, Module.End.mul_apply, ih, h, pow_succ, Module.End.mul_apply]

/-! ### Two modes in two frames -/
/-- `cz b e a` is the coefficient of `x^a y^(b+e-a)` in `(x+2y)^b (4x-y)^e`. -/
def cz : ℕ → ℕ → ℕ → ℤ
  | 0, 0, 0 => 1
  | 0, 0, _ + 1 => 0
  | 0, e + 1, 0 => -cz 0 e 0
  | 0, e + 1, a + 1 => 4 * cz 0 e a - cz 0 e (a + 1)
  | b + 1, e, 0 => 2 * cz b e 0
  | b + 1, e, a + 1 => cz b e a + 2 * cz b e (a + 1)

theorem cz_zero : ∀ b e a, b + e < a → cz b e a = 0 := by
  intro b
  induction b with
  | zero =>
    intro e
    induction e with
    | zero => intro a h; cases a with
      | zero => omega
      | succ a => rw [cz]
    | succ e ih => intro a h; cases a with
      | zero => omega
      | succ a => rw [cz, ih a (by omega), ih (a + 1) (by omega)]; rfl
  | succ b ih => intro e a h; cases a with
    | zero => omega
    | succ a => rw [cz, ih e a (by omega), ih e (a + 1) (by omega)]; rfl

/-- `c(v)` on `d(R)^a d(Q)^b u`. -/
theorem cV_two {R Q v : ι → ℝ} {u : Fock ι} (hu : cV v u = 0) (a b : ℕ) : cV v ((dV R ^ a) ((dV Q ^ b) u))
    = ((a * (v ⬝ᵥ R) : ℝ) : ℂ) • (dV R ^ (a - 1)) ((dV Q ^ b) u) + ((b * (v ⬝ᵥ Q) : ℝ) : ℂ) • (dV R ^ a) ((dV Q ^ (b - 1)) u) := by
  have h : ∀ (w : ι → ℝ) (k : ℕ) (g : Fock ι), cV v ((dV w ^ k) g) = (dV w ^ k) (cV v g) + ((k * (v ⬝ᵥ w) : ℝ) : ℂ) • (dV w ^ (k - 1)) g := by
    intro w k g
    cases k with
    | zero => simp
    | succ k => rw [cV_dV_pow, Nat.add_sub_cancel]; push_cast; rfl
  rw [h, h, hu, map_zero, zero_add, map_smul, add_comm]

/-- **Pairing in two frames**, `R' = (R+2Q)/3`, `Q' = (4R-Q)/3`. -/
theorem two_frames {R Q R' Q' : ι → ℝ} (h1 : R' ⬝ᵥ R = 2) (h2 : R' ⬝ᵥ Q = 8) (h3 : Q' ⬝ᵥ R = 8) (h4 : Q' ⬝ᵥ Q = -4) {u w : Fock ι}
    (u1 : cV R' u = 0) (u2 : cV Q' u = 0) (w1 : cV R w = 0) (w2 : cV Q w = 0) (b e' a e : ℕ) :
    ⟪(dV R ^ a) ((dV Q ^ e) u), (dV R' ^ b) ((dV Q' ^ e') w)⟫_ℂ
      = (((if a + e = b + e' then a.factorial * 6 ^ a * (e.factorial * 12 ^ e) * (cz b e' a / 3 ^ (b + e')) else 0 : ℝ)) : ℂ) * ⟪u, w⟫_ℂ := by
  have p : ∀ (v : ι → ℝ) m g, (dV v ^ (m + 1)) g = dV v ((dV v ^ m) g) := fun v m g => by rw [pow_succ', Module.End.mul_apply]
  have f1 : ∀ a : ℕ, ((a + 1).factorial : ℝ) = (a + 1) * a.factorial := fun a => by rw [Nat.factorial_succ]; push_cast; ring
  -- one step of the recursion, with the entries `s`, `t` of the row
  have step : ∀ (s t : ℝ) (b e' : ℕ) (X : ℕ → ℕ → ℂ) (Y : ℕ → ℤ), (∀ a, b + e' < a → Y a = 0) →
      (∀ a e, X a e = (((if a + e = b + e' then a.factorial * 6 ^ a * (e.factorial * 12 ^ e) * (Y a / 3 ^ (b + e')) else 0 : ℝ)) : ℂ) * ⟪u, w⟫_ℂ) →
      ∀ a e : ℕ, (((a : ℝ) * (6 * s) : ℝ) : ℂ) * X (a - 1) e + (((e : ℝ) * (12 * t) : ℝ) : ℂ) * X a (e - 1)
        = (((if a + e = b + e' + 1 then a.factorial * 6 ^ a * (e.factorial * 12 ^ e)
          * (((if a = 0 then 0 else s * Y (a - 1)) + t * Y a) / 3 ^ (b + e')) else 0 : ℝ)) : ℂ) * ⟪u, w⟫_ℂ := by
    intro s t b e' X Y hY hX a e
    have as : ∀ (r r' : ℝ) (z : ℂ), (r : ℂ) * ((r' : ℂ) * z) = ((r * r' : ℝ) : ℂ) * z := fun r r' z => by push_cast; ring
    rw [hX, hX, as, as, ← add_mul, ← Complex.ofReal_add]
    congr 2
    rcases a with _ | a <;> rcases e with _ | e
    · simp
    · have q1 : (0 + (e + 1) = b + e' + 1) ↔ (0 + e = b + e') := by omega
      simp only [q1, Nat.add_sub_cancel, Nat.cast_zero, zero_mul, if_true, Nat.cast_add, Nat.cast_one]
      split_ifs
      · rw [f1, pow_succ]; ring
      · simp
    · have q1 : (a + 1 + 0 = b + e' + 1) ↔ (a + 0 = b + e') := by omega
      simp only [q1, Nat.add_sub_cancel, Nat.cast_zero, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
        Nat.cast_add, Nat.cast_one]
      split_ifs with h
      · rw [hY (a + 1) (by omega), f1, pow_succ]; push_cast; ring
      · simp
    · have q1 : (a + 1 + (e + 1) = b + e' + 1) ↔ (a + (e + 1) = b + e') := by omega
      have q2 : (a + 1 + e = b + e') ↔ (a + (e + 1) = b + e') := by omega
      simp only [q1, q2, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.cast_add, Nat.cast_one]
      split_ifs with h
      · rw [f1 a, f1 e, pow_succ, pow_succ]; ring
      · simp
  induction b generalizing a e with
  | zero =>
    induction e' generalizing a e with
    | zero =>
      rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply]
      rcases a with _ | a
      · rcases e with _ | e
        · simp [cz]
        · rw [pow_zero, Module.End.one_apply, p, dV_adj, w2, inner_zero_right, if_neg (by omega)]; simp
      · rw [p, dV_adj, w1, inner_zero_right, if_neg (by omega)]; simp
    | succ e' ih =>
      rw [pow_zero, Module.End.one_apply, p, ← cV_adj, cV_two u2, h3, h4, inner_add_left, inner_smul_left, inner_smul_left,
        Complex.conj_ofReal, Complex.conj_ofReal]
      have := step (4/3) (-1/3) 0 e' (fun a e => ⟪(dV R ^ a) ((dV Q ^ e) u), (dV Q' ^ e') w⟫_ℂ) (cz 0 e') (fun a h => cz_zero 0 e' a h)
        (fun a e => by have := ih a e; rwa [pow_zero, Module.End.one_apply] at this) a e
      convert this using 3
      · norm_num
      · norm_num
      · have q : (a + e = 0 + (e' + 1)) ↔ (a + e = 0 + e' + 1) := by omega
        simp only [q]
        split_ifs with h h0
        · subst h0; rw [cz, ← add_assoc, pow_succ]; push_cast; ring
        · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
          rw [Nat.succ_eq_add_one, cz, ← add_assoc, pow_succ, Nat.add_sub_cancel]; push_cast; ring
        · rfl
  | succ b ih =>
    rw [p, ← cV_adj, cV_two u1, h1, h2, inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]
    have := step (1/3) (2/3) b e' (fun a e => ⟪(dV R ^ a) ((dV Q ^ e) u), (dV R' ^ b) ((dV Q' ^ e') w)⟫_ℂ) (cz b e')
      (fun a h => cz_zero b e' a h) (fun a e => ih a e) a e
    convert this using 3
    · norm_num
    · norm_num
    · have q : (a + e = b + 1 + e') ↔ (a + e = b + e' + 1) := by omega
      have q' : b + 1 + e' = b + e' + 1 := by omega
      simp only [q, q']
      split_ifs with h h0
      · subst h0; rw [cz, pow_succ]; push_cast; ring
      · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        rw [Nat.succ_eq_add_one, cz, pow_succ, Nat.add_sub_cancel]; push_cast; ring
      · rfl
end
end VZero
