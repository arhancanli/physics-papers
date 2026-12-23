/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT3Six

/-!
# Certificates on the whole cube with several windows of the density

`Move`: a table `t` of positive integers on the patterns of a list `A` of corners and a symmetry `σ` of the cube; the logarithm of the quotient of the table at `A` and
at `σ A` has mean 0. `window`: a certificate with any list of moves shows that the density does not lie in `[t₁, t₂]`.
`weak_jump_of_windows`: if the density does not lie in `[1/2 + δ, T_q(w₀)]`, the weak statement follows.
-/

open Finset Function Filter Topology

namespace Potts

structure Move where
  (t : ℕ → ℕ) (A : List (Fin 8)) (σ : Fin 8 → Fin 8)

/-- A table as a binary tree, so that the kernel meets small numbers only. -/
inductive Tr where
  | lf (n : ℕ)
  | nd (l r : Tr)

def Tr.look : Tr → ℕ → ℕ
  | .lf n, _ => n
  | .nd l r, i => bif Nat.beq (i % 2) 0 then l.look (i / 2) else r.look (i / 2)

/-- The check can be split. -/
theorem chk_step {P : List ℕ → Bool} {m k M : ℕ} {d : List ℕ} (h1 : ∀ c ≤ M, chk P m k M (c :: d) = true)
    (h2 : M < m → chk P m k (M + 1) ((M + 1) :: d) = true) : chk P m (k + 1) M d = true := by
  simp only [chk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨fun c hc => h1 c (by omega), (Nat.lt_or_ge M m).elim (fun h => Or.inr (h2 h)) Or.inl⟩

section moves
variable {C : Type*} [DecidableEq C]

def mA (k : Move) (z : C) (u : Fin 8 → C) : ℕ := k.t (cd [z] (k.A.map u) 2 0)
def mB (k : Move) (z : C) (u : Fin 8 → C) : ℕ := k.t (cd [z] (k.A.map fun i => u (k.σ i)) 2 0)
def nL (ms : List Move) (z : C) (u : Fin 8 → C) : ℕ := (ms.map fun k => mA k z u).prod
def dL (ms : List Move) (z : C) (u : Fin 8 → C) : ℕ := (ms.map fun k => mB k z u).prod

variable {D : Type*} [DecidableEq D] {g : C → D} (hg : Injective g)
include hg

theorem mA_map (k : Move) (z : C) (u : Fin 8 → C) : mA k (g z) (fun i => g (u i)) = mA k z u := by
  have h := cd_map hg (k.A.map u) [z] 2 0
  rw [List.map_map] at h
  exact congrArg _ h

theorem mB_map (k : Move) (z : C) (u : Fin 8 → C) : mB k (g z) (fun i => g (u i)) = mB k z u := by
  have h := cd_map hg (k.A.map fun i => u (k.σ i)) [z] 2 0
  rw [List.map_map] at h
  exact congrArg _ h

theorem nL_map (ms : List Move) (z : C) (u : Fin 8 → C) : nL ms (g z) (fun i => g (u i)) = nL ms z u := by simp only [nL, mA_map hg]
theorem dL_map (ms : List Move) (z : C) (u : Fin 8 → C) : dL ms (g z) (fun i => g (u i)) = dL ms z u := by simp only [dL, mB_map hg]
end moves

section
variable {m : ℕ}

noncomputable def phiL (ms : List Move) (u : Fin 8 → Option (Fin m)) : ℝ := (ms.map fun k => Real.log (mA k none u) - Real.log (mB k none u)).sum

theorem cv_phiL (ms : List Move) (h : ∀ k ∈ ms, CSym k.σ) (n : ℕ) [NeZero n] {w : ℝ} (hw : 0 < w) (ζ : ℝ) : cv w ζ n (phiL (m := m) ms) = 0 := by
  induction ms with
  | nil => exact av_const hw ζ 0
  | cons k ms ih =>
    have h1 := h k (by simp) m n w ζ fun u => Real.log (mA k none u)
    have h2 := ih fun k hk => h k (by simp [hk])
    have h3 : (fun u : Fin 8 → Option (Fin m) => Real.log (mA k none (u ∘ k.σ))) = fun u => Real.log (mB k none u) := rfl
    rw [h3] at h1
    have h4 : phiL (m := m) (k :: ms) = fun u => (Real.log (mA k none u) + -1 * Real.log (mB k none u)) + phiL ms u := by
      funext u; simp only [phiL, List.map_cons, List.sum_cons]; ring
    rw [h4]
    unfold cv at h1 h2 ⊢
    simp only [av_add, av_const_mul, h1, h2]; ring

theorem exp_phiL (ms : List Move) (u : Fin 8 → Option (Fin m)) (hn : 0 < nL ms none u) (hd : 0 < dL ms none u) :
    Real.exp (phiL ms u) = (nL ms none u : ℝ) / dL ms none u := by
  induction ms with
  | nil => simp [phiL, nL, dL]
  | cons k ms ih =>
    simp only [nL, dL, List.map_cons, List.prod_cons] at hn hd
    have a1 := Nat.pos_of_mul_pos_right hn
    have a2 := Nat.pos_of_mul_pos_left hn
    have b1 := Nat.pos_of_mul_pos_right hd
    have b2 := Nat.pos_of_mul_pos_left hd
    have e : phiL (k :: ms) u = (Real.log (mA k none u) - Real.log (mB k none u)) + phiL ms u := by simp only [phiL, List.map_cons, List.sum_cons]
    rw [e, Real.exp_add, Real.exp_sub, ih (by unfold nL; first | exact a1 | exact a2) (by unfold dL; first | exact b1 | exact b2)]
    rw [Real.exp_log (by exact_mod_cast (by first | exact a1 | exact a2 : 0 < mA k none u)),
      Real.exp_log (by exact_mod_cast (by first | exact b1 | exact b2 : 0 < mB k none u))]
    simp only [nL, dL, List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [div_mul_div_comm]
end

/-- Colours of the corners from a list. -/
def uL (L : List ℕ) (i : Fin 8) : ℕ := L.getD i.val 0

def num8 (c : Cert) (ms : List Move) (L : List ℕ) : ℕ :=
  bf c 0 (uL L 0) (uL L 1) * bf c 0 (uL L 0) (uL L 2) * bf c 0 (uL L 0) (uL L 4) * (if uL L 0 = 0 then c.X else 1000000) * nL ms 0 (uL L)

/-- The check for one pattern of the seven corners other than `x`. -/
def P8 (c : Cert) (ms : List Move) (m : ℕ) : List ℕ → Bool
  | [c7, c6, c5, c3, c4, c2, c1] => (List.range (m + 1)).all (fun i => decide (0 < nL ms 0 (uL [i, c1, c2, c3, c4, c5, c6, c7])) && decide (0 < dL ms 0 (uL [i, c1, c2, c3, c4, c5, c6, c7])))
      && decide (((List.range (m + 1)).map fun i => num8 c ms [i, c1, c2, c3, c4, c5, c6, c7] / dL ms 0 (uL [i, c1, c2, c3, c4, c5, c6, c7]) + 1).sum ≤ c.B)
  | _ => false

/-- **A certificate excludes a window of densities.** `B` is in units of `10⁻²⁴`. -/
theorem window {m : ℕ} (hm : 1 ≤ m) {w₀ t₁ t₂ a l : ℝ} (c : Cert) (ms : List Move) (hms : ∀ k ∈ ms, CSym k.σ) (hw0 : 0 < w₀) (hl : 0 ≤ l)
    (h11 : (1 + w₀) * Real.exp (l * (25287 / 100000) / 3 * (m / (w₀ * (w₀ + m + 1)))) ≤ c.A11 / 1000000)
    (h1o : Real.exp (l * (25287 / 100000) / 3 * (1 + m / (w₀ * (w₀ + m + 1)))) ≤ c.A1o / 1000000)
    (hoo : (1 + w₀) * Real.exp (l * (25287 / 100000) / 3 * (m / (w₀ * (w₀ + m + 1)) * (1 + w₀ / m) / (1 + w₀))) ≤ c.Aoo / 1000000)
    (hod : Real.exp (l * (25287 / 100000) / 3 * (m / (w₀ * (w₀ + m + 1)) * (1 + w₀ / m))) ≤ c.Aod / 1000000)
    (hX : Real.exp (a - l) ≤ c.X / 1000000) (hB : 0 < c.B) (hchk : chk (P8 c ms m) m 7 0 [] = true)
    (e1 : (c.B : ℝ) / 10 ^ 24 * Real.exp (l * t₁ ^ 2 - a * t₁) < ((m + 1 : ℕ) : ℝ) * (1 + w₀ / (m + 1 : ℕ)) ^ 3)
    (e2 : (c.B : ℝ) / 10 ^ 24 * Real.exp (l * t₂ ^ 2 - a * t₂) < ((m + 1 : ℕ) : ℝ) * (1 + w₀ / (m + 1 : ℕ)) ^ 3)
    {p : ℝ → ℝ → ℝ} {θ : ℝ → ℝ} (hp : IsPressure (m + 1) p) (hθ : IsDensity p θ) {β : ℝ} (hβ : 0 < β) (hwβ : Real.exp β - 1 = w₀) :
    ¬ (t₁ ≤ θ β ∧ θ β ≤ t₂) := by
  have hBr : (0 : ℝ) < (c.B : ℝ) / 10 ^ 24 := by have : (0 : ℝ) < c.B := by exact_mod_cast hB
                                                 positivity
  have hend : ∀ t : ℝ, (c.B : ℝ) / 10 ^ 24 * Real.exp (l * t ^ 2 - a * t) < ((m + 1 : ℕ) : ℝ) * (1 + w₀ / (m + 1 : ℕ)) ^ 3 →
      Real.log ((c.B : ℝ) / 10 ^ 24) - a * t + l * t ^ 2 < Real.log (((m + 1 : ℕ) : ℝ) * (1 + w₀ / (m + 1 : ℕ)) ^ 3) := fun t h => by
    have h1 := Real.log_lt_log (mul_pos hBr (Real.exp_pos _)) h
    rw [Real.log_mul hBr.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    linarith
  have hpt : ∀ u : Fin 8 → Option (Fin m), ∑ x, Real.exp (En w₀ a l (25287 / 100000) (update u 0 x) + phiL ms (update u 0 x)) ≤ (c.B : ℝ) / 10 ^ 24 := by
    intro u
    obtain ⟨g, hg, hg0, hsum, hP⟩ := pattern_of_chk hchk [u 1, u 2, u 4, u 3, u 5, u 6, u 7] rfl
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, P8, Bool.and_eq_true, List.all_eq_true,
      List.mem_range, decide_eq_true_eq] at hP
    obtain ⟨hpos, hle⟩ := hP
    let LL : ℕ → List ℕ := fun i => [i, g (u 1), g (u 2), g (u 3), g (u 4), g (u 5), g (u 6), g (u 7)]
    have hs := hsum fun i : ℕ => ((num8 c ms (LL i) / dL ms 0 (uL (LL i)) + 1 : ℕ) : ℝ) / 10 ^ 24
    refine (sum_le_sum fun x _ => ?_).trans (hs.le.trans ?_)
    · have hx : g x < m + 1 := by
        have h1 := hsum fun i => if i = g x then 1 else 0
        by_contra hcon
        have h3 : ∑ i ∈ range (m + 1), (if i = g x then (1 : ℝ) else 0) = 0 :=
          sum_eq_zero fun i hi => if_neg (by have := mem_range.1 hi; omega)
        rw [h3] at h1
        have h2 : (0 : ℝ) < ∑ c, if g c = g x then (1 : ℝ) else 0 := sum_pos' (fun _ _ => by split_ifs <;> norm_num) ⟨x, mem_univ _, by simp⟩
        linarith
      obtain ⟨n0, d0⟩ := hpos _ hx
      have eu : uL (LL (g x)) = fun i => g (update u 0 x i) := by
        have ne0 : ∀ i : Fin 8, i ≠ 0 → update u 0 x i = u i := fun i hi => update_of_ne hi x u
        funext i; fin_cases i
        · exact congrArg g (update_self (0 : Fin 8) x u).symm
        all_goals (refine (congrArg g (ne0 _ ?_)).symm; decide)
      change 0 < nL ms 0 (uL (LL (g x))) at n0
      change 0 < dL ms 0 (uL (LL (g x))) at d0
      have en := nL_map hg ms none (update u 0 x)
      have ed := dL_map hg ms none (update u 0 x)
      rw [hg0, ← eu] at en ed
      rw [en] at n0
      rw [ed] at d0
      have u0 : update u 0 x 0 = x := update_self ..
      have ui : ∀ i : Fin 8, i ≠ 0 → update u 0 x i = u i := fun i hi => update_of_ne hi _ _
      have ebf : ∀ y : Option (Fin m), bf c 0 (g x) (g y) = bf c none x y := fun y => by rw [← hg0]; simp only [bf, hg.eq_iff]
      have en8 : num8 c ms (LL (g x)) = bf c none x (u 1) * bf c none x (u 2) * bf c none x (u 4) * (if x = none then c.X else 1000000) * nL ms none (update u 0 x) := by
        have hz : g x = 0 ↔ x = none := by rw [← hg0, hg.eq_iff]
        simp only [num8, en]
        rw [show uL (LL (g x)) 0 = g x from rfl, show uL (LL (g x)) 1 = g (u 1) from rfl, show uL (LL (g x)) 2 = g (u 2) from rfl,
          show uL (LL (g x)) 4 = g (u 4) from rfl, ebf, ebf, ebf]
        simp only [hz]
      rw [en8, ed]
      set N := nL ms none (update u 0 x) with hN
      set E := dL ms none (update u 0 x) with hE
      have hd0 : (0 : ℝ) < E := by exact_mod_cast d0
      have h1 : ∀ A : ℕ, (A : ℝ) / E ≤ ((A / E + 1 : ℕ) : ℝ) := fun A => by
        rw [div_le_iff₀ hd0]; exact_mod_cast (Nat.lt_div_mul_add d0).le.trans (by rw [add_mul, one_mul])
      refine le_trans ?_ (div_le_div_of_nonneg_right (h1 _) (by positivity))
      have b4 : Real.exp ((a - l) * fav x) ≤ ((if x = none then c.X else 1000000 : ℕ) : ℝ) / 1000000 := by
        rcases x with _ | x
        · simpa [fav] using hX
        · simp [fav]
      have hEn := En_le (w := w₀) (a := a) (l := l) (J := 25287 / 100000) (u := update u 0 x) (x := x) (y1 := u 1) (y2 := u 2) (y3 := u 4)
        u0 (ui 1 (by decide)) (ui 2 (by decide)) (ui 4 (by decide)) (bf_le c hw0 hm h11 h1o hoo hod x (u 1)) (bf_le c hw0 hm h11 h1o hoo hod x (u 2))
        (bf_le c hw0 hm h11 h1o hoo hod x (u 4)) b4
      rw [Real.exp_add, exp_phiL ms _ n0 d0]
      refine (mul_le_mul_of_nonneg_right hEn (by positivity)).trans (le_of_eq ?_)
      simp only [Nat.cast_mul]
      have := alg6 (bf c none x (u 1)) (bf c none x (u 2)) (bf c none x (u 4)) ((if x = none then c.X else 1000000 : ℕ) : ℝ) N 1 hd0.ne' one_ne_zero
      simpa using this
    · rw [← sum_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [← Nat.cast_sum]
      refine Nat.cast_le.2 (le_trans (le_of_eq ?_) hle)
      first
        | rfl
        | (rw [Finset.sum_range, ← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp [LL])
  have h2 := pressure_le_cert (a := a) (l := l) hm hp hθ hβ hl hBr green_ev (phiL ms) (fun k ζ => (cv_phiL ms hms (2 ^ k) (by rw [hwβ]; exact hw0) ζ).ge)
    (by rw [hwβ]; exact hpt)
  have h3 := pressure_ge hp hβ
  rw [hwβ] at h3
  have e1' := hend _ e1
  have e2' := hend _ e2
  rintro ⟨ht1, ht2⟩
  set t := θ β
  set R := Real.log (((m + 1 : ℕ) : ℝ) * (1 + w₀ / (m + 1 : ℕ)) ^ 3)
  set B := Real.log ((c.B : ℝ) / 10 ^ 24)
  have h4 : (t - t₁) * (t₂ - t) ≥ 0 := mul_nonneg (by linarith) (by linarith)
  rcases ht1.eq_or_lt with h5 | h5
  · rw [← h5] at h2; linarith
  · have h6 : 0 < t₂ - t₁ := by linarith
    have h7 : (B - a * t + l * t ^ 2) * (t₂ - t₁) = (B - a * t₁ + l * t₁ ^ 2) * (t₂ - t) + (B - a * t₂ + l * t₂ ^ 2) * (t - t₁)
          - l * (t₂ - t₁) * ((t - t₁) * (t₂ - t)) := by ring
    have h8 := mul_nonneg (mul_nonneg hl h6.le) h4
    have h9 := mul_le_mul_of_nonneg_right e1'.le (by linarith : 0 ≤ t₂ - t)
    have h10 := mul_lt_mul_of_pos_right e2' (by linarith : 0 < t - t₁)
    have h11 : R * (t₂ - t₁) ≤ (B - a * t + l * t ^ 2) * (t₂ - t₁) := mul_le_mul_of_nonneg_right (h3.trans h2) h6.le
    nlinarith

/-- **Windows of densities excluded at one `w₀` give the jump.** -/
theorem weak_jump_of_windows {m : ℕ} (hm : 1 ≤ m) {w₀ δ : ℝ} (hw0 : 0 < w₀) (hδ : 0 ≤ δ)
    (hK : 3 / 2 * (25287 / 100000) * (m : ℝ) ≤ (1 / 4 - δ ^ 2) * (w₀ * (w₀ + m + 1)))
    (hex : ∀ (p : ℝ → ℝ → ℝ) (θ : ℝ → ℝ) (β : ℝ), IsPressure (m + 1) p → IsDensity p θ → 0 < β → Real.exp β - 1 = w₀ →
      ¬ (1 / 2 + δ ≤ θ β ∧ θ β ≤ Tq (m + 1 : ℕ) w₀)) : WeakJumpStatement (m + 1) δ := by
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨p, hp⟩ := exists_pressure (q := m + 1) (by omega)
  obtain ⟨θ, hθ, hlow⟩ := exists_density hp
  have gap : ∀ β, 0 < β → θ β * (1 - θ β) ≤ 3 / 2 * ((m : ℝ) / ((Real.exp β - 1) * (Real.exp β - 1 + m + 1))) * (25287 / 100000) :=
    fun β hβ => theta_gap hm hp hθ green_ev hβ
  have hexp : ∀ w : ℝ, 0 < w → Real.exp (Real.log (1 + w)) - 1 = w := fun w hw => by rw [Real.exp_log (by linarith)]; ring
  have hlog : ∀ w : ℝ, 0 < w → 0 < Real.log (1 + w) := fun w hw => Real.log_pos (by linarith)
  have dich : ∀ β, Real.log (1 + w₀) ≤ β → θ β ≤ 1 / 2 - δ ∨ 1 / 2 + δ ≤ θ β := by
    intro β hβ
    have hβ0 : 0 < β := (hlog w₀ hw0).trans_le hβ
    have hw : w₀ ≤ Real.exp β - 1 := by rw [← hexp w₀ hw0]; linarith [Real.exp_le_exp.2 hβ]
    have h1 := gap β hβ0
    set w := Real.exp β - 1
    have hwp : 0 < w := hw0.trans_le hw
    have hpos : 0 < 1 / 4 - δ ^ 2 := by
      by_contra hcon; push Not at hcon
      have : (1 / 4 - δ ^ 2) * (w₀ * (w₀ + m + 1)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcon (by positivity)
      linarith
    have h2 : 3 / 2 * ((m : ℝ) / (w * (w + m + 1))) * (25287 / 100000) ≤ 1 / 4 - δ ^ 2 := by
      have h3 : w₀ * (w₀ + m + 1) ≤ w * (w + m + 1) := mul_le_mul hw (by linarith) (by positivity) hwp.le
      have h4 : 3 / 2 * ((m : ℝ) / (w * (w + m + 1))) * (25287 / 100000) = 3 / 2 * (25287 / 100000) * (m : ℝ) / (w * (w + m + 1)) := by ring
      rw [h4, div_le_iff₀ (by positivity)]
      exact hK.trans (mul_le_mul_of_nonneg_left h3 hpos.le)
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos (sub_pos.2 hcon.1) (sub_pos.2 hcon.2)]
  refine ⟨p, θ, hp, hθ, Real.log (1 + w₀), Real.log (1 + (w₀ + 10 * (m + 1))), hlog w₀ hw0,
    Real.log_lt_log (by linarith) (by linarith), ?_, ?_, dich⟩
  · have hβ := hlog w₀ hw0
    have h1 := theta_le_T hm hp hθ hβ
    rw [hexp w₀ hw0] at h1
    rcases dich _ le_rfl with h | h
    · exact h
    · exact absurd ⟨h, h1⟩ (hex p θ _ hp hθ hβ (hexp w₀ hw0))
  · have hw1 : 0 < w₀ + 10 * ((m : ℝ) + 1) := by linarith
    have hβ1 := hlog _ hw1
    have h1 := gap _ hβ1
    rw [hexp _ hw1] at h1
    have h2 := hlow _ hβ1
    set t := θ (Real.log (1 + (w₀ + 10 * ((m : ℝ) + 1)))) with ht
    rcases dich _ (Real.log_le_log (by linarith) (by linarith : 1 + w₀ ≤ 1 + (w₀ + 10 * ((m : ℝ) + 1)))) with h | h
    · exfalso
      rw [← ht] at h
      push_cast at h2
      have h4 : (m : ℝ) / ((w₀ + 10 * ((m : ℝ) + 1)) * (w₀ + 10 * ((m : ℝ) + 1) + m + 1)) ≤ 1 / ((m : ℝ) + 1) * (1 / 10) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg hw0.le hw0.le, mul_nonneg hw0.le (show (0 : ℝ) ≤ m by linarith)]
      have h5 : 0 < 1 / ((m : ℝ) + 1) := by positivity
      have h6 : 1 / 2 * (1 / ((m : ℝ) + 1)) ≤ t * (1 - t) := by nlinarith
      nlinarith
    · exact h

end Potts
