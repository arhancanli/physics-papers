/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT4Torus
import PTGreen

/-!
# Averages along walks

`Pw g x` is the mean of `g` over the six neighbours of `x`; `Pw^[j]` averages over the walks of `j` steps. Nothing here needs a limit.

* `infra_walk`: `⟨f_0 (Pw^[2M] f)(0)⟩ - ⟨share²⟩ ≤ (Pw^[2M] G)(0) C`, the infrared bound with the test function `Pw^[M] G`;
* `chain`: the mean over walks of `j` steps of `⟨eqc x y⟩` grows in `β` at most `Dn K j` times as fast as the energy;
* `fin_ineq`: the two together.
-/

open Finset Function

namespace Potts
variable {n : ℕ} [NeZero n]

/-- One step of the walk. -/
noncomputable def Pw (g : Tor 3 n → ℝ) : Tor 3 n → ℝ := fun x => (∑ j : Fin 3, (g (x + Pi.single j 1) + g (x - Pi.single j 1))) / 6

theorem Pw_lap (g : Tor 3 n → ℝ) (x : Tor 3 n) : Pw g x = g x - lap g x / 6 := by
  simp only [Pw, lap, Fin.sum_univ_three]; ring

theorem Pw_mono {f g : Tor 3 n → ℝ} (h : ∀ x, f x ≤ g x) (x : Tor 3 n) : Pw f x ≤ Pw g x :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => add_le_add (h _) (h _)) (by norm_num)
theorem Pw_aff (k c : ℝ) (g : Tor 3 n → ℝ) : Pw (fun x => k * g x + c) = fun x => k * Pw g x + c := by
  funext x; simp only [Pw, Fin.sum_univ_three]; ring
theorem Pw_sub (f g : Tor 3 n → ℝ) : Pw (fun x => f x - g x) = fun x => Pw f x - Pw g x := by
  funext x; simp only [Pw, Fin.sum_univ_three]; ring

theorem it_mono (j : ℕ) : ∀ {f g : Tor 3 n → ℝ}, (∀ x, f x ≤ g x) → ∀ x, (Pw^[j] f) x ≤ (Pw^[j] g) x := by
  induction j with
  | zero => intro f g h; exact h
  | succ j ih => intro f g h; rw [iterate_succ_apply, iterate_succ_apply]; exact ih (Pw_mono h)
theorem it_aff (j : ℕ) (k c : ℝ) : ∀ g : Tor 3 n → ℝ, Pw^[j] (fun x => k * g x + c) = fun x => k * (Pw^[j] g) x + c := by
  induction j with
  | zero => intro g; rfl
  | succ j ih => intro g; rw [iterate_succ_apply, Pw_aff, ih, iterate_succ_apply]
theorem it_sub (j : ℕ) : ∀ f g : Tor 3 n → ℝ, Pw^[j] (fun x => f x - g x) = fun x => (Pw^[j] f) x - (Pw^[j] g) x := by
  induction j with
  | zero => intro f g; rfl
  | succ j ih => intro f g; rw [iterate_succ_apply, Pw_sub, ih, iterate_succ_apply, iterate_succ_apply]
theorem it_const (j : ℕ) (c : ℝ) : Pw^[j] (fun _ : Tor 3 n => c) = fun _ => c := by
  have h := it_aff (n := n) j 0 c fun _ => 0
  simpa only [zero_mul, zero_add] using h

theorem Pw_adj (f g : Tor 3 n → ℝ) : ∑ x, Pw f x * g x = ∑ x, f x * Pw g x := by
  have e1 : ∀ f g : Tor 3 n → ℝ, ∑ x, Pw f x * g x = ∑ x, f x * g x - (∑ x, lap f x * g x) / 6 := fun f g => by
    rw [sum_div, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by rw [Pw_lap]; ring
  have h : ∑ x, lap f x * g x = ∑ x, lap g x * f x := by
    rw [← sum_grad, ← sum_grad]; exact sum_congr rfl fun e _ => mul_comm _ _
  have e2 : ∑ x, f x * Pw g x = ∑ x, Pw g x * f x := sum_congr rfl fun x _ => mul_comm _ _
  have e3 : ∑ x, f x * g x = ∑ x, g x * f x := sum_congr rfl fun x _ => mul_comm _ _
  rw [e2, e1, e1, h, e3]

theorem it_adj (j : ℕ) : ∀ f g : Tor 3 n → ℝ, ∑ x, (Pw^[j] f) x * g x = ∑ x, f x * (Pw^[j] g) x := by
  induction j with
  | zero => intro f g; rfl
  | succ j ih => intro f g; rw [iterate_succ_apply, ih, Pw_adj, iterate_succ_apply']

theorem it_sum (j : ℕ) (g : Tor 3 n → ℝ) : ∑ x, (Pw^[j] g) x = ∑ x, g x := by
  have h := it_adj j g fun _ => 1
  rw [it_const] at h; simpa only [mul_one] using h

theorem lap_Pw (g : Tor 3 n → ℝ) : lap (Pw g) = Pw (lap g) := by
  have h : Pw g = fun x => g x - lap g x / 6 := funext (Pw_lap g)
  have hl : ∀ (L : Tor 3 n → ℝ) (x : Tor 3 n), lap (fun x => g x - L x / 6) x = lap g x - lap L x / 6 := fun L x => by
    simp only [lap, Fin.sum_univ_three]; ring
  funext x; rw [Pw_lap (lap g) x, h, hl]

theorem lap_it (j : ℕ) (g : Tor 3 n → ℝ) : lap (Pw^[j] g) = Pw^[j] (lap g) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply', lap_Pw, ih, iterate_succ_apply']

theorem Pw_shift (g : Tor 3 n → ℝ) (a : Tor 3 n) : Pw (fun x => g (x + a)) = fun x => Pw g (x + a) := by
  funext x
  refine congrArg (· / 6) (sum_congr rfl fun j _ => ?_)
  show g (x + Pi.single j 1 + a) + g (x - Pi.single j 1 + a) = g (x + a + Pi.single j 1) + g (x + a - Pi.single j 1)
  rw [show x + Pi.single j 1 + a = x + a + Pi.single j 1 by abel, show x - Pi.single j 1 + a = x + a - Pi.single j 1 by abel]

theorem it_shift (j : ℕ) (a : Tor 3 n) : ∀ g : Tor 3 n → ℝ, Pw^[j] (fun x => g (x + a)) = fun x => (Pw^[j] g) (x + a) := by
  induction j with
  | zero => intro g; rfl
  | succ j ih => intro g; rw [iterate_succ_apply, Pw_shift, ih, iterate_succ_apply]

theorem Pw_sum {ι : Type*} (I : Finset ι) (k : ℝ) (b : ι → Tor 3 n → ℝ) : Pw (fun x => k * ∑ i ∈ I, b i x) = fun x => k * ∑ i ∈ I, Pw (b i) x := by
  funext x
  simp only [Pw]
  rw [← sum_div, sum_comm, mul_div_assoc', mul_sum]
  refine congrArg (· / 6) (sum_congr rfl fun j _ => ?_)
  rw [sum_add_distrib, mul_add]

/-- Characters are eigenfunctions. -/
theorem Pw_chr (q : Tor 3 n) (a : ℝ) (x : Tor 3 n) :
    Pw (fun x => a * ((chr q x).re / eps q)) x = a * (1 - eps q / 6) * ((chr q x).re / eps q) := by
  have h2 : ∀ j : Fin 3, (chr q (x + Pi.single j 1)).re + (chr q (x - Pi.single j 1)).re = 2 * (chr q x).re * (chr q (Pi.single j 1)).re := fun j => by
    rw [sub_eq_add_neg x, chr_add, chr_add, chr_neg, Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hE : eps q = (2 - 2 * (chr q (Pi.single 0 1)).re) + (2 - 2 * (chr q (Pi.single 1 1)).re) + (2 - 2 * (chr q (Pi.single 2 1)).re) := by
    rw [eps, Fin.sum_univ_three]
  simp only [Pw, Fin.sum_univ_three]
  linear_combination (a / (6 * eps q)) * h2 0 + (a / (6 * eps q)) * h2 1 + (a / (6 * eps q)) * h2 2 + (a * (chr q x).re / (6 * eps q)) * hE

theorem it_Gr (j : ℕ) : Pw^[j] (Gr : Tor 3 n → ℝ) = fun x => (Vo 3 n)⁻¹ * ∑ q ∈ univ.erase (0 : Tor 3 n), (1 - eps q / 6) ^ j * ((chr q x).re / eps q) := by
  induction j with
  | zero => funext x; show Gr x = _; simp only [pow_zero, one_mul]; rfl
  | succ j ih =>
    rw [iterate_succ_apply', ih, Pw_sum]
    funext x
    refine congrArg ((Vo 3 n)⁻¹ * ·) (sum_congr rfl fun q _ => ?_)
    rw [Pw_chr, pow_succ]

/-- The remainder of the Green function after `2M` steps. -/
noncomputable def rg (n M : ℕ) [NeZero n] : ℝ := (Vo 3 n)⁻¹ * ∑ q ∈ univ.erase (0 : Tor 3 n), (1 - eps q / 6) ^ (2 * M) / eps q
theorem it_Gr_zero (M : ℕ) : (Pw^[2 * M] (Gr : Tor 3 n → ℝ)) 0 = rg n M := by
  rw [it_Gr, rg]
  refine congrArg ((Vo 3 n)⁻¹ * ·) (sum_congr rfl fun q _ => ?_)
  rw [chr_comm, chr_zero, Complex.one_re, mul_one_div]
theorem rg_nonneg (M : ℕ) : 0 ≤ rg n M :=
  mul_nonneg (inv_pos.2 Vo_pos).le (sum_nonneg fun q hq => div_nonneg ((even_two_mul M).pow_nonneg _) (eps_pos (ne_of_mem_erase hq)).le)

section model
variable {T : Type*} [Fintype T] [DecidableEq T]

theorem share_shift (s : Tor 3 n → Option T) (x : Tor 3 n) : share (fun y => s (y + x)) = share s := by
  unfold share; congr 1; exact Equiv.sum_comp (Equiv.addRight x) fun y => fav (s y)

/-- **The infrared bound along walks.** -/
theorem infra_walk [Nonempty T] {w : ℝ} (hw : 0 < w) (ζ : ℝ) (M : ℕ) :
    av w ζ (fun s : Tor 3 n → Option T => fav (s 0) * (Pw^[2 * M] fun y => fav (s y)) 0) - av w ζ (fun s : Tor 3 n → Option T => share s ^ 2)
      ≤ rg n M * av w ζ fun s : Tor 3 n → Option T => Psi w (s (bs ((0, 0) : Tor 3 n × Fin 3))) (s (bt ((0, 0) : Tor 3 n × Fin 3))) := by
  have hV := (Vo_pos (d := 3) (n := n)).ne'
  have hM : ∀ g : Tor 3 n → ℝ, Pw^[M] (Pw^[M] g) = Pw^[2 * M] g := fun g => by rw [two_mul, iterate_add_apply]
  have l1 : ∀ x, lap (Pw^[M] (Gr : Tor 3 n → ℝ)) x = (Pw^[M] fun x => if x = 0 then (1 : ℝ) else 0) x - (Vo 3 n)⁻¹ := fun x => by
    have e : lap (Gr : Tor 3 n → ℝ) = fun x => 1 * (if x = 0 then (1 : ℝ) else 0) + -(Vo 3 n)⁻¹ := funext fun x => by rw [lap_Gr]; ring
    rw [lap_it, e, it_aff]
    show 1 * (Pw^[M] fun x => if x = 0 then (1 : ℝ) else 0) x + -(Vo 3 n)⁻¹ = _
    ring
  have l2 : ∀ g : Tor 3 n → ℝ, ∑ x, lap (Pw^[M] (Gr : Tor 3 n → ℝ)) x * g x = (Pw^[M] g) 0 - (Vo 3 n)⁻¹ * ∑ x, g x := fun g => by
    simp only [l1, sub_mul, sum_sub_distrib, ← mul_sum]
    rw [it_adj]
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  have h1 := infrared_av (T := T) hw ζ (Pw^[M] (Gr : Tor 3 n → ℝ)) (0, 0)
  rw [l2, it_sum, sum_Gr, mul_zero, sub_zero, hM, it_Gr_zero] at h1
  simp only [l2] at h1
  refine le_trans (le_of_eq ?_) h1
  let Y : (Tor 3 n → Option T) → Tor 3 n → ℝ := fun s x => (Pw^[M] fun y => fav (s y)) x - share s
  have a1 : ∀ x, av w ζ (fun s => Y s x ^ 2) = av w ζ fun s => Y s 0 ^ 2 := fun x => by
    rw [← av_shift w ζ x fun s => Y s 0 ^ 2]
    congr 1; funext s
    show ((Pw^[M] fun y => fav (s y)) x - share s) ^ 2 = ((Pw^[M] fun y => fav (s (y + x))) 0 - share fun y => s (y + x)) ^ 2
    rw [share_shift, it_shift M x fun y => fav (s y)]; simp only [zero_add]
  have a3 : ∀ x, av w ζ (fun s : Tor 3 n → Option T => fav (s x) * (Pw^[2 * M] fun y => fav (s y)) x)
      = av w ζ fun s : Tor 3 n → Option T => fav (s 0) * (Pw^[2 * M] fun y => fav (s y)) 0 := fun x => by
    rw [← av_shift w ζ x fun s : Tor 3 n → Option T => fav (s 0) * (Pw^[2 * M] fun y => fav (s y)) 0]
    congr 1; funext s
    rw [it_shift (2 * M) x fun y => fav (s y)]; simp only [zero_add]
  have a2 : ∀ s : Tor 3 n → Option T, ∑ x, Y s x ^ 2 = ∑ x, fav (s x) * (Pw^[2 * M] fun y => fav (s y)) x + -(Vo 3 n) * share s ^ 2 := fun s => by
    have b1 : ∑ x, (Pw^[M] fun y => fav (s y)) x = Vo 3 n * share s := by rw [it_sum, share, mul_inv_cancel_left₀ hV]
    have b2 : ∑ x, (Pw^[M] fun y => fav (s y)) x * (Pw^[M] fun y => fav (s y)) x = ∑ x, fav (s x) * (Pw^[2 * M] fun y => fav (s y)) x := by
      rw [it_adj, hM]
    have b3 : ∑ _x : Tor 3 n, share s ^ 2 = Vo 3 n * share s ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]; rfl
    have b4 : ∀ x, Y s x ^ 2 = (Pw^[M] fun y => fav (s y)) x * (Pw^[M] fun y => fav (s y)) x - 2 * share s * (Pw^[M] fun y => fav (s y)) x + share s ^ 2 :=
      fun x => by show ((Pw^[M] fun y => fav (s y)) x - share s) ^ 2 = _; ring
    simp only [b4]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, b1, b2, b3]; ring
  have a4 : Vo 3 n * av w ζ (fun s => Y s 0 ^ 2)
      = Vo 3 n * av w ζ (fun s : Tor 3 n → Option T => fav (s 0) * (Pw^[2 * M] fun y => fav (s y)) 0) + -(Vo 3 n) * av w ζ fun s : Tor 3 n → Option T => share s ^ 2 := by
    have c1 : ∀ c : ℝ, ∑ _x : Tor 3 n, c = Vo 3 n * c := fun c => by rw [sum_const, card_univ, nsmul_eq_mul]; rfl
    have c2 : ∑ _x : Tor 3 n, av w ζ (fun s => Y s 0 ^ 2) = ∑ x : Tor 3 n, av w ζ fun s => Y s x ^ 2 := sum_congr rfl fun x _ => (a1 x).symm
    rw [← c1, c2, ← av_sum]
    simp only [a2]
    rw [av_add, av_const_mul, av_sum]
    refine congrArg (· + -(Vo 3 n) * av w ζ fun s : Tor 3 n → Option T => share s ^ 2) ((sum_congr rfl fun x _ => a3 x).trans (c1 _))
  have a5 : av w ζ (fun s => Y s 0 ^ 2) = av w ζ (fun s : Tor 3 n → Option T => fav (s 0) * (Pw^[2 * M] fun y => fav (s y)) 0)
      - av w ζ fun s : Tor 3 n → Option T => share s ^ 2 := by
    refine mul_left_cancel₀ hV ?_
    rw [a4]; ring
  rw [← a5]; rfl

/-- The mean commutes with the walk. -/
theorem av_it (w ζ : ℝ) (G : (Tor 3 n → Option T) → ℝ) (j : ℕ) : ∀ (H : (Tor 3 n → Option T) → Tor 3 n → ℝ) (x : Tor 3 n),
    av w ζ (fun s => G s * (Pw^[j] (H s)) x) = (Pw^[j] fun y => av w ζ fun s => G s * H s y) x := by
  induction j with
  | zero => intro H x; rfl
  | succ j ih =>
    intro H x
    simp only [iterate_succ_apply]
    rw [ih fun s => Pw (H s)]
    refine congrFun (congrArg (Pw^[j]) (funext fun y => ?_)) x
    have e : ∀ s, G s * Pw (H s) y = 1 / 6 * ∑ j : Fin 3, (G s * H s (y + Pi.single j 1) + G s * H s (y - Pi.single j 1)) := fun s => by
      simp only [Pw, Fin.sum_univ_three]; ring
    rw [show (fun s => G s * Pw (H s) y) = fun s => 1 / 6 * ∑ j : Fin 3, (G s * H s (y + Pi.single j 1) + G s * H s (y - Pi.single j 1)) from funext e,
      av_const_mul, av_sum]
    simp only [av_add, Pw]; ring

/-- The constant of the chain. -/
noncomputable def Dn (K : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => K * (Dn K j + 1)

theorem Dn_nonneg {K : ℝ} (hK : 0 ≤ K) (j : ℕ) : 0 ≤ Dn K j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact mul_nonneg hK (by linarith)

/-- The energy per bond. -/
noncomputable def Eb (T : Type*) [Fintype T] [DecidableEq T] (n : ℕ) [NeZero n] (β ζ : ℝ) : ℝ :=
  av (Real.exp β - 1) ζ (eqc (T := T) (bs ((0, 0) : Tor 3 n × Fin 3)) (bt ((0, 0) : Tor 3 n × Fin 3)))

theorem av_comb (w ζ K : ℝ) (A B D : (Tor 3 n → Option T) → ℝ) :
    av w ζ (fun s => K * (A s + B s) - D s) = K * (av w ζ A + av w ζ B) - av w ζ D := by
  rw [show (fun s => K * (A s + B s) - D s) = fun s => K * (A s + B s) + -1 * D s from funext fun s => by ring, av_add, av_const_mul, av_const_mul, av_add]; ring

theorem eqc_comm (x y : Tor 3 n) : (eqc x y : (Tor 3 n → Option T) → ℝ) = eqc y x := funext fun _ => if_congr eq_comm rfl rfl

/-- **The chain of three-point inequalities along walks.** -/
theorem chain {β₁ β β' ζ K : ℝ} (h1 : 0 < β₁) (hβ : β₁ ≤ β) (hβ' : β ≤ β') (hζ : 0 ≤ ζ)
    (hK : Real.exp β₁ - 1 + (Fintype.card T + 1) ≤ K * (Real.exp β₁ - 1)) (hK0 : 0 ≤ K) (x : Tor 3 n) (j : ℕ) :
    (Pw^[j] fun y => av (Real.exp β' - 1) ζ (eqc (T := T) x y) - av (Real.exp β - 1) ζ (eqc (T := T) x y)) x
      ≤ Dn K j * (Eb T n β' ζ - Eb T n β ζ) := by
  set d : Tor 3 n → ℝ := fun y => av (Real.exp β' - 1) ζ (eqc (T := T) x y) - av (Real.exp β - 1) ζ (eqc (T := T) x y) with hd
  set dE := Eb T n β' ζ - Eb T n β ζ with hdE
  have near : ∀ (y z : Tor 3 n) (e0 : Tor 3 n × Fin 3), (bs e0 = y ∧ bt e0 = z) ∨ (bs e0 = z ∧ bt e0 = y) → d z ≤ K * d y + K * dE := by
    intro y z e0 he
    have h := three_mono (T := T) h1 hβ hβ' hζ hK x y z e0 he
    rw [av_comb, av_comb] at h
    have hE : ∀ b, av (Real.exp b - 1) ζ (eqc (T := T) y z) = Eb T n b ζ := fun b => by
      have h2 : (eqc y z : (Tor 3 n → Option T) → ℝ) = eqc (bs e0) (bt e0) := by
        rcases he with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
        exact eqc_comm _ _
      rw [h2]; exact av_bond _ ζ (fun a b => if a = b then 1 else 0) e0 (0, 0)
    rw [hE, hE] at h
    simp only [hd, hdE]; linarith
  have step : ∀ y, Pw d y ≤ K * d y + K * dE := fun y => by
    have a1 : ∀ j : Fin 3, d (y + Pi.single j 1) ≤ K * d y + K * dE := fun j => near _ _ (y, j) (Or.inl ⟨rfl, rfl⟩)
    have a2 : ∀ j : Fin 3, d (y - Pi.single j 1) ≤ K * d y + K * dE := fun j => near _ _ (y - Pi.single j 1, j) (Or.inr ⟨rfl, sub_add_cancel _ _⟩)
    simp only [Pw, Fin.sum_univ_three]
    linarith [a1 0, a1 1, a1 2, a2 0, a2 1, a2 2]
  induction j with
  | zero =>
    have e : ∀ b, 0 < b → av (Real.exp b - 1) ζ (eqc (T := T) x x) = 1 := fun b hb => by
      have : (eqc x x : (Tor 3 n → Option T) → ℝ) = fun _ => 1 := funext fun _ => if_pos rfl
      rw [this, av_const (exp_sub_pos hb)]
    show d x ≤ 0 * dE
    simp only [hd]; rw [e _ (h1.trans_le (hβ.trans hβ')), e _ (h1.trans_le hβ)]; simp
  | succ j ih =>
    rw [iterate_succ_apply]
    refine (it_mono j step x).trans ?_
    rw [it_aff]
    have := mul_le_mul_of_nonneg_left ih hK0
    show K * (Pw^[j] d) x + K * dE ≤ K * (Dn K j + 1) * dE
    linarith

/-- **The inequality in finite volume.** `m` the density, `p = 1/q`. -/
theorem fin_ineq [Nonempty T] {β₁ β β' ζ K p : ℝ} (hp : p = 1 / ((Fintype.card T : ℝ) + 1)) (h1 : 0 < β₁) (hβ : β₁ ≤ β) (hβ' : β ≤ β') (hζ : 0 ≤ ζ)
    (hK : Real.exp β₁ - 1 + (Fintype.card T + 1) ≤ K * (Real.exp β₁ - 1)) (hK0 : 0 ≤ K) (M : ℕ) :
    p * tq p (av (Real.exp β' - 1) ζ fun s : Tor 3 n → Option T => fav (s 0))
      ≤ p * tq p (av (Real.exp β - 1) ζ fun s : Tor 3 n → Option T => fav (s 0))
        + (av (Real.exp β - 1) ζ (fun s : Tor 3 n → Option T => share s ^ 2) - (av (Real.exp β - 1) ζ fun s : Tor 3 n → Option T => fav (s 0)) ^ 2)
        + rg n M * (3 / 2 * cw T (Real.exp β - 1)) + p * (Dn K (2 * M) * (Eb T n β' ζ - Eb T n β ζ)) := by
  have hb := h1.trans_le hβ
  have hw := exp_sub_pos hb
  have hw' := exp_sub_pos (hb.trans_le hβ')
  have hp0 : 0 < p := by rw [hp]; positivity
  have c1 := chain (T := T) (n := n) h1 hβ hβ' hζ hK hK0 0 (2 * M)
  rw [it_sub] at c1
  have c1' : (Pw^[2 * M] fun y => av (Real.exp β' - 1) ζ (eqc (T := T) (0 : Tor 3 n) y)) 0 - (Pw^[2 * M] fun y => av (Real.exp β - 1) ζ (eqc (T := T) (0 : Tor 3 n) y)) 0
      ≤ Dn K (2 * M) * (Eb T n β' ζ - Eb T n β ζ) := c1
  have c2 : tq p (av (Real.exp β' - 1) ζ fun s : Tor 3 n → Option T => fav (s 0)) ≤ (Pw^[2 * M] fun y => av (Real.exp β' - 1) ζ (eqc (T := T) (0 : Tor 3 n) y)) 0 := by
    have h := it_mono (2 * M) (fun y : Tor 3 n => pair_lower (T := T) hw' hζ (0 : Tor 3 n) y) 0
    rw [it_const, ← hp] at h; exact h
  have c3 : p * (Pw^[2 * M] fun y => av (Real.exp β - 1) ζ (eqc (T := T) (0 : Tor 3 n) y)) 0
      ≤ (Pw^[2 * M] fun y => av (Real.exp β - 1) ζ fun s : Tor 3 n → Option T => fav (s 0) * fav (s y)) 0
        + (p * tq p (av (Real.exp β - 1) ζ fun s : Tor 3 n → Option T => fav (s 0)) - (av (Real.exp β - 1) ζ fun s : Tor 3 n → Option T => fav (s 0)) ^ 2) := by
    have h := it_mono (2 * M) (f := fun y => p * av (Real.exp β - 1) ζ (eqc (T := T) (0 : Tor 3 n) y) + 0)
      (g := fun y => 1 * (av (Real.exp β - 1) ζ fun s : Tor 3 n → Option T => fav (s 0) * fav (s y))
        + (p * tq p (av (Real.exp β - 1) ζ fun s : Tor 3 n → Option T => fav (s 0)) - (av (Real.exp β - 1) ζ fun s : Tor 3 n → Option T => fav (s 0)) ^ 2))
      (fun y => by have := pair_upper (T := T) hw hζ (0 : Tor 3 n) y; rw [← hp] at this; linarith) 0
    rw [it_aff, it_aff] at h
    have h' : p * (Pw^[2 * M] fun y => av (Real.exp β - 1) ζ (eqc (T := T) (0 : Tor 3 n) y)) 0 + 0
        ≤ 1 * (Pw^[2 * M] fun y => av (Real.exp β - 1) ζ fun s : Tor 3 n → Option T => fav (s 0) * fav (s y)) 0
          + (p * tq p (av (Real.exp β - 1) ζ fun s : Tor 3 n → Option T => fav (s 0)) - (av (Real.exp β - 1) ζ fun s : Tor 3 n → Option T => fav (s 0)) ^ 2) := h
    linarith
  have c4 := infra_walk (T := T) (n := n) hw ζ M
  rw [av_it] at c4
  have c5 := C_le (T := T) (d := 3) (n := n) hw ζ (by norm_num) (0, 0)
  push_cast at c5
  have c6 := mul_le_mul_of_nonneg_left (show av (Real.exp β - 1) ζ (fun s : Tor 3 n → Option T => Psi (Real.exp β - 1) (s (bs ((0, 0) : Tor 3 n × Fin 3)))
    (s (bt ((0, 0) : Tor 3 n × Fin 3)))) ≤ 3 / 2 * cw T (Real.exp β - 1) by linarith) (rg_nonneg (n := n) M)
  have c7 := mul_le_mul_of_nonneg_left c1' hp0.le
  have c8 := mul_le_mul_of_nonneg_left c2 hp0.le
  linarith
end model

end Potts

#print axioms Potts.fin_ineq
