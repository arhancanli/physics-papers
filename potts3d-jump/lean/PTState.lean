/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PTInfra

/-!
# The Gibbs state on the torus and its symmetries

`av w ζ F` is the mean of `F` with the Gibbs weight `gw`. It is invariant under translations and under permutations of the axes, so the mean of a
function of the two ends of a bond is the same for all bonds (`av_bond`).
-/

open Finset

namespace Potts
variable {T : Type*} [Fintype T] [DecidableEq T] {d n : ℕ} [NeZero n]

/-- The partition function. -/
noncomputable def Zp (T : Type*) [Fintype T] [DecidableEq T] (d n : ℕ) [NeZero n] (w ζ : ℝ) : ℝ := ∑ s : Tor d n → Option T, gw w ζ s
/-- The mean in the Gibbs state. -/
noncomputable def av (w ζ : ℝ) (F : (Tor d n → Option T) → ℝ) : ℝ := (∑ s, gw w ζ s * F s) / Zp T d n w ζ

theorem Zp_pos {w : ℝ} (hw : 0 < w) (ζ : ℝ) : 0 < Zp T d n w ζ := sum_pos (fun _ _ => gw_pos hw ζ _) univ_nonempty

theorem av_mono {w : ℝ} (hw : 0 < w) (ζ : ℝ) {F G : (Tor d n → Option T) → ℝ} (h : ∀ s, F s ≤ G s) : av w ζ F ≤ av w ζ G :=
  div_le_div_of_nonneg_right (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (gw_pos hw ζ s).le) (Zp_pos hw ζ).le

theorem av_const {w : ℝ} (hw : 0 < w) (ζ c : ℝ) : av w ζ (fun _ : Tor d n → Option T => c) = c := by
  rw [av, ← sum_mul]; exact mul_div_cancel_left₀ c (Zp_pos hw ζ).ne'

theorem av_add (w ζ : ℝ) (F G : (Tor d n → Option T) → ℝ) : av w ζ (fun s => F s + G s) = av w ζ F + av w ζ G := by
  simp only [av, mul_add, sum_add_distrib, add_div]

theorem av_const_mul (w ζ c : ℝ) (F : (Tor d n → Option T) → ℝ) : av w ζ (fun s => c * F s) = c * av w ζ F := by
  rw [av, av, ← mul_div_assoc, mul_sum]; congr 1; exact sum_congr rfl fun s _ => by ring

theorem av_sum {ι : Type*} (I : Finset ι) (w ζ : ℝ) (F : ι → (Tor d n → Option T) → ℝ) :
    av w ζ (fun s => ∑ i ∈ I, F i s) = ∑ i ∈ I, av w ζ (F i) := by
  simp only [av, mul_sum]; rw [sum_comm, sum_div]

/-- A symmetry of the torus is a symmetry of the Gibbs state. -/
theorem av_sym (w ζ : ℝ) (π : Equiv.Perm (Tor d n)) (β : Equiv.Perm (Tor d n × Fin d)) (h1 : ∀ e, bs (β e) = π (bs e))
    (h2 : ∀ e, bt (β e) = π (bt e)) (F : (Tor d n → Option T) → ℝ) : av w ζ (fun s => F (s ∘ π)) = av w ζ F := by
  have hg : ∀ s : Tor d n → Option T, gw w ζ (s ∘ π) = gw w ζ s := fun s => by
    unfold gw
    congr 1
    · exact Equiv.prod_comp π fun x => Real.exp (ζ * fav (s x))
    · rw [← Equiv.prod_comp β fun e => Wq w (s (bs e)) (s (bt e))]
      exact prod_congr rfl fun e _ => by rw [h1, h2]; rfl
  unfold av
  congr 1
  refine Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl _)) _ _ fun s => ?_
  have : (Equiv.arrowCongr π.symm (Equiv.refl (Option T))) s = s ∘ π := by funext x; simp [Equiv.arrowCongr]
  rw [this, hg]

theorem av_shift (w ζ : ℝ) (a : Tor d n) (F : (Tor d n → Option T) → ℝ) : av w ζ (fun s => F fun x => s (x + a)) = av w ζ F :=
  av_sym w ζ (Equiv.addRight a) ((Equiv.addRight a).prodCongr (Equiv.refl _)) (fun _ => rfl)
    (fun e => by simp only [bt, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, Equiv.refl_apply]; abel) F

/-- A permutation of the axes. -/
def axes (σ : Equiv.Perm (Fin d)) : Equiv.Perm (Tor d n) := ⟨fun x => x ∘ σ, fun x => x ∘ σ.symm, fun x => by funext; simp, fun x => by funext; simp⟩

theorem av_axes (w ζ : ℝ) (σ : Equiv.Perm (Fin d)) (F : (Tor d n → Option T) → ℝ) : av w ζ (fun s => F (s ∘ axes σ)) = av w ζ F :=
  av_sym w ζ (axes σ) ((axes σ).prodCongr σ.symm) (fun _ => rfl) (fun e => by
    funext k
    simp only [bt, axes, Equiv.prodCongr_apply, Prod.map, Equiv.coe_fn_mk, Pi.add_apply, Function.comp_apply, Pi.single_apply, Equiv.eq_symm_apply]) F

/-- All sites are equivalent. -/
theorem av_site (w ζ : ℝ) (F : Option T → ℝ) (x : Tor d n) : av w ζ (fun s : Tor d n → Option T => F (s x)) = av w ζ fun s : Tor d n → Option T => F (s 0) := by
  rw [← av_shift w ζ x fun s : Tor d n → Option T => F (s 0)]; simp only [zero_add]

/-- All bonds are equivalent. -/
theorem av_bond (w ζ : ℝ) (F : Option T → Option T → ℝ) (e e' : Tor d n × Fin d) :
    av w ζ (fun s : Tor d n → Option T => F (s (bs e)) (s (bt e))) = av w ζ fun s : Tor d n → Option T => F (s (bs e')) (s (bt e')) := by
  have h1 : ∀ e : Tor d n × Fin d, av w ζ (fun s : Tor d n → Option T => F (s (bs e)) (s (bt e)))
      = av w ζ fun s : Tor d n → Option T => F (s 0) (s (Pi.single e.2 1)) := fun e => by
    rw [← av_shift w ζ e.1 fun s : Tor d n → Option T => F (s 0) (s (Pi.single e.2 1))]
    simp only [zero_add, bs, bt, add_comm (Pi.single e.2 1 : Tor d n) e.1]
  have h2 : ∀ i j : Fin d, av w ζ (fun s : Tor d n → Option T => F (s 0) (s (Pi.single i 1)))
      = av w ζ fun s : Tor d n → Option T => F (s 0) (s (Pi.single j 1)) := fun i j => by
    rw [← av_axes w ζ (Equiv.swap i j) fun s : Tor d n → Option T => F (s 0) (s (Pi.single j 1))]
    have e0 : axes (Equiv.swap i j) (0 : Tor d n) = 0 := rfl
    have e1 : axes (Equiv.swap i j) (Pi.single j 1 : Tor d n) = Pi.single i 1 := by
      funext k
      simp only [axes, Equiv.coe_fn_mk, Function.comp_apply, Pi.single_apply]
      congr 1
      rw [eq_iff_iff, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    show _ = av w ζ fun s : Tor d n → Option T => F (s (axes (Equiv.swap i j) 0)) (s (axes (Equiv.swap i j) (Pi.single j 1)))
    rw [e0, e1]
  rw [h1 e, h1 e', h2 e.2 e'.2]

end Potts
