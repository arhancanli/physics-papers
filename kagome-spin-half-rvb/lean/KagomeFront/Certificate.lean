/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Cells

/-! # Lemma 5.1: what is linear algebra, what is geometry, what is the certificate

`step_split`: the linear algebra of Lemma 5.1, for any two forms with `lo ρ ≤ ρ' ≤ hi ρ`.  `LocalModel`: Lemma 3.1 (locality) with the symmetries of the lattice, a statement about the model (paper only).
**`Certificate`: the one hypothesis about numbers**, seven pairs of explicit finite matrices (`form`, entries in `ℚ(√2)`) and seven numbers; finite, nothing else of the model enters.  `model_of_certificate`: both together give the `Model` of Cells.lean. -/

namespace KagomeFront

open Win Finset

/-- positive semidefinite, for a real form on a finite set of labels -/
structure Psd {n : Type} [Fintype n] (A : n → n → ℝ) : Prop where
  symm : ∀ i j, A i j = A j i
  pos : ∀ v : n → ℝ, 0 ≤ ∑ i, ∑ j, v i * A i j * v j

section
variable {n : Type} [Fintype n] {A P W : n → n → ℝ}

theorem Psd.add {A B : n → n → ℝ} (a : Psd A) (b : Psd B) : Psd (A + B) := ⟨fun i j => by simp only [Pi.add_apply]; rw [a.symm, b.symm], fun v => by
  have : ∑ i, ∑ j, v i * (A + B) i j * v j = ∑ i, ∑ j, v i * A i j * v j + ∑ i, ∑ j, v i * B i j * v j := by
    simp only [← Finset.sum_add_distrib, Pi.add_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [this]; exact add_nonneg (a.pos v) (b.pos v)⟩

theorem Psd.smul (a : Psd A) {c : ℝ} (hc : 0 ≤ c) : Psd (c • A) := ⟨fun i j => by simp only [Pi.smul_apply]; rw [a.symm], fun v => by
  have : ∑ i, ∑ j, v i * (c • A) i j * v j = c * ∑ i, ∑ j, v i * A i j * v j := by
    simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [this]; exact mul_nonneg hc (a.pos v)⟩

/-- `f(X) ≤ f` for a window with the forms `P = ρ_X` and `W = ρ_X^w` -/
def Cert (P W : n → n → ℝ) (f : ℝ) : Prop := ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ 1 - lo / hi ≤ f ∧ Psd (W - lo • P) ∧ Psd (hi • P - W)

theorem Cert.psd {f : ℝ} (c : Cert P W f) : Psd P := by
  obtain ⟨lo, hi, -, h, -, a, b⟩ := c
  have d : 0 < hi - lo := by linarith
  have e : P = (hi - lo)⁻¹ • ((W - lo • P) + (hi • P - W)) := by
    ext i j
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  rw [e]; exact (a.add b).smul (inv_nonneg.2 d.le)

/-- **Lemma 5.1, the linear algebra**: `φ`, `ψ`: the functional and the one with `e₀` cut, as linear functions of the form of the window -/
theorem step_split {f : ℝ} (c : Cert P W f) (f0 : 0 < f) (f1 : f < 1) (φ ψ : (n → n → ℝ) →ₗ[ℝ] ℝ) (hφ : ∀ A, Psd A → 0 ≤ φ A) (h : 0 < φ P) :
    0 < φ W ∧ ∃ σ, Psd σ ∧ 0 < φ σ ∧ ψ P / φ P = (1 - f) * (ψ W / φ W) + f * (ψ σ / φ σ) := by
  have hP := c.psd
  obtain ⟨lo, hi, l0, l1, hf, a, b⟩ := c
  have h0 : 0 < hi := l0.trans l1
  have e1 : lo * φ P ≤ φ W := by
    have := hφ _ a
    rw [map_sub, map_smul, smul_eq_mul] at this; linarith
  have w0 : 0 < φ W := lt_of_lt_of_le (mul_pos l0 h) e1
  have f2 : (1 - f) * hi ≤ lo := by
    have : 1 - f ≤ lo / hi := by linarith
    rwa [le_div_iff₀ h0] at this
  obtain ⟨c, hc⟩ : ∃ c, c = (1 - f) * φ P / φ W := ⟨_, rfl⟩
  have cW : c * φ W = (1 - f) * φ P := by rw [hc]; field_simp
  have c0 : 0 ≤ c := by rw [hc]; exact div_nonneg (mul_nonneg (by linarith) h.le) w0.le
  have c1 : c * hi ≤ 1 := by
    have : c * hi * φ W ≤ 1 * φ W := by
      calc c * hi * φ W = (1 - f) * hi * φ P := by linear_combination hi * cW
        _ ≤ lo * φ P := mul_le_mul_of_nonneg_right f2 h.le
        _ ≤ 1 * φ W := by linarith
    exact le_of_mul_le_mul_right this w0
  have s : Psd (P - c • W) := by
    have e : P - c • W = (1 - c * hi) • P + c • (hi • P - W) := by
      ext i j
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [e]; exact (hP.smul (by linarith)).add (b.smul c0)
  have s1 : φ (P - c • W) = f * φ P := by rw [map_sub, map_smul, smul_eq_mul, cW]; ring
  have s2 : ψ (P - c • W) = ψ P - c * ψ W := by rw [map_sub, map_smul, smul_eq_mul]
  refine ⟨w0, _, s, by rw [s1]; exact mul_pos f0 h, ?_⟩
  rw [s1, s2, hc]
  field_simp
  ring

end

/-! ## The seven windows as explicit forms -/

/-- the three sides of a triangle, anticlockwise -/
def ring3 : Tri → Fin 3 → Win.Step
  | (p, true) => ![(p, 0), ((p.1 + 1, p.2), 2), (p, 1)]
  | (p, false) => ![(p, 1), ((p.1 - 1, p.2 + 1), 0), (p, 2)]

/-- the tensor of a triangle: no pair, or one singlet `(|12⟩ - |21⟩) / √2`, oriented anticlockwise -/
noncomputable def tens (a : Fin 3 → Fin 3) : ℝ := (if ∀ k, a k = 0 then 1 else 0) +
  ∑ k : Fin 3, if a k = 0 then (if a (k + 1) = 1 ∧ a (k + 2) = 2 then 1 / √2 else if a (k + 1) = 2 ∧ a (k + 2) = 1 then -1 / √2 else 0) else 0
/-- the spin of an open step has the value `s` and is used on exactly one side -/
def gs (s a b : Fin 3) : ℝ := if a = 0 ∧ b = s ∨ a = s ∧ b = 0 then 1 else 0
/-- `∑_s |g_s⟩⟨g_s|` -/
def gee (a b a' b' : Fin 3) : ℝ := gs 1 a b * gs 1 a' b' + gs 2 a b * gs 2 a' b'
/-- the functional `ω` at the end of a cut step, `r = 67/64` -/
noncomputable def om (a b : Fin 3) : ℝ := if a = b then (if a = 0 then 1 else 67 / 64) else 0

/-- side `h.2` of the triangle number `h.1` -/
def side (X : List Tri) (h : Fin X.length × Fin 3) : Win.Step := ring3 (X.get h.1) h.2
/-- an open leg of `X` when `C` is cut -/
def Leg (X : List Tri) (C : List Win.Step) (h : Fin X.length × Fin 3) : Prop := side X h ∉ C ∧ ∀ h', side X h' = side X h → h' = h

open Classical in
/-- **the form of the triangles `X` with the steps `C'` cut**, on the labels of the legs that `X` has when `C` is cut (`C ⊆ C'`; `C' = C`: `ρ_X`; `C' = w :: C`: `ρ_X^w`) -/
noncomputable def form (X : List Tri) (C C' : List Win.Step) (x y : {h // Leg X C h} → Fin 3) : ℝ :=
  ∑ a : Fin X.length × Fin 3 → Fin 3, ∑ b : Fin X.length × Fin 3 → Fin 3, (∏ i, tens (fun k => a (i, k)) * tens (fun k => b (i, k))) *
    (∏ h, if l : Leg X C h then gee (a h) (x ⟨h, l⟩) (b h) (y ⟨h, l⟩) else if side X h ∈ C' then om (a h) (b h) else 1) *
    ∏ q : (Fin X.length × Fin 3) × (Fin X.length × Fin 3), if q.1.1 < q.2.1 ∧ side X q.1 = side X q.2 ∧ side X q.1 ∉ C' then gee (a q.1) (a q.2) (b q.1) (b q.2) else 1

def ray (p : ℤ × ℤ) (d k : ℕ) : List Win.Step := (List.range k).map fun i : ℕ => Win.stp (Win.go p d i) d
/-- the steps that are cut for the seven windows of the step from `p` in the direction `d` (Section 2.3); `0`: `S`; `1, 2, 3`: `T_0, T_1, T_2`; `4, 5, 6`: `W_0, W_1, W_2`; `mir`: mirror image -/
def std (k : ℕ) (mir : Bool) (p : ℤ × ℤ) (d : ℕ) : List Win.Step :=
  if k = 0 then ray p ((d + 3) % 6) 2 else
  let j := (k - 1) % 3
  let c := Win.go p ((d + 3) % 6) j
  ray p ((d + 3) % 6) j ++ if 4 ≤ k then ray c ((d + 1) % 6) 3 ++ ray c ((d + 5) % 6) 3 else if mir then ray c ((d + 4) % 6) 3 ++ ray c ((d + 1) % 6) 3 else ray c ((d + 2) % 6) 3 ++ ray c ((d + 5) % 6) 3

/-- the seven numbers, line A -/
noncomputable def seven (k : ℕ) : ℝ := if k = 0 then 434 / 10000 else if k % 3 = 1 then 140 / 10000 else if k % 3 = 2 then 220 / 10000 else 300 / 10000

/-- `X` is the list of the triangles of the window number `k`, of the step from `(0,0)` to `(1,0)` -/
def IsWin (k : ℕ) (X : List Tri) : Prop := X.Nodup ∧ ∀ T, T ∈ X ↔ InWin {s | s ∈ std k false (0, 0) 0} (0, 0) 0 T

open Classical in
/-- **THE CERTIFICATE: the one hypothesis about numbers** (Table 1 of the text, line A).  Finite; programs only. -/
def Certificate : Prop := ∀ k, k < 7 → ∀ X, IsWin k X → Cert (form X (std k false (0, 0) 0) (std k false (0, 0) 0)) (form X (std k false (0, 0) 0) (Win.stp (0, 0) 0 :: std k false (0, 0) 0)) (seven k)

/-- the state looks like the window number `k` near `w`: these steps are cut, and no other step between two triangles of the patch -/
def Looks (k : ℕ) (z : Cell) (w : Try) : Prop := k < 7 ∧ ∃ mir, (∀ s ∈ std k mir w.1 w.2, s ∈ z.M) ∧
  ∀ s ∈ z.M, (∃ T T', T ≠ T' ∧ Near w.1 w.2 T ∧ Near w.1 w.2 T' ∧ s ∈ sides T ∧ s ∈ sides T') → s ∈ std k mir w.1 w.2

/-- the functionals of a state, seen through the window with the forms `P`, `W`: Lemma 3.1 -/
def Local (R : Cell → Set ℝ) (z : Cell) (w : Try) {n : Type} [Fintype n] (P W : n → n → ℝ) : Prop := ∀ x ∈ R z, ∃ φ ψ : (n → n → ℝ) →ₗ[ℝ] ℝ, (∀ A, Psd A → 0 ≤ φ A) ∧ 0 < φ P ∧ x = ψ P / φ P ∧
  (0 < φ W → ψ W / φ W ∈ R (z.cut w)) ∧ ∀ σ, Psd σ → 0 < φ σ → ψ σ / φ σ ∈ R (z.lose w)

open Classical in
/-- **Lemma 3.1 with translations, rotations and mirror images** (paper only; no numbers) -/
def LocalModel (e₀ : Win.Step) (R : Cell → Set ℝ) : Prop := ∀ z w k, z.Free e₀ w → Looks k z w →
  ∃ X, IsWin k X ∧ Local R z w (form X (std k false (0, 0) 0) (std k false (0, 0) 0)) (form X (std k false (0, 0) 0) (Win.stp (0, 0) 0 :: std k false (0, 0) 0))

theorem seven_pos (k : ℕ) : 0 < seven k ∧ seven k < 1 := by unfold seven; split_ifs <;> norm_num

/-- **Lemma 5.1** from the certificate and locality -/
noncomputable def model_of_certificate {e₀ : Win.Step} {R : Cell → Set ℝ} (L : LocalModel e₀ R) (C : Certificate) : Model where
  e₀ := e₀
  R := R
  Num z w f := ∃ k, Looks k z w ∧ f = seven k
  num z w f h := by obtain ⟨k, -, rfl⟩ := h; exact ⟨(seven_pos k).1.le, (seven_pos k).2.le⟩
  split z w f F h x hx := by
    classical
    obtain ⟨k, l, rfl⟩ := h
    obtain ⟨X, i, loc⟩ := L z w k F l
    obtain ⟨φ, ψ, a, b, e, g1, g2⟩ := loc x hx
    obtain ⟨w0, σ, s1, s2, s3⟩ := step_split (C k l.1 X i) (seven_pos k).1 (seven_pos k).2 φ ψ a b
    exact ⟨_, g1 w0, _, g2 σ s1 s2, e.trans s3⟩

end KagomeFront

#print axioms KagomeFront.step_split
#print axioms KagomeFront.model_of_certificate
