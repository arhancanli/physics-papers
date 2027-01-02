import Heat.Net
import Heat.Trace
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The torus `(ℤ/2r)^d` and its mirrors

`wnet F R`: the network on the torus; the state of a vertex is a family of `2 d` labels, one for each half-edge `(i, ±)`. `mirror μ j`: the pair of planes
that cut the bonds from `x_μ = j` and from `x_μ = j + r`. Every bond is cut by a mirror. `torus_nonpos`: the second order is `≤ 0` on the torus.
-/

open Finset Matrix

namespace Heat

theorem head_eq {d L : ℕ} (x : Site d L) (μ : Fin d) : head (x, μ) = Function.update x μ (x μ + 1) := by
  funext ν; by_cases h : ν = μ
  · subst h; simp [head, ev]
  · simp [head, ev, h]

section Ring
variable {n : ℕ} [NeZero n]
instance : NeZero (2 * n) := ⟨by have := NeZero.ne n; omega⟩

theorem val_reflect (z : ZMod (2 * n)) : (-z - 1).val = 2 * n - 1 - z.val := by
  have h := ZMod.val_lt z
  have hn := NeZero.ne n
  have e : (-z - 1 : ZMod (2 * n)) = ((2 * n - 1 - z.val : ℕ) : ZMod (2 * n)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, ZMod.natCast_zmod_val]
    push_cast; ring
  rw [e, ZMod.val_natCast_of_lt (by omega)]

theorem val_succ (z : ZMod (2 * n)) (h : z.val ≠ 2 * n - 1) : (z + 1).val = z.val + 1 := by
  have h1 := ZMod.val_lt z
  have e : (z + 1 : ZMod (2 * n)) = ((z.val + 1 : ℕ) : ZMod (2 * n)) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [e, ZMod.val_natCast_of_lt (by omega)]

theorem eq_neg_one_iff (z : ZMod (2 * n)) : z.val = 2 * n - 1 ↔ z = -1 := by
  have h := val_reflect (0 : ZMod (2 * n))
  simp only [neg_zero, zero_sub, ZMod.val_zero, Nat.sub_zero] at h
  rw [← h]
  exact ⟨fun h' => ZMod.val_injective _ h', fun h' => by rw [h']⟩

theorem val_reflect2 (z : ZMod (2 * n)) (h : z.val ≠ 2 * n - 1) : (-z - 2).val = 2 * n - 2 - z.val := by
  have e : (-z - 2 : ZMod (2 * n)) = -(z + 1) - 1 := by ring
  rw [e, val_reflect, val_succ z h]; omega
end Ring

section Planes
variable {d r : ℕ} [NeZero r] (μ : Fin d) (j : ZMod (2 * r))

/-- Distance to the first layer of the left half. -/
def yT (x : Site d (2 * r)) : ZMod (2 * r) := x μ - (j + 1)
/-- The reflection `x_μ ↦ 2 j + 1 - x_μ`. -/
def rT (x : Site d (2 * r)) : Site d (2 * r) := Function.update x μ (2 * j + 1 - x μ)
/-- The left half. -/
def leftT (x : Site d (2 * r)) : Bool := decide ((yT μ j x).val < r)
/-- The reflection of bonds. -/
def θT (b : Bond d (2 * r)) : Bond d (2 * r) := if b.2 = μ then (rT μ j (head b), b.2) else (rT μ j b.1, b.2)
/-- The side of a bond. -/
def sideT (b : Bond d (2 * r)) : SignType :=
  if b.2 = μ then (if (yT μ j b.1).val = r - 1 ∨ (yT μ j b.1).val = 2 * r - 1 then 0 else if (yT μ j b.1).val < r then -1 else 1)
  else if (yT μ j b.1).val < r then -1 else 1

omit [NeZero r] in
theorem rT_rT (x : Site d (2 * r)) : rT μ j (rT μ j x) = x := by
  unfold rT; rw [Function.update_self, Function.update_idem]
  have : 2 * j + 1 - (2 * j + 1 - x μ) = x μ := by ring
  rw [this, Function.update_eq_self]
omit [NeZero r] in
theorem yT_rT (x : Site d (2 * r)) : yT μ j (rT μ j x) = - yT μ j x - 1 := by
  unfold yT rT; rw [Function.update_self]; ring
omit [NeZero r] in
theorem yT_head (x : Site d (2 * r)) : yT μ j (head (x, μ)) = yT μ j x + 1 := by
  rw [head_eq]; unfold yT; rw [Function.update_self]; ring
omit [NeZero r] in
theorem yT_head_ne (x : Site d (2 * r)) {ν : Fin d} (h : ν ≠ μ) : yT μ j (head (x, ν)) = yT μ j x := by
  rw [head_eq]; unfold yT; rw [Function.update_of_ne h.symm]
omit [NeZero r] in
theorem rT_head_ne (x : Site d (2 * r)) {ν : Fin d} (h : ν ≠ μ) : rT μ j (head (x, ν)) = head (rT μ j x, ν) := by
  rw [head_eq, head_eq]; unfold rT
  rw [Function.update_of_ne h.symm, Function.update_of_ne h, Function.update_comm h]
omit [NeZero r] in
theorem head_rT_head (x : Site d (2 * r)) : head (rT μ j (head (x, μ)), μ) = rT μ j x := by
  rw [head_eq, head_eq]; unfold rT
  simp only [Function.update_self, Function.update_idem]
  congr 1; ring

theorem leftT_rT (x : Site d (2 * r)) : leftT μ j (rT μ j x) = !leftT μ j x := by
  unfold leftT
  rw [yT_rT, val_reflect]
  have h1 := ZMod.val_lt (yT μ j x)
  by_cases h : (yT μ j x).val < r
  · have : ¬ 2 * r - 1 - (yT μ j x).val < r := by omega
    simp [h, this]
  · have : 2 * r - 1 - (yT μ j x).val < r := by omega
    simp [h, this]

theorem head_eq_rT (x : Site d (2 * r)) (h : (yT μ j x).val = r - 1 ∨ (yT μ j x).val = 2 * r - 1) : head (x, μ) = rT μ j x := by
  have hz : (2 : ZMod (2 * r)) * (r : ZMod (2 * r)) = 0 := by
    have := ZMod.natCast_self (2 * r); push_cast at this; exact this
  have h0 := NeZero.ne r
  have h1 : 2 * yT μ j x = -2 := by
    have h2 : ((yT μ j x).val : ZMod (2 * r)) = yT μ j x := ZMod.natCast_zmod_val _
    rcases h with h | h
    · rw [← h2, h, Nat.cast_sub (by omega), mul_sub, hz]; push_cast; ring
    · rw [← h2, h, Nat.cast_sub (by omega)]; push_cast; rw [hz]; ring
  rw [head_eq]; unfold rT
  congr 1
  unfold yT at h1
  linear_combination h1

theorem side_θT (b : Bond d (2 * r)) : sideT μ j (θT μ j b) = - sideT μ j b := by
  obtain ⟨x, ν⟩ := b
  have h1 := ZMod.val_lt (yT μ j x)
  have h0 := NeZero.ne r
  by_cases h : ν = μ
  · subst h
    simp only [θT, sideT, if_true]
    rw [yT_rT, yT_head]
    have e : - (yT ν j x + 1) - 1 = - yT ν j x - 2 := by ring
    rw [e]
    by_cases h2 : (yT ν j x).val = 2 * r - 1
    · have h3 := (eq_neg_one_iff _).1 h2
      have h4 : - yT ν j x - 2 = yT ν j x := by rw [h3]; ring
      rw [h4]; simp [h2]
    · rw [val_reflect2 _ h2]
      by_cases h3 : (yT ν j x).val = r - 1
      · have : 2 * r - 2 - (yT ν j x).val = r - 1 := by omega
        rw [if_pos (Or.inl this), if_pos (Or.inl h3)]; decide
      · by_cases h4 : (yT ν j x).val < r
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h4]; decide
        · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg h4]
  · simp only [θT, sideT, h, if_false]
    rw [yT_rT, val_reflect]
    by_cases h4 : (yT μ j x).val < r
    · rw [if_neg (by omega), if_pos h4]; decide
    · rw [if_pos (by omega), if_neg h4]

theorem side_left_T (b : Bond d (2 * r)) (hb : sideT μ j b = -1) : leftT μ j b.1 = true ∧ leftT μ j (head b) = true := by
  obtain ⟨x, ν⟩ := b
  have h1 := ZMod.val_lt (yT μ j x)
  have h0 := NeZero.ne r
  by_cases h : ν = μ
  · subst h
    simp only [sideT, if_true] at hb
    by_cases h2 : (yT ν j x).val = r - 1 ∨ (yT ν j x).val = 2 * r - 1
    · rw [if_pos h2] at hb; exact absurd hb (by decide)
    · rw [if_neg h2] at hb
      by_cases h3 : (yT ν j x).val < r
      · simp only [leftT, yT_head, decide_eq_true_eq]
        rw [val_succ _ (by omega)]; omega
      · rw [if_neg h3] at hb; exact absurd hb (by decide)
  · simp only [sideT, h, if_false] at hb
    by_cases h3 : (yT μ j x).val < r
    · simp only [leftT, yT_head_ne μ j x h, decide_eq_true_eq]; exact ⟨h3, h3⟩
    · rw [if_neg h3] at hb; exact absurd hb (by decide)

theorem side_zero_T (b : Bond d (2 * r)) (hb : sideT μ j b = 0) :
    b.2 = μ ∧ ((yT μ j b.1).val = r - 1 ∨ (yT μ j b.1).val = 2 * r - 1) := by
  obtain ⟨x, ν⟩ := b
  by_cases h : ν = μ
  · refine ⟨h, ?_⟩
    simp only [sideT, h, if_true] at hb
    by_contra h2
    rw [if_neg h2] at hb
    split_ifs at hb <;> exact absurd hb (by decide)
  · simp only [sideT, h, if_false] at hb
    split_ifs at hb <;> exact absurd hb (by decide)

end Planes

section Word
variable {d r : ℕ} [NeZero r] {W : Type} [Fintype W] [DecidableEq W]


/-- The network on the torus whose vertices carry one label for each half-edge. -/
def wnet (r : ℕ) (F : (Dir d → W) → ℝ) (R : Matrix W W ℝ) : Net (Site d (2 * r)) (Bond d (2 * r)) (Dir d → W) W where
  F := F
  tl := Prod.fst
  hd := head
  p b ω := ω (b.2, true)
  q b ω := ω (b.2, false)
  R := R

/-- The reflection of the labels of a vertex: the two half-edges of direction `μ` are exchanged, `ρ μ` acts on the labels of the others. -/
def mirΘ (ρ : Fin d → W → W) (μ : Fin d) (ω : Dir d → W) (c : Dir d) : W := if c.1 = μ then ω (c.1, !c.2) else ρ μ (ω c)

/-- The mirror. -/
def mirror {F : (Dir d → W) → ℝ} {R : Matrix W W ℝ} {ρ : Fin d → W → W} (hF : ∀ μ ω, F (mirΘ ρ μ ω) = F ω) (hρ : ∀ μ w, ρ μ (ρ μ w) = w)
    (hR : ∀ μ m n, R (ρ μ m) (ρ μ n) = R m n) (μ : Fin d) (j : ZMod (2 * r)) : Mirror (wnet r F R) where
  side := sideT μ j
  θ := θT μ j
  s b := if b.2 = μ then -1 else 1
  invol b := by
    obtain ⟨x, ν⟩ := b
    by_cases h : ν = μ
    · subst h; simp only [θT, if_true]; rw [head_rT_head, rT_rT]
    · simp only [θT, h, if_false]; rw [rT_rT]
  side_θ := side_θT μ j
  s_sq b := by split_ifs <;> norm_num
  s_θ b := by simp only [θT]; split_ifs <;> simp_all
  r := rT μ j
  left := leftT μ j
  Θ := mirΘ ρ μ
  ρ _ := ρ μ
  flip b := decide (b.2 = μ)
  rr := rT_rT μ j
  left_r := leftT_rT μ j
  F_Θ := hF μ
  ΘΘ ω := by funext c; unfold mirΘ; split_ifs <;> simp [hρ]
  s_flip b := by simp
  side_left := side_left_T μ j
  tl_keep b hb := by
    obtain ⟨x, ν⟩ := b
    have h : ν ≠ μ := by simpa using hb
    simp only [wnet, θT, h, if_false]; exact ⟨trivial, (rT_head_ne μ j x h).symm⟩
  tl_flip b hb := by
    obtain ⟨x, ν⟩ := b
    have h : ν = μ := by simpa using hb
    subst h; simp only [wnet, θT, if_true]; exact ⟨trivial, head_rT_head ν j x⟩
  p_keep b ω hb := by
    have h : b.2 ≠ μ := by simpa using hb
    simp only [wnet, θT, mirΘ, h, if_false]; exact ⟨trivial, trivial⟩
  p_flip b ω hb := by
    have h : b.2 = μ := by simpa using hb
    simp only [wnet, θT, mirΘ, h, if_true]; exact ⟨rfl, rfl⟩
  ρ_inj _ := (show Function.Involutive (ρ μ) from hρ μ).injective
  R_ρ _ := hR μ
  cut b hb := by
    obtain ⟨h1, h2⟩ := side_zero_T μ j b hb
    obtain ⟨x, ν⟩ := b
    simp only at h1 h2; subst h1
    have h3 := head_eq_rT ν j x h2
    refine ⟨?_, by simp, h3⟩
    simp only [θT, if_true]; rw [h3, rT_rT]

/-- **The second order is `≤ 0` on the torus**, for every field `h` on the bonds. -/
theorem torus_nonpos {F : (Dir d → W) → ℝ} {R : Matrix W W ℝ} {ρ : Fin d → W → W} (hF : ∀ μ ω, F (mirΘ ρ μ ω) = F ω)
    (hρ : ∀ μ w, ρ μ (ρ μ w) = w) (hR : ∀ μ m n, R (ρ μ m) (ρ μ n) = R m n) (hA : Rᵀ = -R) (h : Bond d (2 * r) → ℝ) :
    ((wnet r F R).Z h).c2 ≤ 0 := by
  refine (wnet r F R).nonpos hA (P := Fin d × ZMod (2 * r)) (fun i => mirror hF hρ hR i.1 i.2) (fun b => ⟨(b.2, b.1 b.2), ?_⟩) h
  have h0 := NeZero.ne r
  have e : yT b.2 (b.1 b.2) b.1 = -1 := by unfold yT; ring
  change sideT b.2 (b.1 b.2) b = 0
  unfold sideT; rw [if_pos rfl, e, if_pos (Or.inr ((eq_neg_one_iff _).2 rfl))]

end Word
end Heat
