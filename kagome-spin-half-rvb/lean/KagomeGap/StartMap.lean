import KagomeGap.StartSym
/-! **The maps of the lattice as `Sym`**: translation `tr`, the mirror images `mir` (`u₀ <-> u₂`) and `fl` (`u₁ <-> u₂`), composition. Own file because of the memory. Used in StartGeo.lean:
**the place `e` of the line `K'` seen from the start cell**, for `l = 1`: three steps `u₁`, three steps `u₂`, and so on. `place_sym`: a symmetry carries `e` to `eS t`, and the steps of `K'` below `e`
to the line with the nodes `x_j = (j+1)/2` (`xs`, width 1). For a step `u₂` the mirror image that exchanges `u₁` and `u₂` (`fl`) is used, for reflected boards `mir`. Only linear arithmetic modulo 9 and 6. -/
namespace KagomeGap.Kagome
open Finset
theorem sext {a b : Site} (h1 : a.x = b.x) (h2 : a.y = b.y) (h3 : a.d = b.d) : a = b := by
  obtain ⟨_, _, _⟩ := a; obtain ⟨_, _, _⟩ := b; simp_all
theorem text {a b : Tri} (h1 : a.x = b.x) (h2 : a.y = b.y) (h3 : a.up = b.up) : a = b := by
  obtain ⟨_, _, _⟩ := a; obtain ⟨_, _, _⟩ := b; simp_all
def p12 : Fin 3 ≃ Fin 3 := ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩
def p02 : Fin 3 ≃ Fin 3 := ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩
/-- the mirror image `u₁ <-> u₂` -/
def flT (t : Tri) : Tri := ⟨-t.x - t.y - (if t.up = true then 1 else 0), t.y, t.up⟩
def flS (s : Site) : Site := ⟨-s.x - s.y - (if s.d = 0 then 1 else 0), s.y, p12 s.d⟩
theorem flT_flT (t : Tri) : flT (flT t) = t := by
  obtain ⟨x, y, u⟩ := t
  cases u <;> refine text ?_ rfl rfl <;> simp only [flT, if_true, if_false, Bool.false_eq_true] <;> omega
theorem flS_flS (s : Site) : flS (flS s) = s := by
  obtain ⟨x, y, d⟩ := s
  refine sext ?_ rfl ?_
  · have : (p12 d = 0) ↔ d = 0 := by revert d; decide
    simp only [flS, this]; omega
  · change p12 (p12 d) = d; revert d; decide
namespace Sym
def one : Sym := ⟨Equiv.refl _, Equiv.refl _, false, false, fun _ => Equiv.refl _, fun _ _ => rfl, fun t => (Bool.xor_false _).symm, fun _ _ => ⟨rfl, rfl⟩⟩
def tr (z : ℤ × ℤ) : Sym where
  g := ⟨mv z, mv (-z.1, -z.2), fun t => text (by simp [mv]) (by simp [mv]) rfl, fun t => text (by simp [mv]) (by simp [mv]) rfl⟩
  G := ⟨mvS z, mvS (-z.1, -z.2), fun t => sext (by simp [mvS]) (by simp [mvS]) rfl, fun t => sext (by simp [mvS]) (by simp [mvS]) rfl⟩
  β := false
  rev := false
  π := fun _ => Equiv.refl _
  side := by
    rintro ⟨x, y, u⟩ k
    cases u <;> fin_cases k <;> refine sext ?_ ?_ ?_ <;> first | rfl | (simp [mv, mvS, Tri.side] <;> omega)
  up := fun t => (Bool.xor_false _).symm
  ori := fun _ _ => ⟨rfl, rfl⟩
def mir : Sym where
  g := ⟨mirT, mirT, fun t => text (by simp [mirT]) (by simp [mirT]) (by simp [mirT]), fun t => text (by simp [mirT]) (by simp [mirT]) (by simp [mirT])⟩
  G := ⟨mirS, mirS, fun t => sext (by simp [mirS]) (by simp [mirS]) (by simp [mirS]), fun t => sext (by simp [mirS]) (by simp [mirS]) (by simp [mirS])⟩
  β := true
  rev := true
  π := fun _ => p02
  side := by
    rintro ⟨x, y, u⟩ k
    cases u <;> fin_cases k <;> refine sext ?_ ?_ ?_ <;> first | rfl | (simp [mirT, mirS, Tri.side, p02] <;> omega)
  up := fun t => by simp [mirT]
  ori := fun _ f => by rw [if_pos rfl]; revert f; decide
def fl : Sym where
  g := ⟨flT, flT, flT_flT, flT_flT⟩
  G := ⟨flS, flS, flS_flS, flS_flS⟩
  β := false
  rev := true
  π := fun t => if t.up = true then p12 else p02
  side := by
    rintro ⟨x, y, u⟩ k
    cases u <;> fin_cases k <;> refine sext ?_ ?_ ?_ <;> first | rfl | (simp [flT, flS, Tri.side, p02, p12] <;> omega)
  up := fun t => (Bool.xor_false _).symm
  ori := fun t f => by rw [if_pos rfl]; cases t.up <;> revert f <;> decide
def comp (Y Z : Sym) : Sym where
  g := Y.g.trans Z.g
  G := Y.G.trans Z.G
  β := xor Y.β Z.β
  rev := xor Y.rev Z.rev
  π := fun t => (Y.π t).trans (Z.π (Y.g t))
  side := fun t k => (Z.side _ _).trans (congrArg Z.G (Y.side t k))
  up := fun t => (Z.up _).trans (by rw [Y.up, Bool.xor_assoc])
  ori := fun t f => by
    have a := Y.ori t f
    have b := Z.ori (Y.g t) (Y.π t f)
    change if xor Y.rev Z.rev = true then Z.π (Y.g t) (Y.π t (f + 1)) = Z.π (Y.g t) (Y.π t f) + 2 ∧ Z.π (Y.g t) (Y.π t (f + 2)) = Z.π (Y.g t) (Y.π t f) + 1 else
      Z.π (Y.g t) (Y.π t (f + 1)) = Z.π (Y.g t) (Y.π t f) + 1 ∧ Z.π (Y.g t) (Y.π t (f + 2)) = Z.π (Y.g t) (Y.π t f) + 2
    cases h1 : Y.rev <;> cases h2 : Z.rev <;> rw [h1] at a <;> rw [h2] at b <;> simp only [if_true, if_false, Bool.false_eq_true, Bool.xor_false, Bool.false_xor, Bool.xor_true, Bool.not_true] at a b ⊢ <;> rw [a.1, a.2]
    · exact b
    · exact b
    · exact ⟨b.2, b.1⟩
    · exact ⟨b.2, b.1⟩
def mm (m : Bool) : Sym := if m = true then mir else one
theorem mm_g (m : Bool) (t : Tri) : (mm m).g t = trT m t := by cases m <;> rfl
theorem mm_G (m : Bool) (s : Site) : (mm m).G s = trS m s := by cases m <;> rfl
end Sym
end KagomeGap.Kagome
