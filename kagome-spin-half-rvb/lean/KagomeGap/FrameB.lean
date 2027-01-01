import KagomeGap.FrameB1

/-! `frame`: for every step of `K'` that is not the first one there is a shape -/

namespace KagomeGap.Kagome
open Finset

theorem frame_two {l c i a j b : ℕ} (hl : 1 ≤ l) (hc : i + 2 ≤ c) (hc' : c + l + 2 ≤ i + a) {E : Site} (bE : ∀ β, InB i a j b E β) (oE : OnLine l c j E)
    (F : ∃ S, (∀ β, InB i a j b S β) ∧ OnLine l c j S ∧ ht S < ht E) (dE : E.d = 2) : Fr l c i a j b E := by
  have hl' := hl
  obtain ⟨S, bS, oS, lt⟩ := F
  have s1 := bS true
  have s2 := bS false
  obtain ⟨ρ', W', g1, g2, g3, -, gk, g⟩ := on_split hl oS
  clear bS oS
  have t1 := bE true
  have t2 := bE false
  obtain ⟨ρ, W, h1, h2, h3, hW, hk, h⟩ := on_split hl oE
  clear bE oE
  obtain ⟨x, y, d⟩ := E
  dsimp only at dE; subst dE
  obtain ⟨-, h4, h5⟩ := h.resolve_left (fun q => absurd (show (2 : Fin 3) = 1 from q.1) (by decide))
  dsimp only at h1 h5
  simp only [InB, c2t, c2f, r2t, r2f] at t1 t2
  have vS : (-2 : ℤ) ≤ S.y - S.x - 3 * j ∧ S.y - S.x < y - x := by
    obtain ⟨x', y', d'⟩ := S
    simp only [ht] at lt
    refine ⟨?_, lt⟩
    rcases g with ⟨gd, -, -⟩ | ⟨gd, -, -⟩ <;> dsimp only at gd <;> subst gd
    · simp only [InB, c1t, c1f, r1t, r1f] at s1 s2; (try dsimp only); omega
    · simp only [InB, c2t, c2f, r2t, r2f] at s1 s2; (try dsimp only); omega
  clear g g1 g2 g3 gk s1 s2 lt
  have W0 : 0 ≤ W := by omega
  obtain ⟨c₀, n₀, t, e1, e2, e3, t0⟩ : ∃ c₀ n₀ t : ℤ, 2 * x + y = 3 * c₀ - t ∧ y - x = 3 * n₀ + 2 * t ∧ ρ = 9 * l - 6 * (c₀ - c) + 2 * t ∧ (t = 0 ∨ t = 1 ∨ t = 2) := by
    refine ⟨(2 * x + y + 2) / 3, (y - x - 2 * (3 * ((2 * x + y + 2) / 3) - (2 * x + y))) / 3, 3 * ((2 * x + y + 2) / 3) - (2 * x + y), ?_, ?_, ?_, ?_⟩ <;> omega
  have e4 : n₀ = j + 3 * l + 3 * W - 2 * (c₀ - c) := by omega
  have b1 : (c : ℤ) < c₀ ∧ c₀ ≤ c + l := by rcases t0 with rfl | rfl | rfl <;> omega
  have b2 : (j : ℤ) + 1 ≤ n₀ := by omega
  clear vS h1 hk W0 h3 h4 hl
  rcases t0 with rfl | rfl | rfl
  · obtain rfl : x = c₀ - n₀ := by omega
    obtain rfl : y = c₀ + 2 * n₀ := by omega
    exact two0 hl' hc hc' hW e4 b1 b2 (by omega)
  · obtain rfl : x = c₀ - n₀ - 1 := by omega
    obtain rfl : y = c₀ + 2 * n₀ + 1 := by omega
    exact two1 hl' hc hc' hW e4 b1 b2 (by omega)
  · obtain rfl : x = c₀ - n₀ - 2 := by omega
    obtain rfl : y = c₀ + 2 * n₀ + 2 := by omega
    exact two2 hl' hc hc' hW e4 b1 b2 (by omega)

theorem frame {l c i a j b : ℕ} (hl : 1 ≤ l) (hc : i + 2 ≤ c) (hc' : c + l + 2 ≤ i + a) {E : Site} (bE : ∀ β, InB i a j b E β) (oE : OnLine l c j E)
    (F : ∃ S, (∀ β, InB i a j b S β) ∧ OnLine l c j S ∧ ht S < ht E) : Fr l c i a j b E := by
  have o := oE
  rcases o with o | o
  · exact frame_one hl hc hc' bE oE o.1
  · exact frame_two hl hc hc' bE oE F o.1
#print axioms frame
end KagomeGap.Kagome
