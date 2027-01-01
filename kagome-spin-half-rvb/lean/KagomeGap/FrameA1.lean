import KagomeGap.FrameA0

/-! The steps `u₁`, second and third position -/

namespace KagomeGap.Kagome
open Finset

theorem one1 {l c i a j b : ℕ} (hl : 1 ≤ l) (hc : i + 2 ≤ c) (hc' : c + l + 2 ≤ i + a) {c₀ n₀ W : ℤ} (hW : ∃ k, W = l * k) (e4 : n₀ = j + 3 * W + (c₀ - c)) (b1 : (c : ℤ) ≤ c₀ ∧ c₀ < c + l) (b2 : (j : ℤ) ≤ n₀) (b3 : n₀ + 1 < j + b)
    (low : ∀ c' : ℕ, (c' : ℤ) = c - 1 → n₀ = j → c₀ = c → ∀ S, (∀ β, InB i a j b S β) → OnLine l c j S → ht S < ht ⟨c₀ - n₀, c₀ + 2 * n₀ + 1, 1⟩ → ∀ β, TT c' j [(1, 0)] S β) : Fr l c i a j b ⟨c₀ - n₀, c₀ + 2 * n₀ + 1, 1⟩ := by
  obtain ⟨c', hc1⟩ : ∃ c' : ℕ, (c' : ℤ) = c₀ - 1 := ⟨(c₀ - 1).toNat, by omega⟩
  have hW' : ∃ k, W - l = l * k := by obtain ⟨k, rfl⟩ := hW; exact ⟨k - 1, by ring⟩
  by_cases z : n₀ = j
  · obtain rfl : c₀ = c := by
      have hk : 0 ≤ W ∨ W ≤ -l := by
        obtain ⟨k, rfl⟩ := hW
        rcases le_or_gt 0 k with q | q
        · exact Or.inl (mul_nonneg (by omega) q)
        · right; nlinarith
      omega
    refine ⟨c', j, [(1, 0), (2, 0), (1, 1)], by decide, by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega, fun β => ?_, Or.inr fun S bS oS lt β => ?_⟩
    · cases β
      · exact inTT 1 1 (by geo) (by geo) (by decide)
      · exact inTT 2 0 (by geo) (by geo) (by decide)
    · obtain ⟨q, hq, h⟩ := low c' hc1 z rfl S bS oS lt β
      exact ⟨q, by rw [List.mem_singleton.1 hq]; decide, h⟩
  · obtain ⟨n', hn'⟩ : ∃ n' : ℕ, (n' : ℤ) = n₀ - 1 := ⟨(n₀ - 1).toNat, by omega⟩
    have mk := @mkL l c i a j b ⟨c₀ - n₀, c₀ + 2 * n₀ + 1, 1⟩ c' n' [(1, 0), (1, 1), (2, 1), (1, 2)] (by decide) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega) (inTT 2 1 (by geo) (by geo) (by decide)) (inTT 1 2 (by geo) (by geo) (by decide))
    by_cases u : c₀ = c
    · exact mk ⟨c₀ - n₀ + 2, c₀ + 2 * n₀ - 2, 2⟩ (on_mk (9 * l - 4) (W - l) (by geo) (by omega) (by omega) hW' (Or.inr ⟨rfl, by omega, by geo⟩)) (by geo) (by geo) (by geo)
        (inTT 1 0 (by geo) (by geo) (by decide)) (notTT 2 0 (by geo) (by geo) (by decide))
    · exact mk ⟨c₀ - n₀, c₀ + 2 * n₀ - 2, 1⟩ (on_mk (3 * (c₀ - c) - 2) W (by geo) (by omega) (by omega) hW (Or.inl ⟨rfl, by omega, by geo⟩)) (by geo) (by geo) (by geo)
        (inTT 1 0 (by geo) (by geo) (by decide)) (notTT 0 1 (by geo) (by geo) (by decide))

theorem one2 {l c i a j b : ℕ} (hl : 1 ≤ l) (hc : i + 2 ≤ c) (hc' : c + l + 2 ≤ i + a) {c₀ n₀ W : ℤ} (hW : ∃ k, W = l * k) (e4 : n₀ = j + 3 * W + (c₀ - c)) (b1 : (c : ℤ) ≤ c₀ ∧ c₀ < c + l) (b2 : (j : ℤ) ≤ n₀) (b3 : n₀ + 1 < j + b) : Fr l c i a j b ⟨c₀ - n₀, c₀ + 2 * n₀ + 2, 1⟩ := by
  obtain ⟨c', hc1⟩ : ∃ c' : ℕ, (c' : ℤ) = c₀ - 1 := ⟨(c₀ - 1).toNat, by omega⟩
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ, (n' : ℤ) = n₀ := ⟨n₀.toNat, by omega⟩
  exact @mkL l c i a j b ⟨c₀ - n₀, c₀ + 2 * n₀ + 2, 1⟩ c' n' [(2, 0), (2, 1)] (by decide) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega) (inTT 2 1 (by geo) (by geo) (by decide)) (inTT 2 1 (by geo) (by geo) (by decide))
      ⟨c₀ - n₀, c₀ + 2 * n₀ + 1, 1⟩ (on_mk (3 * (c₀ - c) + 1) W (by geo) (by omega) (by omega) hW (Or.inl ⟨rfl, by omega, by geo⟩)) (by geo) (by geo) (by geo)
      (inTT 2 0 (by geo) (by geo) (by decide)) (notTT 1 1 (by geo) (by geo) (by decide))

end KagomeGap.Kagome
