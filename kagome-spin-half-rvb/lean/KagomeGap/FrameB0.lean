import KagomeGap.FrameA1

/-! The steps `u₂` -/

namespace KagomeGap.Kagome
open Finset

theorem two0 {l c i a j b : ℕ} (hl : 1 ≤ l) (hc : i + 2 ≤ c) (hc' : c + l + 2 ≤ i + a) {c₀ n₀ W : ℤ} (hW : ∃ k, W = l * k) (e4 : n₀ = j + 3 * l + 3 * W - 2 * (c₀ - c)) (b1 : (c : ℤ) < c₀ ∧ c₀ ≤ c + l) (b2 : (j : ℤ) + 1 ≤ n₀) (b3 : n₀ < j + b) : Fr l c i a j b ⟨c₀ - n₀, c₀ + 2 * n₀, 2⟩ := by
  obtain ⟨c', hc1⟩ : ∃ c' : ℕ, (c' : ℤ) = c₀ - 1 := ⟨(c₀ - 1).toNat, by omega⟩
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ, (n' : ℤ) = n₀ - 1 := ⟨(n₀ - 1).toNat, by omega⟩
  have mk := @mkL l c i a j b ⟨c₀ - n₀, c₀ + 2 * n₀, 2⟩ c' n' [(1, 0), (1, 1)] (by decide) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega) (inTT 1 1 (by geo) (by geo) (by decide)) (inTT 1 1 (by geo) (by geo) (by decide))
  by_cases u : c₀ = c + l
  · exact mk ⟨c₀ - n₀, c₀ + 2 * n₀ - 2, 1⟩ (on_mk (3 * l - 2) W (by geo) (by omega) (by omega) hW (Or.inl ⟨rfl, by omega, by geo⟩)) (by geo) (by geo) (by geo)
      (inTT 1 0 (by geo) (by geo) (by decide)) (notTT 0 1 (by geo) (by geo) (by decide))
  · exact mk ⟨c₀ - n₀ + 2, c₀ + 2 * n₀ - 2, 2⟩ (on_mk (9 * l - 6 * (c₀ - c) - 4) W (by geo) (by omega) (by omega) hW (Or.inr ⟨rfl, by omega, by geo⟩)) (by geo) (by geo) (by geo)
      (inTT 1 0 (by geo) (by geo) (by decide)) (notTT 2 0 (by geo) (by geo) (by decide))

theorem two1 {l c i a j b : ℕ} (hl : 1 ≤ l) (hc : i + 2 ≤ c) (hc' : c + l + 2 ≤ i + a) {c₀ n₀ W : ℤ} (hW : ∃ k, W = l * k) (e4 : n₀ = j + 3 * l + 3 * W - 2 * (c₀ - c)) (b1 : (c : ℤ) < c₀ ∧ c₀ ≤ c + l) (b2 : (j : ℤ) + 1 ≤ n₀) (b3 : n₀ + 1 < j + b) : Fr l c i a j b ⟨c₀ - n₀ - 1, c₀ + 2 * n₀ + 1, 2⟩ := by
  obtain ⟨c', hc1⟩ : ∃ c' : ℕ, (c' : ℤ) = c₀ - 1 := ⟨(c₀ - 1).toNat, by omega⟩
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ, (n' : ℤ) = n₀ - 1 := ⟨(n₀ - 1).toNat, by omega⟩
  have mk := @mkL l c i a j b ⟨c₀ - n₀ - 1, c₀ + 2 * n₀ + 1, 2⟩ c' n' [(1, 0), (1, 1), (0, 2), (1, 2)] (by decide) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega) (inTT 0 2 (by geo) (by geo) (by decide)) (inTT 1 2 (by geo) (by geo) (by decide))
  by_cases u : c₀ = c + l
  · exact mk ⟨c₀ - n₀, c₀ + 2 * n₀ - 2, 1⟩ (on_mk (3 * l - 2) W (by geo) (by omega) (by omega) hW (Or.inl ⟨rfl, by omega, by geo⟩)) (by geo) (by geo) (by geo)
      (inTT 1 0 (by geo) (by geo) (by decide)) (notTT 0 1 (by geo) (by geo) (by decide))
  · exact mk ⟨c₀ - n₀ + 2, c₀ + 2 * n₀ - 2, 2⟩ (on_mk (9 * l - 6 * (c₀ - c) - 4) W (by geo) (by omega) (by omega) hW (Or.inr ⟨rfl, by omega, by geo⟩)) (by geo) (by geo) (by geo)
      (inTT 1 0 (by geo) (by geo) (by decide)) (notTT 2 0 (by geo) (by geo) (by decide))

theorem two2 {l c i a j b : ℕ} (hl : 1 ≤ l) (hc : i + 2 ≤ c) (hc' : c + l + 2 ≤ i + a) {c₀ n₀ W : ℤ} (hW : ∃ k, W = l * k) (e4 : n₀ = j + 3 * l + 3 * W - 2 * (c₀ - c)) (b1 : (c : ℤ) < c₀ ∧ c₀ ≤ c + l) (b2 : (j : ℤ) + 1 ≤ n₀) (b3 : n₀ + 2 < j + b) : Fr l c i a j b ⟨c₀ - n₀ - 2, c₀ + 2 * n₀ + 2, 2⟩ := by
  obtain ⟨c', hc1⟩ : ∃ c' : ℕ, (c' : ℤ) = c₀ - 1 := ⟨(c₀ - 1).toNat, by omega⟩
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ, (n' : ℤ) = n₀ + 1 := ⟨(n₀ + 1).toNat, by omega⟩
  exact @mkL l c i a j b ⟨c₀ - n₀ - 2, c₀ + 2 * n₀ + 2, 2⟩ c' n' [(0, 0), (0, 1)] (by decide) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega) (inTT 0 1 (by geo) (by geo) (by decide)) (inTT 0 1 (by geo) (by geo) (by decide))
      ⟨c₀ - n₀ - 1, c₀ + 2 * n₀ + 1, 2⟩ (on_mk (9 * l - 6 * (c₀ - c) + 2) W (by geo) (by omega) (by omega) hW (Or.inr ⟨rfl, by omega, by geo⟩)) (by geo) (by geo) (by geo)
      (inTT 0 0 (by geo) (by geo) (by decide)) (notTT 1 0 (by geo) (by geo) (by decide))

end KagomeGap.Kagome
