import KagomeGap.StartMap
/-! **The line `K'` seen from the start cell**, for `l = 1`: three steps `u₁`, three steps `u₂`, and so on. From every step `e` of it the nodes below are `x_j = (j+1)/2` (`xs`, width 1);
`line_iff`: `kSteps xs N` with `N ≥ Q + 5` rows and `behind t`, in the rows of the start cell, without quantifiers (`LL`); `A1`, `A2`: the steps of `K'` below `e`, for `e` a step `u₁` and a step `u₂`. Only linear arithmetic modulo 9 and 6. -/
namespace KagomeGap.Join
open KagomeFront Finset Kagome
def xs (j : ℕ) : ℤ := ((j : ℤ) + 1) / 2
theorem kl : KLine xs 1 := ⟨by unfold xs; norm_num, fun j => by unfold xs; push_cast; omega, fun j => by unfold xs; omega⟩
/-- `K'` below the step `eS t`, without quantifiers -/
def LL (t a b : ℤ) (d : Fin 3) : Prop := (d = 1 ∧ a = 0 ∧ 0 ≤ b ∧ b < t) ∨ (b < 0 ∧ ((d = 2 ∧ (-b - 1) % 6 < 3 ∧ a = 3 * ((-b - 1) / 6) + 1 + (-b - 1) % 6) ∨ (d = 1 ∧ 3 ≤ (-b - 1) % 6 ∧ a = 3 * ((-b - 1) / 6) + 3)))
theorem line_iff {N : ℕ} {Q : ℤ} (hN : Q + 5 ≤ N) (t : Fin 3) (s : Site) (hb : -(3 * Q + 12) ≤ s.y) : (ofS s ∈ kSteps xs N ∨ ofS s ∈ behind t) ↔ LL (t.1 : ℤ) s.x s.y s.d := by
  obtain ⟨a, b, d⟩ := s
  have hb : -(3 * Q + 12) ≤ b := hb
  have B : ofS ⟨a, b, d⟩ ∈ behind t ↔ d = 1 ∧ a = 0 ∧ 0 ≤ b ∧ b < (t.1 : ℤ) := by
    fin_cases t <;> fin_cases d <;> simp [ofS, behind] <;> omega
  have K : ofS ⟨a, b, d⟩ ∈ kSteps xs N ↔ b < 0 ∧ ((d = 2 ∧ (-b - 1) % 6 < 3 ∧ a = 3 * ((-b - 1) / 6) + 1 + (-b - 1) % 6) ∨ (d = 1 ∧ 3 ≤ (-b - 1) % 6 ∧ a = 3 * ((-b - 1) / 6) + 3)) := by
    constructor
    · rintro ⟨j, d', hj, hd, e, m⟩
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only [kn, Prod.fst_add, Prod.snd_add, xs] at e1 e2
      push_cast at e1 e2
      have hd' : d' = 1 ∨ d' = 2 := by
        interval_cases d' <;> simp only [Win.U] at e2 <;> omega
      rcases hd' with rfl | rfl <;> simp only [Win.U] at e1 e2 <;>
        simp only [kn, xs, Win.fine, Win.stp, Win.org, Win.go, Win.U, List.mem_cons, List.not_mem_nil, or_false, ofS, Prod.mk.injEq] at m <;> push_cast at m <;>
        fin_cases d <;> simp at m ⊢ <;> omega
    · rintro ⟨b0, H⟩
      obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = (-b - 1) / 3 := ⟨((-b - 1) / 3).toNat, Int.toNat_of_nonneg (by omega)⟩
      rcases H with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
      · refine ⟨j, 2, by omega, by norm_num, Prod.ext ?_ ?_, ?_⟩
        · simp only [kn, Prod.fst_add, xs, Win.U]; push_cast; omega
        · simp only [kn, Prod.snd_add, Win.U]; push_cast; omega
        · simp only [kn, xs, Win.fine, Win.stp, Win.org, Win.go, Win.U, List.mem_cons, List.not_mem_nil, or_false, ofS, Prod.mk.injEq]; push_cast; simp; omega
      · refine ⟨j, 1, by omega, by norm_num, Prod.ext ?_ ?_, ?_⟩
        · simp only [kn, Prod.fst_add, xs, Win.U]; push_cast; omega
        · simp only [kn, Prod.snd_add, Win.U]; push_cast; omega
        · simp only [kn, xs, Win.fine, Win.stp, Win.org, Win.go, Win.U, List.mem_cons, List.not_mem_nil, or_false, ofS, Prod.mk.injEq]; push_cast; simp; omega
  rw [B, K]; exact or_comm
theorem on1 {c j : ℕ} {s : Site} : OnLine 1 c j s ↔ (s.d = 1 ∧ (s.y - s.x - 3 * (j : ℤ)) % 9 < 3 ∧ 2 * s.x + s.y - 3 * (c : ℤ) = (s.y - s.x - 3 * (j : ℤ)) % 9) ∨
    (s.d = 2 ∧ 3 ≤ (s.y - s.x - 3 * (j : ℤ)) % 9 ∧ 2 * (2 * s.x + s.y - 3 * (c : ℤ)) = 9 - (s.y - s.x - 3 * (j : ℤ)) % 9) := by
  unfold OnLine ht; simp only [Nat.cast_one, mul_one]
theorem P1 {c j x y : ℤ} : ((y - x - 3 * j) % 9 < 3 ∧ 2 * x + y - 3 * c = (y - x - 3 * j) % 9) ↔ ∃ κ i : ℤ, 0 ≤ i ∧ i < 3 ∧ x = c - j - 3 * κ ∧ y = c + 2 * j + 6 * κ + i := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(y - x - 3 * j) / 9, (y - x - 3 * j) % 9, by omega, h1, by omega, by omega⟩
  · rintro ⟨κ, i, h0, h1, rfl, rfl⟩
    have : (c + 2 * j + 6 * κ + i - (c - j - 3 * κ) - 3 * j) % 9 = i := by omega
    rw [this]; exact ⟨h1, by omega⟩
theorem P2 {c j x y : ℤ} : (3 ≤ (y - x - 3 * j) % 9 ∧ 2 * (2 * x + y - 3 * c) = 9 - (y - x - 3 * j) % 9) ↔ ∃ κ i : ℤ, 0 ≤ i ∧ i < 3 ∧ x = c - j - 3 * κ - i ∧ y = c + 2 * j + 6 * κ + 3 + i := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(y - x - 3 * j) / 9, ((y - x - 3 * j) % 9 - 3) / 2, by omega, by omega, by omega, by omega⟩
  · rintro ⟨κ, i, h0, h1, rfl, rfl⟩
    have : (c + 2 * j + 6 * κ + 3 + i - (c - j - 3 * κ - i) - 3 * j) % 9 = 3 + 2 * i := by omega
    rw [this]; exact ⟨by omega, by omega⟩
theorem L1 {a b t : ℤ} (ht : t ≤ 3) : ((a = 0 ∧ 0 ≤ b ∧ b < t) ∨ (b < 0 ∧ 3 ≤ (-b - 1) % 6 ∧ a = 3 * ((-b - 1) / 6) + 3)) ↔ ∃ δ i : ℤ, 0 ≤ i ∧ i < 3 ∧ a = 3 * δ ∧ b = -6 * δ + i ∧ ((δ = 0 ∧ i < t) ∨ 1 ≤ δ) := by
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨0, b, by omega, by omega, by omega, by omega, Or.inl ⟨rfl, h3⟩⟩
    · exact ⟨(-b - 1) / 6 + 1, 5 - (-b - 1) % 6, by omega, by omega, by omega, by omega, Or.inr (by omega)⟩
  · rintro ⟨δ, i, h0, h1, rfl, rfl, h⟩
    rcases h with ⟨rfl, h⟩ | h
    · exact Or.inl ⟨by omega, by omega, by omega⟩
    · have e1 : (-(-6 * δ + i) - 1) % 6 = 5 - i := by omega
      have e2 : (-(-6 * δ + i) - 1) / 6 = δ - 1 := by omega
      rw [e1, e2]; exact Or.inr ⟨by omega, by omega, by omega⟩
theorem L2 {a b : ℤ} : (b < 0 ∧ (-b - 1) % 6 < 3 ∧ a = 3 * ((-b - 1) / 6) + 1 + (-b - 1) % 6) ↔ ∃ δ i : ℤ, 0 ≤ i ∧ i < 3 ∧ 0 ≤ δ ∧ a = 3 * δ + 3 - i ∧ b = -6 * δ - 3 + i := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(-b - 1) / 6, 2 - (-b - 1) % 6, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨δ, i, h0, h1, h2, rfl, rfl⟩
    have e1 : (-(-6 * δ - 3 + i) - 1) % 6 = 2 - i := by omega
    have e2 : (-(-6 * δ - 3 + i) - 1) / 6 = δ := by omega
    rw [e1, e2]; exact ⟨by omega, by omega, by omega⟩
theorem A1 {c j X Y v : ℤ} (hv : v = (Y - X - 3 * j) % 9) (h1 : v < 3) (h2 : 2 * X + Y - 3 * c = v) (x y : ℤ) (d : Fin 3) :
    (((d = 1 ∧ (y - x - 3 * j) % 9 < 3 ∧ 2 * x + y - 3 * c = (y - x - 3 * j) % 9) ∨ (d = 2 ∧ 3 ≤ (y - x - 3 * j) % 9 ∧ 2 * (2 * x + y - 3 * c) = 9 - (y - x - 3 * j) % 9)) ∧ y - x < Y - X) ↔
      LL v (x + -X) (y + (v - Y)) d := by
  obtain ⟨κ, i₀, g0, g1, g2, g3⟩ := P1.1 ⟨hv ▸ h1, hv ▸ h2⟩
  have g4 : v = i₀ := by omega
  unfold LL
  fin_cases d
  · simp
  · simp only [show ((⟨1, by norm_num⟩ : Fin 3) = 1) = True from eq_true rfl, show ((⟨1, by norm_num⟩ : Fin 3) = 2) = False from eq_false (by decide), true_and, false_and, or_false, false_or]
    constructor
    · rintro ⟨h, lt⟩
      obtain ⟨κ', i', h3, h4, h5, h6⟩ := P1.1 h
      exact (L1 (by omega)).2 ⟨κ - κ', i', by omega, by omega, by omega, by omega, by omega⟩
    · intro H
      obtain ⟨δ, i', h3, h4, h5, h6, h7⟩ := (L1 (by omega)).1 H
      exact ⟨P1.2 ⟨κ - δ, i', by omega, by omega, by omega, by omega⟩, by omega⟩
  · simp only [show ((⟨2, by norm_num⟩ : Fin 3) = 1) = False from eq_false (by decide), show ((⟨2, by norm_num⟩ : Fin 3) = 2) = True from eq_true rfl, true_and, false_and, or_false, false_or]
    constructor
    · rintro ⟨h, lt⟩
      obtain ⟨κ', i', h3, h4, h5, h6⟩ := P2.1 h
      exact L2.2 ⟨κ - κ' - 1, i', by omega, by omega, by omega, by omega, by omega⟩
    · intro H
      obtain ⟨δ, i', h3, h4, h5, h6, h7⟩ := L2.1 H
      exact ⟨P2.2 ⟨κ - δ - 1, i', by omega, by omega, by omega, by omega⟩, by omega⟩
theorem A2 {c j X Y v i : ℤ} (hv : v = (Y - X - 3 * j) % 9) (h1 : 3 ≤ v) (h2 : 2 * (2 * X + Y - 3 * c) = 9 - v) (hi : v = 2 * i + 3) (x y : ℤ) (d : Fin 3) :
    (((d = 1 ∧ (y - x - 3 * j) % 9 < 3 ∧ 2 * x + y - 3 * c = (y - x - 3 * j) % 9) ∨ (d = 2 ∧ 3 ≤ (y - x - 3 * j) % 9 ∧ 2 * (2 * x + y - 3 * c) = 9 - (y - x - 3 * j) % 9)) ∧ y - x < Y - X) ↔
      LL i (-(x + (-X - i)) - (y + (i - Y)) - (if d = 0 then 1 else 0)) (y + (i - Y)) (p12 d) := by
  obtain ⟨κ, i₀, g0, g1, g2, g3⟩ := P2.1 ⟨hv ▸ h1, hv ▸ h2⟩
  have g4 : i = i₀ := by omega
  unfold LL
  fin_cases d
  · simp [p12]
  · have a : p12 (⟨1, by norm_num⟩ : Fin 3) = 2 := rfl
    simp only [a, show ((⟨1, by norm_num⟩ : Fin 3) = 1) = True from eq_true rfl, show ((⟨1, by norm_num⟩ : Fin 3) = 2) = False from eq_false (by decide), show ((⟨1, by norm_num⟩ : Fin 3) = 0) = False from eq_false (by decide),
      show ((2 : Fin 3) = 1) = False from eq_false (by decide), true_and, false_and, or_false, false_or, if_false]
    constructor
    · rintro ⟨h, lt⟩
      obtain ⟨κ', i', h3, h4, h5, h6⟩ := P1.1 h
      exact L2.2 ⟨κ - κ', i', by omega, by omega, by omega, by omega, by omega⟩
    · intro H
      obtain ⟨δ, i', h3, h4, h5, h6, h7⟩ := L2.1 H
      exact ⟨P1.2 ⟨κ - δ, i', by omega, by omega, by omega, by omega⟩, by omega⟩
  · have a : p12 (⟨2, by norm_num⟩ : Fin 3) = 1 := rfl
    simp only [a, show ((⟨2, by norm_num⟩ : Fin 3) = 1) = False from eq_false (by decide), show ((⟨2, by norm_num⟩ : Fin 3) = 2) = True from eq_true rfl, show ((⟨2, by norm_num⟩ : Fin 3) = 0) = False from eq_false (by decide),
      show ((1 : Fin 3) = 2) = False from eq_false (by decide), true_and, false_and, or_false, false_or, if_false]
    constructor
    · rintro ⟨h, lt⟩
      obtain ⟨κ', i', h3, h4, h5, h6⟩ := P2.1 h
      exact (L1 (by omega)).2 ⟨κ - κ', i', by omega, by omega, by omega, by omega, by omega⟩
    · intro H
      obtain ⟨δ, i', h3, h4, h5, h6, h7⟩ := (L1 (by omega)).1 H
      exact ⟨P2.2 ⟨κ - δ, i', by omega, by omega, by omega, by omega⟩, by omega⟩
#print axioms line_iff
end KagomeGap.Join
