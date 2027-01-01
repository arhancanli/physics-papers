/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.ReduceKnown

/-! # Lemma 8.4: from the lengths in the test to the true lengths

`plan_up`: a new plan of the test, for a long ray of `L₀` edges and (if it is needed) a next ray of `M₀` edges, becomes a new plan for `L₀ + 2 i` and `M₀ + 2 k` edges; it costs at most `(i + k) 2 η` more. -/

namespace KagomeFront.Pic

/-- the ray behind the long one: `0` means that it is not used -/
def tl (M : ℕ) : List ℕ := if M = 0 then [] else [M]

theorem tl_len (M : ℕ) : (tl M).length ≤ 1 := by unfold tl; split_ifs <;> simp
theorem dirs_tl (M : ℕ) (d : ℤ) : dirs d (tl M) = List.replicate M d := by
  unfold tl; split_ifs with h
  · subst h; rfl
  · simp [dirs]

theorem dirs_form (r : List ℕ) (L M : ℕ) : dirs 0 (r ++ L :: tl M) = dirs 0 r ++ (List.replicate L (er r) ++ List.replicate M (er r - 1)) := by
  rw [dirs_append, dirs, dirs_tl, zero_sub]; rfl

theorem dirs_cut : ∀ (k : ℕ) (a : List ℕ) (d : ℤ), dirs d a = dirs d (a.take k) ++ (List.replicate (a.getD k 0) (d - k) ++ dirs (d - k - 1) (a.drop (k + 1)))
  | 0, [], d => by simp [dirs]
  | 0, x :: a, d => by simp [dirs]
  | k + 1, [], d => by simp [dirs]
  | k + 1, x :: a, d => by
    have ih := dirs_cut k a (d - 1)
    simp only [List.take_succ_cons, dirs, List.getD_cons_succ, List.drop_succ_cons, List.append_assoc]
    rw [ih]
    congr 4 <;> push_cast <;> ring_nf

theorem raise_mid (A : List ℕ) (x q : ℕ) (B : List ℕ) : raise A.length q (A ++ x :: B) = A ++ (x + q) :: B := by unfold raise; simp

theorem getD_mem_dir {X : List ℤ} {m n : ℕ} {e : ℤ} {t : ℕ} (h : t < (X ++ (List.replicate m e ++ List.replicate n (e - 1))).length) :
    (t < X.length ∧ (X ++ (List.replicate m e ++ List.replicate n (e - 1))).getD t 0 = X.getD t 0) ∨
    (X.length ≤ t ∧ t < X.length + m ∧ (X ++ (List.replicate m e ++ List.replicate n (e - 1))).getD t 0 = e) ∨
    (X.length + m ≤ t ∧ t < X.length + m + n ∧ (X ++ (List.replicate m e ++ List.replicate n (e - 1))).getD t 0 = e - 1) := by
  simp only [List.length_append, List.length_replicate] at h
  rcases Nat.lt_or_ge t X.length with c | c
  · exact Or.inl ⟨c, getD_left _ _ c⟩
  · obtain ⟨s, rfl⟩ : ∃ s, t = X.length + s := ⟨t - X.length, by omega⟩
    right
    rw [getD_right]
    rcases Nat.lt_or_ge s m with c' | c'
    · left; exact ⟨by omega, by omega, by rw [getD_left _ _ (by simpa using c'), getD_replicate' _ c']⟩
    · right
      obtain ⟨j, rfl⟩ : ∃ j, s = m + j := ⟨s - m, by omega⟩
      have := getD_right (List.replicate m e) (List.replicate n (e - 1)) j
      rw [List.length_replicate] at this
      exact ⟨by omega, by omega, by rw [this, getD_replicate' _ (by omega)]⟩

/-- the form of a new plan that ends like the old one -/
theorem decomp {last : Bool} {r : List ℕ} {L₀ M₀ : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (hL : 1 ≤ L₀) (F : Fits last (dirs 0 (r ++ L₀ :: tl M₀)) P (dirs d R)) (h1 : 1 ≤ R.headD 0)
    {j : ℕ} (hj : d - j = er r) : ∃ (A : List ℕ) (m₀ μ : ℕ) (Z : List ℕ), A.length = j ∧ 1 ≤ m₀ ∧ (M₀ = 0 → μ = 0 ∧ R = A ++ m₀ :: Z) ∧ (1 ≤ M₀ → 1 ≤ μ ∧ R = A ++ m₀ :: μ :: Z) ∧
      (∀ t, t < (dirs d A).length → er r < (dirs d A).getD t 0) ∧ (1 ≤ j → 1 ≤ (dirs d A).length) ∧
      ∀ x y, dirs d (if M₀ = 0 then A ++ x :: Z else A ++ x :: y :: Z) = dirs d A ++ (List.replicate x (er r) ++ if M₀ = 0 then [] else List.replicate y (er r - 1)) := by
  have lastF : (dirs 0 (r ++ L₀ :: tl M₀)).getD ((dirs 0 (r ++ L₀ :: tl M₀)).length - 1) 0 = if M₀ = 0 then er r else er r - 1 := by
    have h := getD_mem_dir (X := dirs 0 r) (m := L₀) (n := M₀) (e := er r) (t := (dirs 0 r).length + L₀ + M₀ - 1) (by simp; omega)
    rw [dirs_form]
    have l : (dirs 0 r ++ (List.replicate L₀ (er r) ++ List.replicate M₀ (er r - 1))).length = (dirs 0 r).length + L₀ + M₀ := by simp; omega
    rw [l]
    split_ifs with h0
    · rcases h with h | h | h
      · omega
      · exact h.2.2
      · omega
    · rcases h with h | h | h
      · omega
      · omega
      · exact h.2.2
  have c1 := dirs_cut j R d
  have c2 := dirs_cut 0 (R.drop (j + 1)) (er r - 1)
  rw [hj] at c1
  simp only [List.take_zero, dirs, List.nil_append, Nat.cast_zero, sub_zero, Nat.zero_add, List.drop_drop] at c2
  have big : ∀ t, t < (dirs d (R.take j)).length → er r < (dirs d (R.take j)).getD t 0 := by
    intro t ht
    have := dirs_gt _ _ _ ht
    rw [List.length_take] at this
    omega
  have small := dirs_le (R.drop (j + 1 + 1)) (er r - 1 - 1)
  have pos := F.posN
  have same := F.same
  rw [lastF] at same
  have rn := F.rightN
  -- nothing behind the last ray
  have z : (dirs (er r - 1 - 1) (R.drop (j + 1 + 1))).length = 0 := by
    by_contra h0
    have := small _ (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos)
    rw [c1, c2] at same
    rw [show (dirs d (R.take j) ++ (List.replicate (R.getD j 0) (er r) ++ (List.replicate ((R.drop (j + 1)).getD 0 0) (er r - 1) ++ dirs (er r - 1 - 1) (R.drop (j + 1 + 1))))).length - 1 =
      (dirs d (R.take j)).length + ((List.replicate (R.getD j 0) (er r)).length + ((List.replicate ((R.drop (j + 1)).getD 0 0) (er r - 1)).length + ((dirs (er r - 1 - 1) (R.drop (j + 1 + 1))).length - 1)))
      by simp only [List.length_append]; omega, getD_right, getD_right, getD_right] at same
    split_ifs at same <;> omega
  have z' := List.length_eq_zero_iff.1 z
  rw [z', List.append_nil] at c2
  rw [c2] at c1
  generalize hm : R.getD j 0 = m₀ at *
  generalize hμ : (R.drop (j + 1)).getD 0 0 = μ at *
  generalize hX : dirs d (R.take j) = X at *
  have len : (dirs d R).length = X.length + m₀ + μ := by rw [c1]; simp; omega
  have fin := getD_mem_dir (X := X) (m := m₀) (n := μ) (e := er r) (t := X.length + m₀ + μ - 1) (by rw [← c1, len]; omega)
  rw [← c1, ← len, same, len] at fin
  have n0 : 1 ≤ j → 1 ≤ X.length := by
    intro hj1
    rw [← hX]
    cases R with
    | nil => simp at h1
    | cons x R =>
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [List.headD_cons] at h1
      simp [dirs]; omega
  have mpos : 1 ≤ m₀ := by
    by_contra h0
    have h0 : m₀ = 0 := by omega
    rcases Nat.eq_zero_or_pos j with j0 | j0
    · subst j0
      cases R with
      | nil => simp at h1
      | cons x R => simp only [List.headD_cons] at h1; simp at hm; omega
    · have n1 := n0 j0
      have b1 := big (X.length - 1) (by omega)
      rcases Nat.eq_zero_or_pos μ with μ0 | μ0
      · rcases fin with ⟨f1, f2⟩ | f | f
        · have b2 := big _ f1
          rw [← f2] at b2
          split_ifs at b2 <;> omega
        · omega
        · omega
      · have t1 := rn (X.length - 1) (by rw [len]; omega)
        rw [show X.length - 1 + 1 = X.length by omega, c1, h0, List.replicate_zero, List.nil_append] at t1
        rw [getD_left _ _ (show X.length - 1 < X.length by omega), show X.length = X.length + 0 by omega, getD_right, getD_replicate' _ μ0] at t1
        rw [Nat.add_zero] at t1
        omega
  have jl : j < R.length := by
    by_contra h0
    rw [List.getD_eq_default _ _ (by omega)] at hm; omega
  have e1 : R = R.take j ++ m₀ :: R.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j R, List.drop_eq_getElem_cons jl]
    rw [← hm, List.getD_eq_getElem _ _ jl]
  have la : (R.take j).length = j := by rw [List.length_take]; omega
  have form : ∀ (x : ℕ) (B : List ℕ), dirs d (R.take j ++ x :: B) = X ++ (List.replicate x (er r) ++ dirs (er r - 1) B) := by
    intro x B
    rw [dirs_append, la, dirs, hj, hX]
  by_cases M0 : M₀ = 0
  · have μ0 : μ = 0 := by
      rw [if_pos M0] at fin
      rcases fin with ⟨f1, f2⟩ | f | f <;> omega
    refine ⟨R.take j, m₀, μ, R.drop (j + 1), la, mpos, fun _ => ⟨μ0, e1⟩, fun h => by omega, by rw [hX]; exact big, by rw [hX]; exact n0, fun x y => ?_⟩
    rw [if_pos M0, if_pos M0, form, c2, μ0, hX]; simp
  · have μ1 : 1 ≤ μ := by
      rw [if_neg M0] at fin
      rcases fin with ⟨f1, f2⟩ | f | f
      · have := big _ f1; omega
      · omega
      · omega
    have jl2 : j + 1 < R.length := by
      by_contra h0
      rw [List.drop_eq_nil_of_le (by omega)] at hμ; simp at hμ; omega
    have e2 : R.drop (j + 1) = μ :: R.drop (j + 1 + 1) := by
      rw [List.drop_eq_getElem_cons jl2, ← hμ]; simp [List.getD_eq_getElem _ _ jl2, List.getElem?_eq_getElem jl2]
    refine ⟨R.take j, m₀, μ, R.drop (j + 1 + 1), la, mpos, fun h => absurd h M0, fun _ => ⟨μ1, by rw [← e2]; exact e1⟩, by rw [hX]; exact big, by rw [hX]; exact n0, fun x y => ?_⟩
    rw [if_neg M0, if_neg M0, form, dirs, z', List.append_nil, hX]

/-! ## The coordinates of a new plan -/

theorem adv_opp (e : ℤ) (q : ℤ × ℤ) : advance (e - 1) q = -advance (e + 2) q := by
  unfold advance adv; split_ifs <;> omega

theorem adv_sum (e x y : ℤ) : adv (e + 1) x y = adv e x y + adv (e + 2) x y := by
  have h : e % 6 = 0 ∧ (e + 1) % 6 = 1 ∧ (e + 2) % 6 = 2 ∨ e % 6 = 1 ∧ (e + 1) % 6 = 2 ∧ (e + 2) % 6 = 3 ∨ e % 6 = 2 ∧ (e + 1) % 6 = 3 ∧ (e + 2) % 6 = 4 ∨
      e % 6 = 3 ∧ (e + 1) % 6 = 4 ∧ (e + 2) % 6 = 5 ∨ e % 6 = 4 ∧ (e + 1) % 6 = 5 ∧ (e + 2) % 6 = 0 ∨ e % 6 = 5 ∧ (e + 1) % 6 = 0 ∧ (e + 2) % 6 = 1 := by omega
  rcases h with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;> simp only [adv, h, h1, h2] <;> norm_num <;> ring

theorem cS_sum (r : List ℕ) (q : ℤ × ℤ) : cS r q = cX r q + cY r q := by
  have h1 := adv_sum (er r) q.1 q.2
  have h2 := adv_sum (er r) (orgR r).1 (orgR r).2
  unfold cS cX cY advance
  omega

theorem c_ku (r : List ℕ) (p : ℤ × ℤ) (k n : ℕ) : cX r (p + ku k (er r) + ku n (er r - 1)) = cX r p + k + n ∧ cS r (p + ku k (er r) + ku n (er r - 1)) = cS r p + k ∧
    cY r (p + ku k (er r) + ku n (er r - 1)) = cY r p - n := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := uvals (er r)
  unfold cX cS cY
  simp only [advance_ku, a1, a2, a4, a5, a6, a7]
  refine ⟨by ring, by ring, by ring⟩

theorem c_u (r : List ℕ) (p : ℤ × ℤ) : cX r (p + u (er r)) = cX r p + 1 ∧ cS r (p + u (er r)) = cS r p + 1 ∧ cY r (p + u (er r)) = cY r p ∧ cS r (p + u (er r - 1)) = cS r p := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := uvals (er r)
  unfold cX cS cY
  simp only [advU, a1, a4, a5, a6]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem Pre.far {r : List ℕ} (pre : Pre r) {c i : ℕ} (hc : c < 4) (hi : i < 6) {q : ℤ × ℤ} (h : 7 ≤ cS r q) : Pic.dead c i q = false := by
  by_contra h'
  have := pre.dead c i q hc hi (by simpa using h')
  omega

section
variable {X : List ℤ} {P : ℤ × ℤ} {e : ℤ} {m n : ℕ}

theorem node_a {t : ℕ} (h : t ≤ X.length) : node P (X ++ (List.replicate m e ++ List.replicate n (e - 1))) t = node P X t := node_append_left _ _ _ _ h
theorem node_b {k : ℕ} (h : k ≤ m) : node P (X ++ (List.replicate m e ++ List.replicate n (e - 1))) (X.length + k) = node P X X.length + ku k e + ku 0 (e - 1) := by
  rw [node_append_right, node_append_left _ _ _ _ (by simpa using h), node_replicate _ _ _ _ h, ku_zero]
theorem node_c {k : ℕ} (h : k ≤ n) : node P (X ++ (List.replicate m e ++ List.replicate n (e - 1))) (X.length + m + k) = node P X X.length + ku m e + ku k (e - 1) := by
  have := node_append_right (List.replicate m e) (List.replicate n (e - 1)) (node P X X.length) k
  rw [List.length_replicate, node_replicate _ _ _ _ le_rfl, node_replicate _ _ _ _ h] at this
  rw [Nat.add_assoc, node_append_right, this]
theorem len_f : (X ++ (List.replicate m e ++ List.replicate n (e - 1))).length = X.length + m + n := by simp; omega
end

/-- no dead node on the longer plan: what is new is far away -/
theorem alive_up {r : List ℕ} (pre : Pre r) {X : List ℤ} {m₀ m₁ μ μ₁ : ℕ} {P : ℤ × ℤ} (h0 : 1 ≤ m₀) (hm : m₀ ≤ m₁) (hX : ∀ t, t < X.length → er r < X.getD t 0)
    (hc : 7 ≤ cS r (node P X X.length) + m₀) {c i : ℕ} (hc4 : c < 4) (hi : i < 6) {h : ℤ} (hh : (μ₁ = 0 ∧ h = er r - 1) ∨ h = er r - 2)
    (al : ∀ q ∈ (nodes P (X ++ (List.replicate m₀ (er r) ++ List.replicate μ (er r - 1)))).tail ++ tips P ((X ++ (List.replicate m₀ (er r) ++ List.replicate μ (er r - 1))) ++ [h]), dead c i q = false) :
    ∀ q ∈ (nodes P (X ++ (List.replicate m₁ (er r) ++ List.replicate μ₁ (er r - 1)))).tail ++ tips P ((X ++ (List.replicate m₁ (er r) ++ List.replicate μ₁ (er r - 1))) ++ [h]), dead c i q = false := by
  intro q hq
  rw [List.mem_append] at hq
  rcases hq with hq | hq
  · rw [mem_tail_iff] at hq
    obtain ⟨t, t1, t2, rfl⟩ := hq
    rw [len_f] at t2
    rcases Nat.lt_or_ge (X.length + m₀) t with c' | c'
    · refine pre.far hc4 hi ?_
      rcases Nat.lt_or_ge (X.length + m₁) t with c'' | c''
      · obtain ⟨k, rfl⟩ : ∃ k, t = X.length + m₁ + k := ⟨t - X.length - m₁, by omega⟩
        rw [node_c (by omega), (c_ku r _ _ _).2.1]; omega
      · obtain ⟨k, rfl⟩ : ∃ k, t = X.length + k := ⟨t - X.length, by omega⟩
        rw [node_b (by omega), (c_ku r _ _ _).2.1]; omega
    · refine al _ (List.mem_append_left _ (mem_tail_iff.2 ⟨t, t1, by rw [len_f]; omega, ?_⟩))
      rcases Nat.lt_or_ge X.length t with c'' | c''
      · obtain ⟨k, rfl⟩ : ∃ k, t = X.length + k := ⟨t - X.length, by omega⟩
        rw [node_b (by omega), node_b (by omega)]
      · rw [node_a c'', node_a c'']
  · rw [mem_tips_iff] at hq
    obtain ⟨s, s1, s2, rfl⟩ := hq
    rw [List.length_append, len_f, List.length_singleton] at s1
    have eD : ∀ {m n t : ℕ}, t < X.length + m + n → ((X ++ (List.replicate m (er r) ++ List.replicate n (er r - 1))) ++ [h]).getD t 0 = (X ++ (List.replicate m (er r) ++ List.replicate n (er r - 1))).getD t 0 :=
      fun {m n t} ht => getD_left _ _ (by rw [len_f]; exact ht)
    have eP : ∀ {m n t : ℕ}, t ≤ X.length + m + n → node P ((X ++ (List.replicate m (er r) ++ List.replicate n (er r - 1))) ++ [h]) t = node P (X ++ (List.replicate m (er r) ++ List.replicate n (er r - 1))) t :=
      fun {m n t} ht => node_append_left _ _ _ _ (by rw [len_f]; exact ht)
    have eE : ∀ {m n t : ℕ}, X.length ≤ t → t < X.length + m → (X ++ (List.replicate m (er r) ++ List.replicate n (er r - 1))).getD t 0 = er r := by
      intro m n t a b
      rcases getD_mem_dir (X := X) (m := m) (n := n) (e := er r) (t := t) (by rw [len_f]; omega) with k | k | k
      · omega
      · exact k.2.2
      · omega
    rw [eP (by omega)]
    rcases Nat.lt_or_ge s X.length with c' | c'
    · refine al _ (List.mem_append_right _ (mem_tips_iff.2 ⟨s, by rw [List.length_append, len_f, List.length_singleton]; omega, ?_, ?_⟩))
      · rw [eD (by omega), eD (by omega), getD_left X _ c'] at s2
        rw [eD (by omega), eD (by omega), getD_left X _ c', ← s2]
        rcases Nat.lt_or_ge (s + 1) X.length with c'' | c''
        · rw [getD_left X _ c'', getD_left X _ c'']
        · rw [eE c'' (by omega), eE c'' (by omega)]
      · rw [eP (by omega), eD (by omega), eD (by omega), getD_left X _ c', getD_left X _ c', node_a (by omega), node_a (by omega)]
    · refine pre.far hc4 hi ?_
      rw [eD (show s < X.length + m₁ + μ₁ by omega)] at s2 ⊢
      rcases getD_mem_dir (X := X) (m := m₁) (n := μ₁) (e := er r) (t := s) (by rw [len_f]; omega) with k | k | k
      · omega
      · rw [k.2.2] at s2 ⊢
        have : s + 1 = X.length + m₁ := by
          by_contra hne
          rw [eD (by omega), eE (by omega) (by omega)] at s2; omega
        rw [this, node_b le_rfl, (c_u r _).2.1, (c_ku r _ _ _).2.1]; omega
      · rw [k.2.2]
        obtain ⟨k', hk'⟩ : ∃ k', s + 1 = X.length + m₁ + k' := ⟨s + 1 - X.length - m₁, by omega⟩
        rw [hk', node_c (by omega), (c_u r _).2.2.2, (c_ku r _ _ _).2.1]; omega

theorem new_old (kd : ℕ) (last : Bool) (i : ℕ) (R : List ℕ) (k : ℕ) (h1 : 1 ≤ k) (hk : k < R.length) (h6 : 6 ≤ R.getD k 0) : newCost kd last 0 (raise k (2 * i) R) = newCost kd last 0 R + i * 1232354 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  cases R with
  | nil => simp at hk
  | cons L R =>
    have hk : k < R.length := by simpa using hk
    have hR : R ≠ [] := by rintro rfl; simp at hk
    rw [raise_tail, new_cons, new_cons]
    simp only [Nat.zero_sub]
    rw [rest_old last i R k hk (by simpa using h6)]
    have e1 : (raise k (2 * i) R).isEmpty = false := by rw [List.isEmpty_eq_false_iff]; exact raise_ne _ _ _
    have e2 : R.isEmpty = false := by rw [List.isEmpty_eq_false_iff]; exact hR
    rw [e1, e2]; omega

/-- **A plan of the test gives a plan for the true lengths** (Lemma 8.4). -/
theorem plan_up {last : Bool} {r : List ℕ} (pre : Pre r) {L₀ M₀ i₁ i₂ : ℕ} (hL : 9 ≤ L₀) (hM : 1 ≤ i₂ → 6 ≤ M₀) {A : ℕ → ℤ} {m T N i c kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (hN : N ≤ 3) (hi : i < 6)
    (lines : ∀ j, j < m → A j ≠ out A j → nd A j + u (A j) ∉ (LongB last r L₀ (tl M₀)).known) (h : Plan (LongB last r L₀ (tl M₀)) A m T N i c kd P d R) :
    ∃ c' R', c' ≤ c + (i₁ + i₂) * 1232354 ∧ Plan (TrueB last r (L₀ + 2 * i₁) (tl (M₀ + 2 * i₂))) A m T N i c' kd P d R' := by
  obtain ⟨l1, l2, l3⟩ := h.long (by simp)
  have l1 : 1 ≤ d + ((r.length + 1 : ℕ) : ℤ) := l1
  obtain ⟨j, hj⟩ : ∃ j : ℕ, d - j = er r := ⟨(d + r.length).toNat, by unfold er; push_cast at l1; omega⟩
  have pl : (LongB last r L₀ (tl M₀)).place d = j + 1 := by
    unfold Beg.place; rw [if_neg (by simp)]; unfold er at hj; change (d + ((r.length + 1 : ℕ) : ℤ)).toNat = _; push_cast; omega
  rw [pl] at l2 l3
  simp only [Nat.add_sub_cancel] at l2 l3
  have f0 : Fits last (dirs 0 (r ++ L₀ :: tl M₀)) P (dirs d R) := h.fits
  have hfirst := h.first
  obtain ⟨B, m₀, μ, Z, b1, b2, b3, b4, b5, b6, b7⟩ := decomp (by omega) f0 hfirst hj
  -- the plans with other lengths of the two long rays
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ → List ℕ, ∀ x y, G x y = if M₀ = 0 then B ++ x :: Z else B ++ x :: y :: Z := ⟨_, fun _ _ => rfl⟩
  have hR : R = G m₀ μ := by
    rw [hG]; split_ifs with M0
    · exact (b3 M0).2
    · exact (b4 (by omega)).2
  have i20 : M₀ = 0 → i₂ = 0 := fun h => by by_contra h'; have := hM (by omega); omega
  have dG : ∀ x y, (M₀ = 0 → y = 0) → dirs d (G x y) = dirs d B ++ (List.replicate x (er r) ++ List.replicate y (er r - 1)) := by
    intro x y hy
    rw [hG, b7]; split_ifs with M0
    · rw [hy M0]; rfl
    · rfl
  have μ0 : M₀ = 0 → μ = 0 := fun h => (b3 h).1
  have rG : ∀ x y q, raise j q (G x y) = G (x + q) y := by
    intro x y q
    rw [hG, hG]; split_ifs <;> rw [← b1, raise_mid]
  have f1 := l3 (2 * i₁)
  rw [raise_mid, hR, rG, dirs_form, dG _ _ μ0] at f1
  have N0 := dG m₀ μ μ0
  rw [← hR] at N0
  rw [dirs_form, N0] at f0
  have tB : R.take j = B := by rw [hR, hG]; split_ifs <;> rw [← b1, List.take_left]
  rw [tB] at l2
  have near : ∀ t, t ≤ (dirs d B).length → cX r (node P (dirs d B) t) < L₀ ∧ cS r (node P (dirs d B) t) < L₀ := fun t ht => (near_long last r L₀ (tl M₀) _).1 (l2 _ (mem_nodes _ _ _ ht))
  have hd0 : (dirs d R).getD 0 0 = d := (head_dirs hfirst d).2
  generalize hX : dirs d B = X at *
  generalize hp : node P X X.length = p at *
  have eF : ∀ k, k ≤ L₀ → node (0, 0) (dirs 0 r ++ (List.replicate L₀ (er r) ++ List.replicate M₀ (er r - 1))) ((dirs 0 r).length + k) = orgR r + ku k (er r) := fun k hk => on_ray hk
  have endF : ∀ L M : ℕ, node (0, 0) (dirs 0 r ++ (List.replicate L (er r) ++ List.replicate M (er r - 1))) (dirs 0 r ++ (List.replicate L (er r) ++ List.replicate M (er r - 1))).length =
      orgR r + ku L (er r) + ku M (er r - 1) := by
    intro L M
    rw [len_f, node_c le_rfl, ← lastNode_eq]; rfl
  have endN : ∀ x y : ℕ, node P (X ++ (List.replicate x (er r) ++ List.replicate y (er r - 1))) (X ++ (List.replicate x (er r) ++ List.replicate y (er r - 1))).length = p + ku x (er r) + ku y (er r - 1) := by
    intro x y
    rw [len_f, node_c le_rfl, hp]
  have c0 : cX r (orgR r) = 0 ∧ cS r (orgR r) = 0 ∧ cY r (orgR r) = 0 := by unfold cX cS cY; omega
  -- the parallel ray is on or left of the long ray
  have yp : 0 ≤ cY r p := by
    have := f0.beta X.length (dirs 0 r).length (by rw [len_f]; omega) (by rw [len_f]; omega) (by
      have h1 := dir_ray (r := r) (L := L₀) (W := List.replicate M₀ (er r - 1)) (k := 0) (by omega)
      rw [Nat.add_zero] at h1
      rw [h1]
      rcases getD_mem_dir (X := X) (m := m₀) (n := μ) (e := er r) (t := X.length) (by rw [len_f]; omega) with k | k | k
      · omega
      · exact k.2.2
      · omega)
    have h1 := dir_ray (r := r) (L := L₀) (W := List.replicate M₀ (er r - 1)) (k := 0) (by omega)
    have h2 := eF 0 (by omega)
    rw [Nat.add_zero] at h1 h2
    rw [h1, h2, ku_zero, node_a le_rfl, hp] at this
    unfold cY; omega
  have lastd : (dirs 0 r ++ (List.replicate L₀ (er r) ++ List.replicate M₀ (er r - 1))).getD ((dirs 0 r ++ (List.replicate L₀ (er r) ++ List.replicate M₀ (er r - 1))).length - 1) 0 = if M₀ = 0 then er r else er r - 1 := by
    rw [len_f]
    rcases getD_mem_dir (X := dirs 0 r) (m := L₀) (n := M₀) (e := er r) (t := (dirs 0 r).length + L₀ + M₀ - 1) (by rw [len_f]; omega) with k | k | k
    · omega
    · rw [k.2.2, if_pos (by omega)]
    · rw [k.2.2, if_neg (by omega)]
  have kF := c_ku r (orgR r) L₀ M₀
  have kN := c_ku r p m₀ μ
  -- the end of the next ray
  have hμ : 1 ≤ M₀ → M₀ ≤ μ := by
    intro M1
    have e1 : cY r (p + ku m₀ (er r) + ku μ (er r - 1)) = cY r (orgR r + ku L₀ (er r) + ku M₀ (er r - 1)) := by
      cases last with
      | false => rw [← endN, ← endF, f0.arrive rfl]
      | true =>
        have := (f0.target rfl).1
        rw [lastd, if_neg (by omega), endN, endF, adv_opp, adv_opp] at this
        unfold cY; omega
    omega
  -- the corner behind the parallel ray
  have hc : (L₀ : ℤ) ≤ cS r p + m₀ := by
    by_cases M0 : M₀ = 0
    · have μ1 := μ0 M0
      have e1 : cX r (p + ku m₀ (er r) + ku μ (er r - 1)) = cX r (orgR r + ku L₀ (er r) + ku M₀ (er r - 1)) := by
        cases last with
        | false => rw [← endN, ← endF, f0.arrive rfl]
        | true =>
          have := (f0.target rfl).1
          rw [lastd, if_pos M0, endN, endF] at this
          unfold cX; omega
      have := cS_sum r p
      omega
    · have μ1 := (b4 (by omega)).1
      have h1 : (dirs 0 r ++ (List.replicate L₀ (er r) ++ List.replicate M₀ (er r - 1))).getD ((dirs 0 r).length + L₀) 0 = er r - 1 := by
        rcases getD_mem_dir (X := dirs 0 r) (m := L₀) (n := M₀) (e := er r) (t := (dirs 0 r).length + L₀) (by rw [len_f]; omega) with k | k | k
        · omega
        · omega
        · exact k.2.2
      have := f0.beta (X.length + m₀) ((dirs 0 r).length + L₀) (by rw [len_f]; omega) (by rw [len_f]; omega) (by
        rw [h1]
        rcases getD_mem_dir (X := X) (m := m₀) (n := μ) (e := er r) (t := X.length + m₀) (by rw [len_f]; omega) with k | k | k
        · omega
        · omega
        · exact k.2.2)
      rw [h1, eF L₀ le_rfl, node_b le_rfl, hp, show er r - 1 + 2 = er r + 1 by ring] at this
      have k1 := c_ku r (orgR r) L₀ 0
      have k2 := c_ku r p m₀ 0
      rw [ku_zero] at k1 k2
      rw [ku_zero] at this
      unfold cS at k1 k2 c0 ⊢
      omega
  have fin : Fits last (dirs 0 (r ++ (L₀ + 2 * i₁) :: tl (M₀ + 2 * i₂))) P (dirs d (G (m₀ + 2 * i₁) (μ + 2 * i₂))) := by
    rw [dirs_form, dG _ _ (fun h => by rw [μ0 h, i20 h])]
    by_cases M0 : M₀ = 0
    · rw [i20 M0]; exact f1
    · rw [← List.append_assoc, ← List.append_assoc] at f1 ⊢
      have lx : (X ++ List.replicate (m₀ + 2 * i₁) (er r)).length = X.length + (m₀ + 2 * i₁) := by simp
      have lz : (dirs 0 r ++ List.replicate (L₀ + 2 * i₁) (er r)).length = (dirs 0 r).length + (L₀ + 2 * i₁) := by simp
      refine ext_ray (2 * i₂) f1 (by omega) (b4 (by omega)).1 ?_ ?_ ?_
      · intro t ht
        rcases Nat.lt_or_ge t X.length with c' | c'
        · rw [getD_left _ _ c']; have := b5 t c'; omega
        · rw [getD_rep_end c' (by omega)]; omega
      · intro t ht
        rcases Nat.lt_or_ge t (dirs 0 r).length with c' | c'
        · rw [getD_left _ _ c']; have := dirs_gt r 0 t c'; unfold er; omega
        · rw [getD_rep_end c' (by omega)]; omega
      · rintro rfl t ht
        have a0 := f1.arrive rfl
        rw [List.append_assoc, List.append_assoc, endN, endF] at a0
        have a1 := c_ku r p (m₀ + 2 * i₁) μ
        have a2 := c_ku r (orgR r) (L₀ + 2 * i₁) M₀
        rw [a0] at a1
        have a3 := c_ku r (orgR r) (L₀ + 2 * i₁) 0
        have μ1 := (b4 (by omega)).1
        rw [show er r - 1 + 1 = er r by ring, lz, node_rep_end le_rfl, ← lastNode_eq]
        change _ < advance (er r) (orgR r + ku (L₀ + 2 * i₁) (er r)) + _
        rw [ku_zero] at a3
        have key : cX r (node P (X ++ List.replicate (m₀ + 2 * i₁) (er r)) t) < cX r (orgR r + ku (L₀ + 2 * i₁) (er r)) + M₀ := by
          rcases Nat.lt_or_ge X.length t with c' | c'
          · obtain ⟨k, rfl⟩ : ∃ k, t = X.length + k := ⟨t - X.length, by omega⟩
            rw [node_rep_end (by omega), hp]
            have a4 := c_ku r p k 0
            rw [ku_zero] at a4
            omega
          · rw [node_append_left _ _ _ _ c']
            have := near t c'
            omega
        unfold cX at key
        omega
  -- the cost
  have jR : j < R.length := by rw [hR, hG]; split_ifs <;> simp <;> omega
  have cost0 : newCost kd last (j + 1) R = c := by have := h.cost_eq; rw [pl] at this; exact this
  have cost1 := new_long kd last i₁ R j jR
  rw [cost0, hR, rG] at cost1
  have cost2 : newCost kd last 0 (G (m₀ + 2 * i₁) (μ + 2 * i₂)) = newCost kd last 0 (G (m₀ + 2 * i₁) μ) + i₂ * 1232354 := by
    rcases Nat.eq_zero_or_pos i₂ with h0 | h0
    · rw [h0]; simp
    · have M6 := hM h0
      have := new_old kd last i₂ (G (m₀ + 2 * i₁) μ) (j + 1) (by omega) (by rw [hG, if_neg (by omega)]; simp; omega) (by
        rw [hG, if_neg (by omega), show B ++ (m₀ + 2 * i₁) :: μ :: Z = (B ++ [m₀ + 2 * i₁]) ++ μ :: Z by simp, ← b1]
        have : (B ++ [m₀ + 2 * i₁]).length = B.length + 1 := by simp
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by omega)]
        simp; have := hμ (by omega); omega)
      rw [← this]
      congr 1
      rw [hG, hG, if_neg (by omega), if_neg (by omega), show B ++ (m₀ + 2 * i₁) :: μ :: Z = (B ++ [m₀ + 2 * i₁]) ++ μ :: Z by simp,
        show j + 1 = (B ++ [m₀ + 2 * i₁]).length by simp; omega, raise_mid]
      simp
  have hg : (TrueB last r (L₀ + 2 * i₁) (tl (M₀ + 2 * i₂))).g = (LongB last r L₀ (tl M₀)).g ∧ ((M₀ = 0 ∧ (LongB last r L₀ (tl M₀)).g - 1 = er r - 1) ∨ (LongB last r L₀ (tl M₀)).g - 1 = er r - 2) := by
    unfold Beg.g er tl
    by_cases M0 : M₀ = 0
    · rw [i20 M0, M0]; constructor
      · simp
      · left; exact ⟨rfl, by simp⟩
    · rw [if_neg M0, if_neg (by omega)]; constructor
      · simp
      · right; simp; ring
  refine ⟨newCost kd last 0 (G (m₀ + 2 * i₁) (μ + 2 * i₂)), G (m₀ + 2 * i₁) (μ + 2 * i₂), by rw [cost2]; omega, ?_⟩
  refine ⟨fin, ?_, ?_, rfl, fun h => absurd rfl h, ?_, ?_⟩
  · rw [hR, hG] at hfirst
    rw [hG]
    cases B with
    | nil => split_ifs <;> simp <;> omega
    | cons x B => split_ifs at hfirst ⊢ <;> simpa using hfirst
  · have tw := h.two
    rw [hR, hG] at tw
    rw [hG]
    intro q hq
    cases B with
    | nil =>
      split_ifs at tw hq with M0
      · exact tw q (by simpa using hq)
      · simp only [List.nil_append, List.tail_cons, List.mem_cons] at tw hq
        rcases hq with rfl | hq
        · have := tw μ (Or.inl rfl); omega
        · exact tw q (Or.inr hq)
    | cons x B =>
      split_ifs at tw hq with M0
      · simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_cons] at tw hq
        rcases hq with hq | rfl | hq
        · exact tw q (Or.inl hq)
        · have := tw m₀ (Or.inr (Or.inl rfl)); omega
        · exact tw q (Or.inr (Or.inr hq))
      · simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_cons] at tw hq
        rcases hq with hq | rfl | rfl | hq
        · exact tw q (Or.inl hq)
        · have := tw m₀ (Or.inr (Or.inl rfl)); omega
        · have := tw μ (Or.inr (Or.inr (Or.inl rfl))); omega
        · exact tw q (Or.inr (Or.inr (Or.inr hq)))
  · rcases h.start with s | ⟨s1, j', s2, s3, s4, s5, s6⟩ | s
    · exact Or.inl s
    · refine Or.inr (Or.inl ⟨s1, j', s2, s3, s4, s5, ?_⟩)
      rintro (k | k)
      · refine s6 (Or.inl (known_up pre hL (by omega) (tl_len _) k ?_))
        by_cases nr : (LongB last r L₀ (tl M₀)).near (P + u d)
        · exact Or.inl nr
        · right
          rw [near_long] at nr
          have e1 : node P (dirs d R) 1 = P + u d := by rw [node_succ _ _ _ (by rw [N0, len_f]; omega), hd0, node_zero]
          rcases Nat.eq_zero_or_pos j with j0 | j0
          · have B0 : B = [] := List.length_eq_zero_iff.1 (by omega)
            rw [B0] at hX
            have X0 : X = [] := hX.symm
            have pP : p = P := by rw [← hp, X0]; rfl
            have de : d = er r := by rw [← hj, j0]; simp
            rw [de] at nr ⊢
            have cu := c_u r P
            have nP := near 0 (by omega)
            rw [node_zero] at nP
            have ss := cS_sum r P
            rw [pP] at yp
            rw [cu.2.2.1]
            by_contra hy
            have y0 : cY r P = 0 := by omega
            refine lines j' s2 (by omega) ?_
            rw [← s5]
            have : P = orgR r + ku (L₀ - 1) (er r) := by
              have cc := coords (r := r) (L₀ - 1)
              apply point_eq (e := er r)
              · have : cX r P = cX r (orgR r + ku (L₀ - 1) (er r)) := by rw [cc.1]; omega
                unfold cX at this; omega
              · have : cY r P = cY r (orgR r + ku (L₀ - 1) (er r)) := by rw [cc.2.2]; omega
                unfold cY at this; omega
            rw [mem_known, near_long]
            refine ⟨Or.inl ?_, nP⟩
            rw [path_long, mem_nodes_iff]
            exact ⟨(dirs 0 r).length + (L₀ - 1), by simp; omega, by rw [on_ray (by omega)]; exact this⟩
          · exfalso
            have := near 1 (b6 j0)
            rw [N0, node_a (b6 j0)] at e1
            rw [e1] at this
            exact nr this
      · exact s6 (Or.inr k)
    · exact Or.inr (Or.inr s)
  · obtain ⟨al1, al2⟩ := h.alive
    refine ⟨?_, al2⟩
    rw [hg.1, dG _ _ (fun h => by rw [μ0 h, i20 h])]
    rw [N0] at al1
    refine alive_up pre b2 (by omega) b5 (by rw [hp]; omega) (by split_ifs <;> omega) hi ?_ al1
    rcases hg.2 with ⟨k1, k2⟩ | k2
    · left; exact ⟨by rw [μ0 k1, i20 k1], k2⟩
    · right; exact k2

end KagomeFront.Pic
