/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.ReduceSound

/-! # Paths by index, and a longer last ray

`ext_ray`: if the old and the new plan end with a ray of the same direction, both can be made longer by the same number of edges. -/

namespace KagomeFront.Pic

theorem mem_nodes_iff {q P : ℤ × ℤ} {ds : List ℤ} : q ∈ nodes P ds ↔ ∃ t, t ≤ ds.length ∧ q = node P ds t := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 h
    have h1 : t < (nodes P ds).length := by
      by_contra h2
      rw [List.getElem?_eq_none (by omega)] at ht; simp at ht
    rw [length_nodes] at h1
    rw [get_nodes _ _ _ (by omega)] at ht
    exact ⟨t, by omega, (Option.some.inj ht).symm⟩
  · rintro ⟨t, h1, rfl⟩; exact mem_nodes ds P t h1

theorem mem_tail_iff {q P : ℤ × ℤ} {ds : List ℤ} : q ∈ (nodes P ds).tail ↔ ∃ t, 1 ≤ t ∧ t ≤ ds.length ∧ q = node P ds t := by
  cases ds with
  | nil => simp only [nodes, List.tail_cons, List.not_mem_nil, List.length_nil, false_iff, not_exists]; omega
  | cons d ds =>
    simp only [nodes, List.tail_cons, mem_nodes_iff, List.length_cons]
    constructor
    · rintro ⟨t, h1, h2⟩; exact ⟨t + 1, by omega, by omega, h2⟩
    · rintro ⟨t, h1, h2, h3⟩
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      exact ⟨s, by omega, h3⟩

theorem mem_tips_iff {q : ℤ × ℤ} : ∀ {ds : List ℤ} {P : ℤ × ℤ}, q ∈ tips P ds ↔ ∃ s, s + 1 < ds.length ∧ ds.getD (s + 1) 0 = ds.getD s 0 - 1 ∧ q = node P ds (s + 1) + u (ds.getD s 0)
  | [], P => by simp [tips]
  | [d], P => by simp [tips]
  | d :: e :: ds, P => by
    have ih := mem_tips_iff (q := q) (ds := e :: ds) (P := P + u d)
    have key : (∃ s, s + 1 < (d :: e :: ds).length ∧ (d :: e :: ds).getD (s + 1) 0 = (d :: e :: ds).getD s 0 - 1 ∧ q = node P (d :: e :: ds) (s + 1) + u ((d :: e :: ds).getD s 0)) ↔
        (e = d - 1 ∧ q = P + u d + u d) ∨ q ∈ tips (P + u d) (e :: ds) := by
      rw [ih]
      constructor
      · rintro ⟨s, h1, h2, h3⟩
        cases s with
        | zero => left; exact ⟨by simpa using h2, by simpa [node] using h3⟩
        | succ s => right; exact ⟨s, by simpa using h1, by simpa using h2, by simpa [node] using h3⟩
      · rintro (⟨h1, h2⟩ | ⟨s, h1, h2, h3⟩)
        · exact ⟨0, by simp, by simpa using h1, by simpa [node] using h2⟩
        · exact ⟨s + 1, by simpa using h1, by simpa using h2, by simpa [node] using h3⟩
    rw [key]
    have t : tips P (d :: e :: ds) = if e = d - 1 then (P + u d + u d) :: tips (P + u d) (e :: ds) else tips (P + u d) (e :: ds) := rfl
    rw [t]
    split_ifs with h
    · rw [List.mem_cons]; exact ⟨fun k => k.imp (fun x => ⟨h, x⟩) id, fun k => k.imp (fun x => x.2) id⟩
    · exact ⟨Or.inr, fun k => k.resolve_left (fun x => h x.1)⟩

theorem dirs_le : ∀ (a : List ℕ) (d : ℤ) (t : ℕ), t < (dirs d a).length → (dirs d a).getD t 0 ≤ d
  | [], _, _, h => by simp [dirs] at h
  | l :: a, d, t, h => by
    simp only [dirs, List.length_append, List.length_replicate] at h ⊢
    rcases Nat.lt_or_ge t l with h' | h'
    · rw [getD_left _ _ (by simpa using h'), getD_replicate' d h']
    · obtain ⟨s, rfl⟩ : ∃ s, t = l + s := ⟨t - l, by omega⟩
      have e := getD_right (List.replicate l d) (dirs (d - 1) a) s
      rw [List.length_replicate] at e
      rw [e]
      have := dirs_le a (d - 1) s (by omega)
      omega

/-! ## The last ray becomes longer -/

theorem getD_rep_end {X : List ℤ} {m : ℕ} {g : ℤ} {t : ℕ} (h1 : X.length ≤ t) (h2 : t < X.length + m) : (X ++ List.replicate m g).getD t 0 = g := by
  obtain ⟨s, rfl⟩ : ∃ s, t = X.length + s := ⟨t - X.length, by omega⟩
  rw [getD_right, getD_replicate' g (by omega)]

theorem node_rep_end {X : List ℤ} {m : ℕ} {g : ℤ} {P : ℤ × ℤ} {k : ℕ} (h2 : k ≤ m) : node P (X ++ List.replicate m g) (X.length + k) = node P X X.length + ku k g := by
  rw [node_append_right, node_replicate g m _ k h2]

theorem ext_true {XF X : List ℤ} {g : ℤ} {M m : ℕ} {P : ℤ × ℤ} (s : ℕ) (h : Fits true (XF ++ List.replicate M g) P (X ++ List.replicate m g)) (hM : 1 ≤ M) (hm : 1 ≤ m)
    (hF : ∀ t, t < XF.length → g < XF.getD t 0) : Fits true ((XF ++ List.replicate M g) ++ List.replicate s g) P ((X ++ List.replicate m g) ++ List.replicate s g) := by
  have lF : (XF ++ List.replicate M g).length = XF.length + M := by simp
  have lN : (X ++ List.replicate m g).length = X.length + m := by simp
  have eF : ∀ t, XF.length ≤ t → t < XF.length + M → (XF ++ List.replicate M g).getD t 0 = g := fun t a b => getD_rep_end a b
  have eN : ∀ t, X.length ≤ t → t < X.length + m → (X ++ List.replicate m g).getD t 0 = g := fun t a b => getD_rep_end a b
  have f0 : g ≤ (XF ++ List.replicate M g).getD 0 0 := by
    rcases Nat.eq_zero_or_pos XF.length with h0 | h0
    · rw [eF 0 (by omega) (by omega)]
    · rw [getD_left _ _ h0]; exact (hF 0 h0).le
  have cF : ∀ k, k ≤ M → advance (g + 2) (node (0, 0) (XF ++ List.replicate M g) (XF.length + k)) = advance (g + 2) (node (0, 0) XF XF.length) := fun k hk => by
    rw [node_rep_end hk, advance_ku, (adv_values g).2.2.1]; ring
  have cN : ∀ k, k ≤ m → advance (g + 2) (node P (X ++ List.replicate m g) (X.length + k)) = advance (g + 2) (node P X X.length) := fun k hk => by
    rw [node_rep_end hk, advance_ku, (adv_values g).2.2.1]; ring
  generalize hF0 : XF ++ List.replicate M g = F at *
  generalize hN0 : X ++ List.replicate m g = N at *
  have last : F.getD (F.length - 1) 0 = g := eF _ (by omega) (by omega)
  obtain ⟨t1, t2⟩ := h.target rfl
  rw [last] at t1 t2
  have pF : ∀ t, t ≤ F.length → node (0, 0) (F ++ List.replicate s g) t = node (0, 0) F t := fun t ht => node_append_left _ _ _ _ ht
  have pN : ∀ t, t ≤ N.length → node P (N ++ List.replicate s g) t = node P N t := fun t ht => node_append_left _ _ _ _ ht
  have qF : ∀ k, k ≤ s → node (0, 0) (F ++ List.replicate s g) (F.length + k) = node (0, 0) F F.length + ku k g := fun k hk => node_rep_end hk
  have qN : ∀ k, k ≤ s → node P (N ++ List.replicate s g) (N.length + k) = node P N N.length + ku k g := fun k hk => node_rep_end hk
  have aF : ∀ k, k ≤ s → advance g (node (0, 0) (F ++ List.replicate s g) (F.length + k)) = advance g (node (0, 0) F F.length) + k := fun k hk => by
    rw [qF k hk, advance_ku, (adv_values g).2.2.2.1]; ring
  have aN : ∀ k, k ≤ s → advance g (node P (N ++ List.replicate s g) (N.length + k)) = advance g (node P N N.length) + k := fun k hk => by
    rw [qN k hk, advance_ku, (adv_values g).2.2.2.1]; ring
  have dF : ∀ t, t < F.length → (F ++ List.replicate s g).getD t 0 = F.getD t 0 := fun t ht => getD_left _ _ ht
  have dN : ∀ t, t < N.length → (N ++ List.replicate s g).getD t 0 = N.getD t 0 := fun t ht => getD_left _ _ ht
  have dF' : ∀ t, F.length ≤ t → t < F.length + s → (F ++ List.replicate s g).getD t 0 = g := fun t a b => getD_rep_end a b
  have dN' : ∀ t, N.length ≤ t → t < N.length + s → (N ++ List.replicate s g).getD t 0 = g := fun t a b => getD_rep_end a b
  have eNl : ∀ t, X.length ≤ t → t < N.length + s → (N ++ List.replicate s g).getD t 0 = g := fun t a b => by
    rcases Nat.lt_or_ge t N.length with c | c
    · rw [dN t c]; exact eN t a (by omega)
    · exact dN' t c b
  have LF : (F ++ List.replicate s g).length = F.length + s := by simp
  have LN : (N ++ List.replicate s g).length = N.length + s := by simp
  have last' : (F ++ List.replicate s g).getD (F.length + s - 1) 0 = g := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [dF _ (by omega)]; exact last
    · exact dF' _ (by omega) (by omega)
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, fun h => by simp at h, fun _ => ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [LF] at ht
    rcases Nat.lt_or_ge (t + 1) F.length with c | c
    · rw [dF _ c, dF _ (by omega)]; exact h.rightF t c
    · left
      rw [dF' _ c ht]
      rcases Nat.lt_or_ge t F.length with c' | c'
      · rw [dF _ c', eF t (by omega) (by omega)]
      · rw [dF' _ c' (by omega)]
  · intro t ht
    rw [LN] at ht
    rcases Nat.lt_or_ge (t + 1) N.length with c | c
    · rw [dN _ c, dN _ (by omega)]; exact h.rightN t c
    · left; rw [dN' _ c ht, eNl t (by omega) (by omega)]
  · intro a b hab hb heq
    rw [LN] at hb
    rcases (Nat.lt_or_ge N.length b).symm with c | c
    · rw [pN a (by omega), pN b c] at heq; exact h.simple a b hab c heq
    · obtain ⟨k, rfl⟩ : ∃ k, b = N.length + k := ⟨b - N.length, by omega⟩
      have h2 := aN k (by omega)
      rw [← heq] at h2
      rcases Nat.lt_or_ge a N.length with c' | c'
      · rw [pN a (by omega)] at h2; have := t2 a c'; omega
      · obtain ⟨j, rfl⟩ : ∃ j, a = N.length + j := ⟨a - N.length, by omega⟩
        rw [aN j (by omega)] at h2; omega
  · rw [LF, LN, last']; exact eNl _ (by omega) (by omega)
  · rw [LF, LN, last', aN s le_rfl, aF s le_rfl, t1]
    refine ⟨rfl, fun j hj => ?_⟩
    rcases Nat.lt_or_ge j N.length with c | c
    · rw [pN j c.le]; have := t2 j c; omega
    · obtain ⟨k, rfl⟩ : ∃ k, j = N.length + k := ⟨j - N.length, by omega⟩
      rw [aN k (by omega)]; omega
  · intro a b ha hb hd
    rw [LN] at ha
    rw [LF] at hb
    rcases Nat.lt_or_ge b F.length with c | c
    · rw [dF b c] at hd ⊢
      rcases Nat.lt_or_ge a N.length with c' | c'
      · rw [dN a c'] at hd
        rw [pF b c.le, pN a c'.le]; exact h.beta a b c' c hd
      · rw [dN' a c' ha] at hd
        have := h.beta (N.length - 1) b (by omega) c (by rw [eN _ (by omega) (by omega)]; exact hd)
        rw [← hd] at this ⊢
        obtain ⟨k, rfl⟩ : ∃ k, a = N.length + k := ⟨a - N.length, by omega⟩
        rw [pF b c.le, qN k (by omega), advance_ku, (adv_values g).2.2.1]
        have e1 := cN (m - 1) (by omega)
        have e2 := cN m le_rfl
        rw [show X.length + (m - 1) = N.length - 1 by omega] at e1
        rw [show X.length + m = N.length by omega] at e2
        rw [e2, ← e1]; simp only [mul_zero, add_zero]; omega
    · rw [dF' b c hb] at hd ⊢
      obtain ⟨k, rfl⟩ : ∃ k, b = F.length + k := ⟨b - F.length, by omega⟩
      have e3 := cF (M - 1) (by omega)
      have e4 := cF M le_rfl
      rw [show XF.length + (M - 1) = F.length - 1 by omega] at e3
      rw [show XF.length + M = F.length by omega] at e4
      rw [qF k (by omega), advance_ku, (adv_values g).2.2.1, e4, ← e3]
      rcases Nat.lt_or_ge a N.length with c' | c'
      · rw [dN a c'] at hd
        have := h.beta a (F.length - 1) c' (by omega) (by rw [last]; exact hd)
        rw [last] at this
        rw [pN a c'.le]; simp only [mul_zero, add_zero]; omega
      · have := h.beta (N.length - 1) (F.length - 1) (by omega) (by omega) (by rw [last]; exact eN _ (by omega) (by omega))
        rw [last] at this
        obtain ⟨j, rfl⟩ : ∃ j, a = N.length + j := ⟨a - N.length, by omega⟩
        rw [qN j (by omega), advance_ku, (adv_values g).2.2.1]
        have e1 := cN (m - 1) (by omega)
        have e2 := cN m le_rfl
        rw [show X.length + (m - 1) = N.length - 1 by omega] at e1
        rw [show X.length + m = N.length by omega] at e2
        rw [e2, ← e1]; simp only [mul_zero, add_zero]; omega
  · intro a b ha hb hd heq
    rw [LN] at ha
    rw [LF] at hb
    rw [dF 0 (by omega)] at hd
    have ha' : a < X.length := by
      by_contra c
      rw [eNl a (by omega) ha] at hd; omega
    rw [dN a (by omega)] at hd
    rw [pN (a + 1) (by omega)] at heq
    rcases (Nat.lt_or_ge F.length b).symm with c | c
    · rw [pF b c] at heq; exact h.gamma a b (by omega) c hd heq
    · obtain ⟨k, rfl⟩ : ∃ k, b = F.length + k := ⟨b - F.length, by omega⟩
      have h1 := aF k (by omega)
      rw [← heq] at h1
      have := t2 (a + 1) (by omega)
      omega
  · intro a ha hd b hb heq
    rw [LN] at ha hb
    have ha' : a + 1 < N.length := by
      by_contra c
      rw [eNl (a + 1) (by omega) ha, eNl a (by omega) (by omega)] at hd; omega
    rw [dN _ ha', dN a (by omega)] at hd
    rw [dN a (by omega), pN (a + 1) ha'.le] at heq
    rcases (Nat.lt_or_ge N.length b).symm with c | c
    · rw [pN b c] at heq; exact h.tips a ha' hd b c heq
    · obtain ⟨k, rfl⟩ : ∃ k, b = N.length + k := ⟨b - N.length, by omega⟩
      have h1 := aN k (by omega)
      rw [heq, advance_add] at h1
      have h2 := t2 (a + 1) ha'
      have h3 : advance g (u (N.getD a 0)) ≤ 1 := adv_le_one g _
      omega

theorem ext_ray {last : Bool} {XF X : List ℤ} {g : ℤ} {M m : ℕ} {P : ℤ × ℤ} (s : ℕ) (h : Fits last (XF ++ List.replicate M g) P (X ++ List.replicate m g)) (hM : 1 ≤ M) (hm : 1 ≤ m)
    (h1 : ∀ t, t < X.length → g < X.getD t 0) (hF : ∀ t, t < XF.length → g < XF.getD t 0)
    (near : last = false → ∀ t, t ≤ X.length → advance (g + 1) (node P X t) < advance (g + 1) (node (0, 0) XF XF.length) + M) :
    Fits last (XF ++ List.replicate (M + s) g) P (X ++ List.replicate (m + s) g) := by
  have key : Fits last ((XF ++ List.replicate M g) ++ List.replicate s g) P ((X ++ List.replicate m g) ++ List.replicate s g) := by
    cases last with
    | true => exact ext_true s h hM hm hF
    | false =>
      have near := near rfl
      have lF : (XF ++ List.replicate M g).length = XF.length + M := by simp
      have lN : (X ++ List.replicate m g).length = X.length + m := by simp
      have fin : advance (g + 1) (node (0, 0) (XF ++ List.replicate M g) (XF.length + M)) = advance (g + 1) (node (0, 0) XF XF.length) + M := by
        rw [node_rep_end le_rfl, advance_ku, (adv_values g).1]; ring
      have h' : Fits false ((XF ++ List.replicate M g) ++ []) P ((X ++ List.replicate m g) ++ []) := by rw [List.append_nil, List.append_nil]; exact h
      have r := stretch (e := g) s h' X.length (by omega) (fun t ht => by rw [List.append_nil, getD_left _ _ ht]; exact h1 t ht)
        (fun t a b => by rw [List.append_nil]; exact getD_rep_end a (by omega)) (fun j hj => by simp at hj) (by omega)
        (fun t ht => by
          rw [List.append_nil]
          rcases Nat.lt_or_ge t XF.length with c | c
          · rw [getD_left _ _ c]; exact (hF t c).le
          · rw [getD_rep_end c (by omega)])
        (by rw [List.append_nil, lF]; exact getD_rep_end (by omega) (by omega)) (fun j hj => by simp at hj)
        (fun t ht => by rw [List.append_nil, List.append_nil, lF, fin, node_append_left _ _ _ _ ht]; exact near t ht)
        (by rw [List.append_nil, List.append_nil, lF, lN, ← lF, ← lN, h.arrive rfl])
      simpa only [List.append_nil] using r
  simpa only [List.append_assoc, List.replicate_append_replicate] using key

end KagomeFront.Pic
