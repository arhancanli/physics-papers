/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.ReduceTurn
import KagomeFront.ReduceCost
import KagomeFront.Channel
import KagomeFront.Base

/-! # Lemma 8.3: a channel always gives a cheap plan (line A)

First part: the plan in the channel fits, for all lengths (`fit_first`, `fit_last`).  Second part: for a board, the plan leaves the chain to the left by at most 180 degrees (`leaves`).
Third part, `channel`: if a node of the chain lies in the strip `7 ≤ s ≤ L`, `1 ≤ y ≤ 4` over a long ray, (8.1) holds. -/

namespace KagomeFront.Pic

/-! ## The plan fits -/

theorem fits_true {F N : List ℤ} {P : ℤ × ℤ} (h : Fits false F P N)
    (t : ∀ s, s < N.length → advance (F.getD (F.length - 1) 0) (node P N s) < advance (F.getD (F.length - 1) 0) (node P N N.length)) : Fits true F P N :=
  ⟨h.posF, h.posN, h.rightF, h.rightN, h.simple, h.same, fun h' => by simp at h', fun _ => ⟨by rw [h.arrive rfl], t⟩, h.beta, h.gamma, h.tips⟩

theorem org_node (r : List ℕ) : orgR r = node (0, 0) (dirs 0 r) (dirs 0 r).length := lastNode_eq _ _

theorem fit_first (la : Bool) {r : List ℕ} {L M u b : ℕ} {P : ℤ × ℤ} (hr : ∀ x ∈ r, 1 ≤ x) (hL : 1 ≤ L) (hM : 1 ≤ M) (hP : P + ku u (er r) + ku b (er r - 1) = orgR r + ku L (er r)) :
    Fits la (dirs 0 (r ++ [L, M])) P (List.replicate u (er r) ++ List.replicate (b + M) (er r - 1)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := uvals (er r)
  have h0 := channel_fits r L u b hr hL
  have c0 : rayStart (0, 0) 0 (r ++ [L, 1]) (r.length + 1) = orgR r + ku L (er r) := by
    rw [rayStart_append r [L, 1] (0, 0) 0 1, org_node, node_end]
    simp only [rayStart, zero_sub]; rfl
  have c1 : channelStart (orgR r + ku L (er r)) (er r) u b = P := by
    have := start_add (orgR r + ku L (er r)) (er r) u b
    rw [← hP] at this ⊢
    exact add_right_cancel (add_right_cancel this)
  have c2 : dirs (channelDir (er r) u) (channelRays u b) = List.replicate u (er r) ++ List.replicate (b + 1) (er r - 1) := by
    unfold channelDir channelRays
    split_ifs with h
    · subst h; simp [dirs]
    · simp [dirs]
  have c3 : ∀ M, 1 ≤ M → dirs 0 (r ++ [L, M]) = (dirs 0 r ++ List.replicate L (er r)) ++ List.replicate M (er r - 1) := by
    intro M hM
    have := dirs_form r L M
    unfold tl at this
    rw [if_neg (by omega)] at this
    rw [this, List.append_assoc]
  change Fits false (dirs 0 (r ++ [L, 1])) (channelStart _ (er r) u b) (dirs (channelDir (er r) u) (channelRays u b)) at h0
  rw [c0, c1, c2, c3 1 le_rfl] at h0
  have e0 : node (0, 0) (dirs 0 r ++ List.replicate L (er r)) (dirs 0 r ++ List.replicate L (er r)).length = orgR r + ku L (er r) := by
    rw [List.length_append, List.length_replicate, node_rep_end le_rfl, ← org_node]
  have h1 := ext_ray (M - 1) h0 le_rfl (by omega) (fun t ht => by rw [getD_replicate' _ (by simpa using ht)]; omega) (fun t ht => by
      rcases Nat.lt_or_ge t (dirs 0 r).length with c | c
      · rw [getD_left _ _ c]; have := dirs_gt r 0 t c; unfold er; omega
      · rw [getD_rep_end c (by simpa using ht)]; omega) (fun _ t ht => by
      rw [List.length_replicate] at ht
      rw [e0, node_replicate _ _ _ _ ht, show er r - 1 + 1 = er r by ring, ← hP]
      simp only [advance_ku, a1, a2]; push_cast; omega)
  rw [show 1 + (M - 1) = M by omega, show b + 1 + (M - 1) = b + M by omega, ← c3 M hM] at h1
  cases la with
  | false => exact h1
  | true =>
    refine fits_true h1 ?_
    have hl : (dirs 0 (r ++ [L, M])).getD ((dirs 0 (r ++ [L, M])).length - 1) 0 = er r - 1 := by rw [c3 M hM]; exact getD_rep_end (by simp; omega) (by simp; omega)
    rw [hl]
    have k1 : adv (er r - 1) (ux (er r)) (uy (er r)) = 0 := (adv_values (er r)).2.2.2.2
    have k2 : adv (er r - 1) (ux (er r - 1)) (uy (er r - 1)) = 1 := (adv_values (er r - 1)).2.2.2.1
    have lu : (List.replicate u (er r)).length = u := by simp
    have n1 : ∀ t, t ≤ u → node P (List.replicate u (er r) ++ List.replicate (b + M) (er r - 1)) t = P + ku t (er r) := fun t ht => by rw [node_append_left _ _ _ _ (by rw [lu]; exact ht), node_replicate _ _ _ _ ht]
    have n2 : ∀ k, k ≤ b + M → node P (List.replicate u (er r) ++ List.replicate (b + M) (er r - 1)) (u + k) = P + ku u (er r) + ku k (er r - 1) := fun k hk => by
      have := node_rep_end (X := List.replicate u (er r)) (g := er r - 1) (P := P) hk
      rw [lu, node_replicate _ _ _ _ le_rfl] at this; exact this
    intro s hs
    rw [List.length_append, List.length_replicate, List.length_replicate] at hs ⊢
    rw [n2 _ le_rfl]
    rcases Nat.lt_or_ge u s with c | c
    · obtain ⟨k, rfl⟩ : ∃ k, s = u + k := ⟨s - u, by omega⟩
      rw [n2 k (by omega)]
      simp only [advance_ku, k1, k2]; push_cast; omega
    · rw [n1 s c]
      simp only [advance_ku, k1, k2]; push_cast; omega

theorem fit_last {r : List ℕ} {L v : ℕ} {P : ℤ × ℤ} (hr : ∀ x ∈ r, 1 ≤ x) (hL : 1 ≤ L) (hv : 1 ≤ v) (hX : cX r P + v = L) (hY : 0 ≤ cY r P) : Fits true (dirs 0 (r ++ [L])) P (List.replicate v (er r)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := uvals (er r)
  have c3 : dirs 0 (r ++ [L]) = dirs 0 r ++ List.replicate L (er r) := by
    have := dirs_form r L 0
    simpa [tl] using this
  have hp : ∀ x ∈ r ++ [L], 1 ≤ x := by
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact hr x h
    · rw [List.mem_singleton] at h; omega
  have rF := dirs_right (r ++ [L]) 0 hp
  rw [c3] at rF ⊢
  have lF : (dirs 0 r ++ List.replicate L (er r)).length = (dirs 0 r).length + L := by simp
  have lN : (List.replicate v (er r)).length = v := by simp
  have nN : ∀ t, t ≤ v → node P (List.replicate v (er r)) t = P + ku t (er r) := fun t ht => node_replicate _ _ _ _ ht
  have nF : ∀ k, k ≤ L → node (0, 0) (dirs 0 r ++ List.replicate L (er r)) ((dirs 0 r).length + k) = orgR r + ku k (er r) := fun k hk => by rw [node_rep_end hk, ← org_node]
  have dN : ∀ t, t < v → (List.replicate v (er r)).getD t 0 = er r := fun t ht => getD_replicate' _ ht
  have dF : ∀ t, (dirs 0 r).length ≤ t → t < (dirs 0 r).length + L → (dirs 0 r ++ List.replicate L (er r)).getD t 0 = er r := fun t a b => getD_rep_end a b
  have gF : ∀ t, t < (dirs 0 r).length → er r < (dirs 0 r ++ List.replicate L (er r)).getD t 0 := fun t ht => by rw [getD_left _ _ ht]; have := dirs_gt r 0 t ht; unfold er; omega
  have last : (dirs 0 r ++ List.replicate L (er r)).getD ((dirs 0 r ++ List.replicate L (er r)).length - 1) 0 = er r := by rw [lF]; exact dF _ (by omega) (by omega)
  have hX' : advance (er r) P + v = advance (er r) (orgR r) + L := by unfold cX at hX; omega
  refine ⟨by omega, by omega, rF, fun t ht => Or.inl ?_, fun s t hst ht heq => ?_, ?_, fun h => by simp at h, fun _ => ?_, ?_, ?_, ?_⟩
  · rw [lN] at ht; rw [dN _ ht, dN _ (by omega)]
  · rw [lN] at ht
    rw [nN s (by omega), nN t ht] at heq
    have := congrArg (advance (er r)) heq
    simp only [advance_ku, a1] at this; omega
  · rw [last, lN]; exact dN _ (by omega)
  · rw [last, lN, lF, nN v le_rfl, nF L le_rfl]
    simp only [advance_ku, a1]
    refine ⟨by omega, fun s hs => ?_⟩
    rw [nN s hs.le]; simp only [advance_ku, a1]; omega
  · intro s t hs ht hd
    rw [lN] at hs
    rw [lF] at ht
    rw [dN s hs] at hd
    rcases Nat.lt_or_ge t (dirs 0 r).length with c | c
    · have := gF t c; omega
    · obtain ⟨k, rfl⟩ : ∃ k, t = (dirs 0 r).length + k := ⟨t - (dirs 0 r).length, by omega⟩
      rw [← hd, nF k (by omega), nN s hs.le]
      simp only [advance_ku, a6]
      unfold cY at hY; omega
  · intro s t hs ht hd
    rw [lN] at hs
    rw [dN s hs] at hd
    exfalso
    rcases Nat.lt_or_ge 0 (dirs 0 r).length with c | c
    · have := gF 0 c; omega
    · rw [dF 0 c (by omega)] at hd; omega
  · intro s hs hd
    rw [lN] at hs
    rw [dN _ hs, dN _ (by omega)] at hd; omega

/-! ## No dead node -/

theorem tame_far {r : List ℕ} {P : ℤ × ℤ} {ds : List ℤ} (hd : ∀ t, t < ds.length → ds.getD t 0 = er r ∨ ds.getD t 0 = er r - 1) (h : 7 ≤ cS r P) : ∀ t, t ≤ ds.length → 7 ≤ cS r (node P ds t)
  | 0, _ => by rw [node_zero]; exact h
  | t + 1, ht => by
    have ih := tame_far hd h t (by omega)
    rw [node_succ _ _ _ (by omega)]
    have := c_u r (node P ds t)
    rcases hd t (by omega) with k | k <;> rw [k] <;> omega

theorem alive_far {r : List ℕ} (pre : Pre r) {P : ℤ × ℤ} {ds : List ℤ} (hd : ∀ t, t < ds.length → ds.getD t 0 = er r ∨ ds.getD t 0 = er r - 1) (h : 7 ≤ cS r P) {c i : ℕ} (hc : c < 4) (hi : i < 6) (z : ℤ) :
    (∀ q ∈ (nodes P ds).tail ++ tips P (ds ++ [z]), dead c i q = false) ∧ dead c i P = false := by
  have far := tame_far hd h
  refine ⟨fun q hq => ?_, pre.far hc hi h⟩
  refine pre.far hc hi ?_
  rcases List.mem_append.1 hq with hq | hq
  · obtain ⟨t, -, t2, rfl⟩ := mem_tail_iff.1 hq
    exact far t t2
  · obtain ⟨s, s1, -, rfl⟩ := mem_tips_iff.1 hq
    rw [List.length_append, List.length_singleton] at s1
    rw [node_append_left _ _ _ _ (by omega), getD_left _ _ (by omega)]
    have := far (s + 1) (by omega)
    have c := c_u r (node P ds (s + 1))
    rcases hd s (by omega) with k | k <;> rw [k] <;> omega

end KagomeFront.Pic

namespace KagomeFront.Board

open Pic

variable {B : Board}

/-! ## The side on which the plan leaves the chain -/

/-- A plan that starts at the node `y` of the chain, meets the chain nowhere else and is shorter than the old one leaves the chain to the left, by at most 180 degrees.  `cheap`: the old plan is so short
that no shorter plan meets the base path. -/
theorem leaves {l : List ℕ} (hl : B.Rays l) (hL : Lengths l) (hao : B.a < B.o) (far : ∀ j, j < B.o - B.a → Far ⟨true, l, 0⟩ B.back j) (tf : B.TipsFree)
    (cheap : (B.n : ℤ) - B.o ≤ advance B.gt (B.turned.p B.n) - advance B.gt (B.turned.p B.a)) {la : Bool} {F ds : List ℤ} (hF : F <+: dirs 0 l) (hla : if la = true then F = dirs 0 l else F.length < (dirs 0 l).length)
    {y : ℕ} (hy : B.a ≤ y) (hyo : y < B.o) (h : Fits la F (B.turned.p y) ds) (hshort : ds.length < F.length)
    (off : ∀ t, 1 ≤ t → t ≤ ds.length → ∀ i, B.a ≤ i → i ≤ B.o → B.turned.p i ≠ node (B.turned.p y) ds t)
    (lo : ∀ t, t ≤ ds.length → ∃ i, i ≤ B.n ∧ advance B.gt (B.turned.p i) ≤ advance B.gt (node (B.turned.p y) ds t))
    (hi : la = false → ∀ t, t ≤ ds.length → advance B.gt (node (B.turned.p y) ds t) < advance B.gt (B.turned.p B.n)) :
    B.a < y ∧ B.turned.D y < ds.getD 0 0 ∧ ds.getD 0 0 ≤ B.turned.D y + 3 := by
  have hn := hl.1
  have ho := B.o_lt
  have ha := B.a_pos
  have hF0 := h.posF
  have hd0 := h.posN
  have cf := chain_far hl hL hao far
  have hFl := hF.length_le
  have S := setting hl hF hF0
  have hS : (setting hl hF hF0).Γ = B.turned := rfl
  -- the end of the new plan
  have fin : advance B.gt (B.turned.p B.n) ≤ advance B.gt (node (B.turned.p y) ds ds.length) + (B.n - B.o - F.length : ℕ) := by
    have hnode := (setting hl hF hF0).node_F F.length le_rfl
    rw [hS] at hnode
    cases la with
    | false =>
      rw [h.arrive rfl, ← hnode]
      have := (B.turned.lip B.gt (B.o + F.length) (B.n - B.o - F.length) (by omega)).2
      rwa [show B.o + F.length + (B.n - B.o - F.length) = B.n by omega] at this
    | true =>
      have hFe : F = dirs 0 l := by simpa using hla
      obtain ⟨h1, h2⟩ := lengths_pos hL
      have hg := gt_eq hl hL
      have := (h.target rfl).1
      rw [hFe, dirs_last l 0 h1 h2, show (0 : ℤ) + 1 - l.length = B.gt by omega, ← hFe, ← hnode, show B.o + F.length = B.n by rw [hFe]; omega] at this
      rw [this, show B.n - B.o - F.length = 0 by rw [hFe]; omega]; simp
  -- no node behind `a`
  have clear : ∀ t, t ≤ ds.length → ∀ i, i ≤ B.a → B.turned.p i ≠ node (B.turned.p y) ds t := by
    intro t ht i hi heq
    have e := edges_needed B.gt (B.turned.p y) ds t (ds.length - t) (by omega)
    rw [show t + (ds.length - t) = ds.length by omega, ← heq] at e
    have sl := B.slit i hi
    have s2 : advance B.gt (B.turned.p i) ≤ advance B.gt (B.turned.p B.a) := by rw [turned_adv, turned_adv]; omega
    omega
  have hay : B.a < y := by
    rcases Nat.lt_or_ge B.a y with c | c
    · exact c
    · exact absurd (by rw [node_zero, show y = B.a by omega]) (clear 0 (by omega) B.a le_rfl)
  have cl : (setting hl hF hF0).Clear (B.turned.p y) ds := by
    intro t ht
    refine ⟨fun i hi => clear t ht i (by omega), ?_⟩
    obtain ⟨i, i1, i2⟩ := lo t ht
    have := (setting hl hF hF0).base i i1
    exact this.trans i2
  have st : (setting hl hF hF0).Starts (B.turned.p y) (ds.getD 0 0) ds (B.turned.p y) ds := Or.inl ⟨rfl, rfl, y, hy, hyo.le, rfl⟩
  refine ⟨hay, ?_⟩
  -- the last contact is `y`
  have at_y : ∀ s A, s < ds.length → B.a ≤ A + 1 → A + 1 ≤ B.o → B.turned.p (A + 1) = node (B.turned.p y) ds s → s = 0 ∧ A + 1 = y := by
    intro s A h1 h2 h3 h4
    have s0 : s = 0 := by
      by_contra c
      exact off s (by omega) h1.le (A + 1) h2 h3 h4
    rw [s0, node_zero] at h4
    exact ⟨s0, B.turned.index_eq (by omega) (by omega) h4⟩
  have next : node (B.turned.p y) ds 1 ≠ B.turned.p (y + 1) := fun e => off 1 le_rfl (by omega) (y + 1) (by omega) (by omega) e.symm
  have key : ∃ A, A + 1 = y ∧ B.turned.D y < ds.getD 0 0 ∧ ds.getD 0 0 ≤ B.turned.D A + 2 := by
    cases la with
    | false =>
      have hlt : F.length < (dirs 0 l).length := by simpa using hla
      obtain ⟨s, A, h1, h2, h3, h4, -, h6, -⟩ := joining_plan h rfl (setting hl hF hF0) (by omega) st cl
        (fun i hi => by
          have := cf.2
          rcases Nat.lt_or_ge i B.o with c | c
          · have := cf.1 i c
            rw [hS]; omega
          · rw [hS, show i = B.o by omega]; omega) (hi rfl) (turned_tips tf)
      obtain ⟨rfl, hA⟩ := at_y s A h1 h2 h3 h4
      have h6 := h6 (by rw [hS, hA]; exact next)
      rw [hS, hA] at h6
      exact ⟨A, hA, h6⟩
    | true =>
      have hFe : F = dirs 0 l := by simpa using hla
      obtain ⟨g1, g2⟩ := lengths_pos hL
      have hg := gt_eq hl hL
      have lastF : F.getD (F.length - 1) 0 = B.gt := by rw [hFe, dirs_last l 0 g1 g2]; omega
      obtain ⟨t1, t2⟩ := h.target rfl
      rw [lastF] at t1 t2
      obtain ⟨s, A, h1, h2, h3, h4, f, fv, -, w1, w2⟩ := (setting hl hF hF0).ends ((setting hl hF hF0).newPlan h rfl st cl) (by rw [hFe]; omega) lastF (by rw [h.same]; exact lastF) t1 t2
        (fun i hi => by
          have := cf.2
          rcases Nat.lt_or_ge i B.o with c | c
          · have := cf.1 i c
            rw [hS]; omega
          · rw [hS, show i = B.o by omega]; omega)
      obtain ⟨rfl, hA⟩ := at_y s A h1 h2 h3 h4
      have vD : ∀ i, f.v.D i = B.turned.D i := fun i => by rw [fv, hS]
      have vp : ∀ i, f.v.p i = B.turned.p i := fun i => by rw [fv, hS]
      have w20 : f.w.D (A + 1) = ds.getD 0 0 := w2 0
      have left := f.leaves_to_the_left (by
        intro e
        have h6 : f.w.p (A + 1 + 1) = node (B.turned.p y) ds 1 := w1 1
        have e2 := (h6.symm.trans e).trans (vp (A + 1 + 1))
        exact next (e2.trans (by rw [hA])))
      have tu := f.w.turn A (by omega)
      rw [f.same_D A (by omega), vD, w20] at tu
      rw [vD, w20, hA] at left
      exact ⟨A, hA, left, by omega⟩
  obtain ⟨A, hA, k1, k2⟩ := key
  refine ⟨k1, ?_⟩
  have tu := (far (B.o - 1 - A) (by omega)).turn
  rw [back_turned B (by omega), out_turned B (by omega), show B.o - (B.o - 1 - A + 1) = A by omega, show B.o - (B.o - 1 - A) = y by omega] at tu
  omega

end KagomeFront.Board
