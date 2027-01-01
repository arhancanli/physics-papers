/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.Rest
import KagomeFront.WholeLost

/-! # The join of the new plan with the usable rest, without a line

`new_high`, `join`, `join_fits`, `join_alive` ask for a cheap plan only to know that it is SHORT.  Here the lengths stand in the hypotheses (`Board.Room`, `cheap'`), so one proof serves all lines; the cost of the plan of
the picture is not used (`Gen.Plan.toPic`). -/

namespace KagomeFront

open Pic Cost

/-- the plan of a picture has the same geometry for every line -/
theorem Pic.Gen.Plan.toPic {ℓ : Gen.Line} {b : Beg} {A : ℕ → ℤ} {m T N i c kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (p : Gen.Plan ℓ b A m T N i c kd P d R) :
    Pic.Plan b A m T N i (Pic.newCost kd b.last (b.place d) R) kd P d R := ⟨p.fits, p.first, p.two, rfl, p.long, p.start, p.alive⟩

theorem Board.new_highR {B : Board} {l : List ℕ} (hl : B.Rays l) (hL : Lengths l) {A : ℕ → ℤ} {k m T N i y kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (k1 : 1 ≤ k) (kl : k < l.length)
    (p : Plan ⟨false, l.take k, 0⟩ A m T N i y kd P d R)
    (cheap' : (R.sum : ℤ) + (l.drop k).sum + 5 ≤ advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) :
    ∀ t, t ≤ (dirs d R).length → advance B.gt (B.turned.p B.a) + 5 ≤ advance B.gt (node P (dirs d R) t) := by
  intro t ht
  obtain ⟨ltk, s1, s2, sn, two⟩ := Board.parts hl hL k1 kl
  obtain ⟨S, hS⟩ := Board.first_setting hl hL k1 kl
  have fits : Fits false (dirs 0 (l.take k)) P (dirs d R) := p.fits
  have endN : node P (dirs d R) (dirs d R).length = B.turned.p (B.o + (l.take k).sum) := by
    have := S.node_F _ le_rfl
    rw [hS, dirs_length] at this
    rw [fits.arrive rfl, dirs_length]; exact this.symm
  have lp := (B.Γ.lip B.g (B.o + (l.take k).sum) (l.drop k).sum (by omega)).2
  rw [sn] at lp
  have e := edges_needed B.gt P (dirs d R) t ((dirs d R).length - t) (by omega)
  rw [Nat.add_sub_cancel' ht, endN, Board.turned_adv, dirs_length] at e
  rw [Board.turned_adv]
  have f4 : ((R.sum - t : ℕ) : ℤ) ≤ R.sum := by exact_mod_cast Nat.sub_le R.sum t
  linarith

theorem Board.joinR {B : Board} {l : List ℕ} {r T N : ℕ} (h : B.Room l r T N) {k m i y kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (k1 : 1 ≤ k) (kl : k < l.length) (hm : m ≤ B.o - B.a)
    (p : Plan ⟨false, l.take k, 0⟩ B.back m T N i y kd P d R)
    (cheap' : (R.sum : ℤ) + (l.drop k).sum + 5 ≤ advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) :
    ∃ (S : Setting B.n B.a B.o B.gt (dirs 0 (l.take k))) (Q : ℤ × ℤ) (ds : List ℤ), S.Γ = B.turned ∧ S.Starts P d (dirs d R) Q ds ∧ S.Clear P (dirs d R) ∧ ∃ s A, S.JoinedAt Q ds s A := by
  have hl := h.rays
  have hL := h.lengths
  obtain ⟨ltk, s1, s2, sn, -⟩ := Board.parts hl hL k1 kl
  obtain ⟨S, hS⟩ := Board.first_setting hl hL k1 kl
  have fits : Fits false (dirs 0 (l.take k)) P (dirs d R) := p.fits
  have hd : (dirs d R).getD 0 0 = d := (head_dirs p.first d).2
  have cl : S.Clear P (dirs d R) := Board.new_clear (l := l) S hS (Board.new_highR hl hL k1 kl p cheap')
  obtain ⟨Q, ds, st⟩ := Board.new_start hl h.chain S hS hm p cl
  have strict : ∀ i, i < B.n → advance B.gt (S.Γ.p i) < advance B.gt (S.Γ.p B.n) := fun i hi => by
    rw [hS, Board.turned_adv, Board.turned_adv]; exact sub_lt_sub_right (B.target i hi) _
  have lastD : ∀ j, j + 1 = B.n → S.Γ.D j = B.gt := fun j hj => by
    rw [hS]; change B.Γ.D j - B.Γ.D B.o = B.g - B.Γ.D B.o; rw [B.last j hj]
  have gt := Board.gt_eq hl hL
  have low : ∀ t, t < (dirs d R).length → B.gt + 1 ≤ (dirs d R).getD t 0 := new_low fits fun t ht => by
    have a2 := dirs_gt (l.take k) 0 t ht
    rw [ltk] at a2
    omega
  have more : B.o + (dirs 0 (l.take k)).length < B.n := by rw [dirs_length]; omega
  obtain ⟨s, A, j⟩ := S.joined_free fits hd more st cl strict lastD low (by rw [hS]; exact Board.turned_tips h.tips)
  exact ⟨S, Q, ds, hS, st, cl, s, A, j⟩

theorem Board.join_fitsR {B : Board} {l : List ℕ} {r T N : ℕ} (h : B.Room l r T N) {k m i y kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (k1 : 1 ≤ k) (kl : k < l.length) (hm : m ≤ B.o - B.a)
    (p : Plan ⟨false, l.take k, 0⟩ B.back m T N i y kd P d R)
    (cheap' : (R.sum : ℤ) + (l.drop k).sum + 5 ≤ advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) :
    ∃ v, v < (dirs d R).length ∧
      ((∃ A, B.a ≤ A + 1 ∧ A + 1 ≤ B.o ∧ B.turned.p (A + 1) = node P (dirs d R) v ∧
          (node P (dirs d R) (v + 1) ≠ B.turned.p (A + 1 + 1) → B.turned.D (A + 1) < (dirs d R).getD v 0 ∧ (dirs d R).getD v 0 ≤ B.turned.D A + 2)) ∨
        (v = 0 ∧ ∃ A, B.a ≤ A + 1 ∧ A + 1 ≤ B.o ∧ P = B.turned.p (A + 1) + u d ∧ (P ≠ B.turned.p (A + 1 + 1) → B.turned.D (A + 1) < d ∧ d ≤ B.turned.D A + 2))) ∧
      Fits true (dirs 0 l) (node P (dirs d R) v) ((dirs d R).drop v ++ dirs (-k) (l.drop k)) := by
  obtain ⟨S, Q, ds, hS, st, -, s, A, ⟨j1, j2, j3, j4, j5, j6, j7, j8⟩, j9⟩ := Board.joinR h k1 kl hm p cheap'
  have hl := h.rays
  have hL := h.lengths
  have on := B.o_lt
  have fits : Fits false (dirs 0 (l.take k)) P (dirs d R) := p.fits
  have hN := fits.posN
  have hF := fits.posF
  have ltk : (l.take k).length = k := by rw [List.length_take]; omega
  have app : dirs 0 (l.take k) ++ dirs (-k) (l.drop k) = dirs 0 l := by
    have := dirs_append (l.take k) (l.drop k) 0
    rwa [List.take_append_drop, ltk, zero_sub, eq_comm] at this
  have num := hl.1
  have lA : (dirs 0 (l.take k)).length + (dirs (-k) (l.drop k)).length = (dirs 0 l).length := by rw [← app, List.length_append]
  have hX : 0 < (dirs (-k) (l.drop k)).length := by
    have pos := lengths_pos hL
    obtain ⟨x, z, hz⟩ := List.exists_cons_of_ne_nil (show l.drop k ≠ [] by rw [← List.length_pos_iff, List.length_drop]; omega)
    have := pos.2 x (List.mem_of_mem_drop (i := k) (by rw [hz]; simp))
    rw [dirs_length, hz, List.sum_cons]; omega
  have S₀ := Board.setting hl (List.prefix_refl (dirs 0 l)) (by omega)
  have kn : ∀ t, t < (dirs 0 l).length → (dirs 0 l).getD t 0 = B.turned.D (B.o + t) := fun t ht => ((Board.setting hl (List.prefix_refl (dirs 0 l)) (by omega)).known t ht).symm
  have nF : ∀ t, t ≤ (dirs 0 l).length → node (0, 0) (dirs 0 l) t = B.turned.p (B.o + t) := fun t ht => (Board.plan_node hl ht).symm
  have rt := (Board.setting hl (List.prefix_refl (dirs 0 l)) (by omega)).rightF
  have rt : ∀ j, B.o ≤ j → j + 1 < B.n → B.turned.D (j + 1) = B.turned.D j ∨ B.turned.D (j + 1) = B.turned.D j - 1 := rt
  have tps := Board.turned_tips h.tips
  have tgt : ∀ j, j < B.n → advance B.gt (B.turned.p j) < advance B.gt (B.turned.p B.n) := fun j hj => by
    rw [Board.turned_adv, Board.turned_adv]; have := B.target j hj; omega
  rw [hS] at j4 j5 j6 j7 j8 j9
  -- the numbers in `ds` and in `dirs d R`
  obtain ⟨c, v, vN, sv, len, nn, dd, start⟩ : ∃ c v, v < (dirs d R).length ∧ s ≤ v + c ∧ ds.length = (dirs d R).length + c ∧ (∀ t, node Q ds (t + c) = node P (dirs d R) t) ∧
      (∀ t, ds.getD (t + c) 0 = (dirs d R).getD t 0) ∧ (s = v + c ∨ (v = 0 ∧ s = 0 ∧ c = 1 ∧ P = Q + u d ∧ ds.getD 0 0 = d)) := by
    rcases st with ⟨rfl, rfl, -⟩ | ⟨q1, rfl, -, -⟩
    · exact ⟨0, s, j1, le_rfl, rfl, fun t => rfl, fun t => rfl, Or.inl rfl⟩
    · have nn : ∀ t, node Q (d :: dirs d R) (t + 1) = node P (dirs d R) t := fun t => by rw [q1]; rfl
      rcases Nat.eq_zero_or_pos s with s0 | s0
      · exact ⟨1, 0, hN, by omega, rfl, nn, fun t => rfl, Or.inr ⟨rfl, s0, rfl, q1, rfl⟩⟩
      · exact ⟨1, s - 1, by rw [List.length_cons] at j1; omega, by omega, rfl, nn, fun t => rfl, Or.inl (by omega)⟩
  have low : ∀ t, t < (dirs d R).length → -(k : ℤ) < (dirs d R).getD t 0 := by
    have anti : ∀ m t, t + m < (dirs d R).length → (dirs d R).getD (t + m) 0 ≤ (dirs d R).getD t 0 := by
      intro m
      induction m with
      | zero => intro t _; exact le_rfl
      | succ m ih =>
        intro t ht
        have a1 := ih t (by omega)
        have a2 := fits.rightN (t + m) (by omega)
        rw [show t + (m + 1) = t + m + 1 by omega]; omega
    intro t ht
    have a1 := anti ((dirs d R).length - 1 - t) t (by omega)
    rw [show t + ((dirs d R).length - 1 - t) = (dirs d R).length - 1 by omega, fits.same] at a1
    have a2 := dirs_gt (l.take k) 0 ((dirs 0 (l.take k)).length - 1) (by omega)
    rw [ltk] at a2
    omega
  refine ⟨v, vN, ?_, ?_⟩
  · rcases start with e | ⟨e1, e2, e3, e4, e5⟩
    · left
      refine ⟨A, j2, j3, by rw [j4, e, nn], fun hne => ?_⟩
      rw [e, show v + c + 1 = v + 1 + c by omega, nn, dd] at j6
      exact j6 hne
    · right
      rw [e2] at j4 j6
      rw [node_zero] at j4
      refine ⟨e1, A, j2, j3, by rw [j4]; exact e4, fun hne => ?_⟩
      have n1 := nn 0
      rw [e3, node_zero] at n1
      rw [n1, e5] at j6
      exact j6 hne
  · have key := fits_rest (X := dirs (-k) (l.drop k)) (g := B.gt) fits vN hX
    rw [app] at key
    refine key (fun t ht => ?_) ?_ (fun s' t hs ht => ?_) (fun s' t hs ht => ?_) (fun s' t h1 h2 => ?_) (fun s' h1 h2 t h3 => ?_) (fun s' t h1 h2 h3 h4 => ?_) (fun t h1 h2 h3 s' h4 h5 => ?_)
      (fun s' h1 h2 h3 t h4 h5 => ?_) (fun s' h1 h2 => ?_) (fun t ht => ?_)
    · rw [kn _ ht, kn t (by omega)]; exact rt (B.o + t) (by omega) (by omega)
    · rw [kn _ (by omega)]
      change B.Γ.D _ - B.Γ.D B.o = B.g - B.Γ.D B.o
      rw [B.last _ (by omega)]
    · have a1 := low s' hs
      have a2 := dirs_le (l.drop k) (-k) t ht
      omega
    · have a1 := dirs_gt (l.take k) 0 s' hs
      have a2 := dirs_le (l.drop k) (-k) t ht
      rw [ltk] at a1; omega
    · rw [nF _ (by omega), nF _ h2]; exact B.turned.simple _ _ (by omega) (by omega)
    · rw [kn _ h1, kn s' (by omega)] at h2
      rw [nF t h3, nF _ (by omega), kn s' (by omega)]
      exact tps (B.o + s') (by omega) (by omega) h2 _ (by omega)
    · rw [nF t h4, ← nn s']
      intro z
      rcases Nat.eq_or_lt_of_le (show s ≤ s' + c by omega) with e | e
      · rw [← e, ← j4] at z; exact B.turned.simple (A + 1) (B.o + t) (by omega) (by omega) z
      · have := j5 (s' + c) e (by omega) (B.o + t) (by omega) z; omega
    · rw [kn _ h2, kn t (by omega)] at h3
      rw [nF _ (by omega), kn t (by omega), ← nn s']
      rcases Nat.eq_or_lt_of_le (show s ≤ s' + c by omega) with e | e
      · rw [← e, ← j4]; exact tps (B.o + t) (by omega) (by omega) h3 _ (by omega)
      · exact j7 (B.o + t) (by omega) (by omega) h3 (s' + c) e (by omega)
    · rw [nF t h5, ← nn (s' + 1), ← dd s', show s' + 1 + c = s' + c + 1 by omega]
      exact j8 (s' + c) (by omega) (by omega) (by rw [show s' + c + 1 = s' + 1 + c by omega, dd, dd]; exact h3) (B.o + t) (by omega) (by omega)
    · rw [nF _ le_rfl, ← nn s', show B.o + (dirs 0 l).length = B.n by omega]; exact j9 (s' + c) (by omega) (by omega)
    · rw [nF _ le_rfl, nF t (by omega), show B.o + (dirs 0 l).length = B.n by omega]; exact tgt _ (by omega)

theorem Board.join_aliveR {B : Board} {l : List ℕ} {r T N : ℕ} (h : B.Room l r T N) {k m i y kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (hi : i < 6)
    (p : Plan ⟨false, l.take k, 0⟩ B.back m T N i y kd P d R)
    (us : ∀ q ∈ (nodes (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k))).tail ++ tips (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k) ++ [-(l.length : ℤ)]),
      ¬ DeadW B.back (B.o - B.a) r (l.headD 0) i q) {v t : ℕ} (hv : v < (dirs d R).length) (h1 : 1 ≤ t) (h2 : t ≤ ((dirs d R).drop v ++ dirs (-k) (l.drop k)).length) :
    ¬ DeadW B.back (B.o - B.a) r (l.headD 0) i (node (node P (dirs d R) v) ((dirs d R).drop v ++ dirs (-k) (l.drop k)) t) := by
  have ld : ((dirs d R).drop v).length = (dirs d R).length - v := List.length_drop
  rw [List.length_append] at h2
  rcases le_or_gt t ((dirs d R).length - v) with c | c
  · rw [node_append_left _ _ _ _ (by omega), node_drop _ _ hv.le]
    intro z
    have a1 := p.alive.1 _ (List.mem_append_left _ (tail_mem (P := P) (ds := dirs d R) (t := v + t) (by omega) (by omega)))
    rw [deadW_dead h.cls h.far hi z] at a1
    simp at a1
  · obtain ⟨t', rfl⟩ : ∃ t', t = ((dirs d R).drop v).length + t' := ⟨t - ((dirs d R).drop v).length, by omega⟩
    have fits : Fits false (dirs 0 (l.take k)) P (dirs d R) := p.fits
    rw [node_append_right, node_drop _ _ hv.le, show v + ((dirs d R).drop v).length = (dirs d R).length by omega, fits.arrive rfl, ← lastNode_eq]
    exact us _ (List.mem_append_left _ (tail_mem (by omega) (by omega)))

end KagomeFront
