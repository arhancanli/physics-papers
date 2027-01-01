/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RestAround

/-! # Lemma R for edges

`rest_edge`: if one end of an edge (or overshoot) of the old plan behind its first or second corner is dead, both ends lie in the same half-plane behind the older line, or both on `y ≥ 2` with the roof cut, or both
on `x + y = 4` with the fence cut.  Reason: the proof of `rest_point` speaks about the line of the ray only. -/

namespace KagomeFront

open Pic

/-- both nodes in the same one of the two half-planes behind the older line at the corner `(-m, 0)` -/
def Same (a m : ℤ) (q q' : ℤ × ℤ) : Prop := if a = -1 then (q.1 + q.2 ≤ -1 - m ∧ q'.1 + q'.2 ≤ -1 - m) ∨ (q.1 ≤ -2 - m ∧ q'.1 ≤ -2 - m)
  else (q.1 ≤ -1 - m ∧ q'.1 ≤ -1 - m) ∨ (q.1 + q.2 ≤ -2 - m ∧ q'.1 + q'.2 ≤ -2 - m)

theorem Same.symm {a m : ℤ} {q q' : ℤ × ℤ} (h : Same a m q q') : Same a m q' q := by
  unfold Same at h ⊢
  split_ifs at h ⊢ <;> exact h.imp And.symm And.symm

namespace Walk

namespace Around

variable {n : ℕ} {w : Walk n} {g : ℤ} {a s o K : ℕ}

/-- **Lemma R**, the line of a ray: `q` is dead, `q'` any other node of the same line -/
theorem rest_line (A : w.Around g a s o K) {h : ℕ} (h1 : o + K ≤ h) (hn : h < n) (hk : w.D h ≤ -2 ∨ 6 ≤ K) {t t' : ℕ} (t1 : h = o + K + 2 → w.D h = -2 → 1 ≤ t) {i : ℕ} (hi : i < 6) (hK : i / 3 ≤ K)
    {q q' : ℤ × ℤ} (hq : q = w.p h + ku t (w.D h)) (hq' : q' = w.p h + ku t' (w.D h)) (dq : dead 3 i q = true) :
    Same (w.D (s - 1)) ((o : ℤ) - s + (i / 3 : ℕ)) (q.1 - (i / 3 : ℕ), q.2) (q'.1 - (i / 3 : ℕ), q'.2) ∨
      (2 ≤ q.2 ∧ 2 ≤ q'.2 ∧ ∀ x : ℤ, (s : ℤ) - o ≤ x → x ≤ K + 1 → -3 ≤ x → x ≤ 3 → w.Arch a s x) ∨ (i / 3 = K ∧ q.1 + q.2 = 4 ∧ q'.1 + q'.2 = 4 ∧ w.Fen a s) := by
  have T := A.tail
  have hs := A.so
  have hK1 := A.K1
  have ha := A.a_lt
  have d0 := A.dir0
  have p0 := pt.1 (A.pos (j := s) le_rfl (by omega))
  have pK := pt.1 (A.pos (j := o + K) (by omega) le_rfl)
  push_cast at pK
  have p2 := pt.1 A.next2
  have ql := (adv_ku_self (w.D h) (w.p h) t).2
  rw [← hq] at ql
  have ql' := (adv_ku_self (w.D h) (w.p h) t').2
  rw [← hq'] at ql'
  obtain ⟨i1, q1, q2, q3, q4, q5, q6⟩ := dead_near hi dq
  generalize hE : i / 3 = E at *
  have dl := T.mono (i := o + K) (j := h) (by omega) h1 hn
  rw [A.turn1] at dl
  by_cases dh : w.D h = -1
  · exfalso
    have o1 := T.right_side (i := o + K) (k := h) (by omega) h1 hn
    rw [adv_at1 (by omega), adv_at1 (by omega)] at o1
    rw [adv_at1 (by omega), adv_at1 (by omega)] at ql
    omega
  obtain ⟨s1, s2⟩ := A.second h1 hn (by omega)
  have six : w.D h % 6 = 0 ∨ w.D h % 6 = 1 ∨ w.D h % 6 = 2 ∨ w.D h % 6 = 3 ∨ w.D h % 6 = 4 ∨ w.D h % 6 = 5 := by omega
  obtain ⟨f, e, f1, f2, e1, e2, f3, e3, e4, ca, cb, cc⟩ := T.ray (k := h) (by omega) hn (by omega)
  have os := T.out (i := s) (k := h) le_rfl (by omega) hn (by omega)
  have es1 := w.step_fst (i := s - 1) (by omega)
  have es2 := w.step_snd (i := s - 1) (by omega)
  rw [show s - 1 + 1 = s by omega] at es1 es2
  rcases six with c | c | c | c | c | c
  · -- directions -6, -12, ...
    have ca := ca s le_rfl f1 (by omega)
    have cb := cb (o + K) (by omega) (by omega) (by rw [A.turn1]; omega)
    rw [adv_at2 (by omega), adv_at2 (by omega)] at os ql ql' e4
    rw [adv_at3 (by omega), adv_at3 (by omega)] at ca
    rw [adv_at1 (by omega), adv_at1 (by omega)] at cb
    have y1 := A.six h1 hn (by omega) c
    right; left
    refine ⟨by omega, by omega, A.arch fun x x1 x2 => ?_⟩
    have far : (K : ℤ) + 3 ≤ (w.p e).1 + (w.p e).2 := by
      rcases e3 with ⟨n1, n2⟩ | ⟨n1, n2⟩
      · have : advance g (w.p (o + K + 2)) < advance g (w.p e) := by rw [n1]; exact T.high (o + K + 2) (by omega)
        rw [← n2, adv_at0 c, adv_at0 c] at this
        omega
      · exact A.seven (by omega) n1 (by omega) (by omega)
    obtain ⟨j, j1, j2, j3⟩ := cc (x, 2) (by rw [adv_at2 (by omega), adv_at2 (by omega)]; dsimp only; omega)
      (by rw [adv_at3 (by omega), adv_at3 (by omega)]; dsimp only; omega) (by rw [adv_at1 (by omega), adv_at1 (by omega)]; dsimp only; omega)
    exact ⟨j, by omega, by omega, j3⟩
  · -- directions -5, -11, ...
    left
    rw [adv_at3 (by omega), adv_at3 (by omega)] at os ql ql'
    unfold Same
    by_cases ty : w.D (s - 1) = -1
    · rw [if_pos ty]
      right
      dsimp only
      by_contra H
      have ca := ca s le_rfl f1 (by omega)
      have cb := cb s le_rfl (by omega) (by omega)
      rw [adv_at4 (by omega), adv_at4 (by omega)] at ca
      rw [adv_at2 (by omega), adv_at2 (by omega)] at cb
      obtain ⟨j, j1, j2, j3⟩ := cc ((s : ℤ) - o - 1, 1) (by rw [adv_at3 (by omega), adv_at3 (by omega)]; dsimp only; omega)
        (by rw [adv_at4 (by omega), adv_at4 (by omega)]; dsimp only; omega) (by rw [adv_at2 (by omega), adv_at2 (by omega)]; dsimp only; omega)
      rw [ty, show ux (-1) = 1 by decide] at es1
      rw [ty, show uy (-1) = -1 by decide] at es2
      exact w.simple (s - 1) j (by omega) (by omega) (by rw [j3]; exact pt.2 ⟨by omega, by omega⟩)
    · rw [if_neg ty]; left; dsimp only; omega
  · -- directions -4, -10, ...
    left
    rw [adv_at4 (by omega), adv_at4 (by omega)] at os ql ql'
    unfold Same
    by_cases ty : w.D (s - 1) = -1
    · rw [if_pos ty]; left; dsimp only; omega
    · rw [if_neg ty]
      right
      dsimp only
      by_contra H
      have f5 : o + K + 2 < f := by
        by_contra c'
        have := T.mono (i := f - 1) (j := o + K + 2) (by omega) (by omega) (by omega)
        omega
      have ca := ca (o + K + 2) (by omega) f5 (by omega)
      have cb := cb s le_rfl (by omega) (by omega)
      rw [adv_at5 (by omega), adv_at5 (by omega)] at ca
      rw [adv_at3 (by omega), adv_at3 (by omega)] at cb
      obtain ⟨j, j1, j2, j3⟩ := cc ((s : ℤ) - o, -1) (by rw [adv_at4 (by omega), adv_at4 (by omega)]; dsimp only; omega)
        (by rw [adv_at5 (by omega), adv_at5 (by omega)]; dsimp only; omega) (by rw [adv_at3 (by omega), adv_at3 (by omega)]; dsimp only; omega)
      rcases A.typ with t | t | t | ⟨t, far⟩
      · rw [t, show ux 1 = 0 by decide] at es1
        rw [t, show uy 1 = 1 by decide] at es2
        exact w.simple (s - 1) j (by omega) (by omega) (by rw [j3]; exact pt.2 ⟨by omega, by omega⟩)
      · exact ty t
      · exact A.older t j (by omega) (by omega) j3
      · omega
  · -- directions -3, -9, ...
    exfalso
    have o2 := T.out (i := o + K + 2) (k := h) (by omega) (by
      rcases Nat.eq_or_lt_of_le s1 with c' | c'
      · rw [c'] at s2; omega
      · exact c') hn (by omega)
    rw [adv_at5 (by omega), adv_at5 (by omega)] at o2 ql
    omega
  · -- directions -2, -8, ...
    exfalso
    by_cases d2 : w.D h = -2
    · have dn := A.down (h - (o + K)) (by omega) (by rw [show o + K + (h - (o + K)) = h by omega]; omega)
      rw [show o + K + (h - (o + K)) = h by omega] at dn
      have y2 := adv_ku 2 (w.D h) (w.p h) t
      rw [← hq, d2, show advance 2 (u (-2)) = -1 by decide, adv_at2 (by norm_num), adv_at2 (by norm_num)] at y2
      rcases Nat.eq_or_lt_of_le s1 with c' | c'
      · have := t1 c'.symm d2; omega
      · omega
    · have o2 := A.eight h1 hn (by omega) c
      rw [adv_at0 (by omega), adv_at0 (by omega)] at ql
      omega
  · -- directions -7, -13, ...
    have o2 := A.seven h1 hn (by omega) c
    rw [adv_at1 (by omega), adv_at1 (by omega)] at ql ql'
    have eK : E = K := by omega
    exact Or.inr (Or.inr ⟨eK, by omega, by omega, A.fence (by omega) h1 hn (by omega) c (by omega)⟩)

/-- **Lemma R for one edge**: the `(t + 1)`-st edge from the node `h` straight on.  The begin of the second ray behind the first corner must not be dead. -/
theorem rest_edge (A : w.Around g a s o K) {h : ℕ} (h1 : o + K ≤ h) (hn : h < n) (hk : w.D h ≤ -2 ∨ 6 ≤ K) {t i : ℕ} (hi : i < 6) (hK : i / 3 ≤ K)
    (c1 : t = 0 → h = o + K + 2 → w.D h = -2 → dead 3 i (w.p h) = false) {q q' : ℤ × ℤ} (hq : q = w.p h + ku t (w.D h)) (hq' : q' = w.p h + ku (t + 1) (w.D h))
    (dq : dead 3 i q = true ∨ dead 3 i q' = true) :
    Same (w.D (s - 1)) ((o : ℤ) - s + (i / 3 : ℕ)) (q.1 - (i / 3 : ℕ), q.2) (q'.1 - (i / 3 : ℕ), q'.2) ∨
      (2 ≤ q.2 ∧ 2 ≤ q'.2 ∧ ∀ x : ℤ, (s : ℤ) - o ≤ x → x ≤ K + 1 → -3 ≤ x → x ≤ 3 → w.Arch a s x) ∨ (i / 3 = K ∧ q.1 + q.2 = 4 ∧ q'.1 + q'.2 = 4 ∧ w.Fen a s) := by
  rcases dq with dq | dq
  · refine A.rest_line h1 hn hk (t := t) (t' := t + 1) (fun e1 e2 => ?_) hi hK hq hq' dq
    by_contra c
    have t0 : t = 0 := by omega
    have z := c1 t0 e1 e2
    rw [hq, t0, ku_nil, z] at dq
    exact absurd dq (by decide)
  · rcases A.rest_line h1 hn hk (t := t + 1) (t' := t) (fun _ _ => by omega) hi hK hq' hq dq with b | ⟨b1, b2, b3⟩ | ⟨b0, b1, b2, b3⟩
    · exact Or.inl b.symm
    · exact Or.inr (Or.inl ⟨b2, b1, b3⟩)
    · exact Or.inr (Or.inr ⟨b0, b2, b1, b3⟩)

end Around

end Walk

end KagomeFront
