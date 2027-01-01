/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Use

/-! # Lemma 8.3 (channel), the geometric part

The ray number `a` of `F` (direction `e = -a`) has `l` edges and ends at `c`; one edge of the next ray is known.  The new plan starts at a node at the height `b` over the long ray, runs parallel to
it for `m` edges, turns right and arrives at `c` along the line of the next ray; if `m = 0` it starts on this line.  It passes the test for all lengths, so `joining_plan` holds for every chain. -/

namespace KagomeFront

/-- first node of the plan: `b` steps back from `c` on the line of the next ray, then `m` steps back parallel to the long ray -/
def channelStart (c : ℤ × ℤ) (e : ℤ) (m b : ℕ) : ℤ × ℤ :=
  (c.1 - (b : ℤ) * ux (e - 1) - (m : ℤ) * ux e, c.2 - (b : ℤ) * uy (e - 1) - (m : ℤ) * uy e)

def channelRays (m b : ℕ) : List ℕ := if m = 0 then [b + 1] else [m, b + 1]
def channelDir (e : ℤ) (m : ℕ) : ℤ := if m = 0 then e - 1 else e

theorem adv_below (e : ℤ) : adv (e + 2) (ux (e - 1)) (uy (e - 1)) = -1 := by
  unfold adv; rcases u_cases (e - 1) with k | k | k | k | k | k <;> split_ifs <;> omega

theorem advance_start (g : ℤ) (c : ℤ × ℤ) (e : ℤ) (m b : ℕ) :
    advance g (channelStart c e m b) = advance g c - b * adv g (ux (e - 1)) (uy (e - 1)) - m * adv g (ux e) (uy e) := by
  unfold channelStart advance
  rw [adv_sub, adv_sub, adv_mul, adv_mul]

theorem start_add (c : ℤ × ℤ) (e : ℤ) (m b : ℕ) : channelStart c e m b + ku m e + ku b (e - 1) = c := by
  apply Prod.ext
  · change c.1 - (b : ℤ) * ux (e - 1) - (m : ℤ) * ux e + (m : ℤ) * ux e + (b : ℤ) * ux (e - 1) = c.1; ring
  · change c.2 - (b : ℤ) * uy (e - 1) - (m : ℤ) * uy e + (m : ℤ) * uy e + (b : ℤ) * uy (e - 1) = c.2; ring

theorem rayStart_append : ∀ (l r : List ℕ) (P : ℤ × ℤ) (d : ℤ) (j : ℕ), rayStart P d (l ++ r) (l.length + j) = rayStart (rayStart P d l l.length) (d - l.length) r j
  | [], r, P, d, j => by simp
  | x :: l, r, P, d, j => by
    have := rayStart_append l r (P + ku x d) (d - 1) j
    rw [List.length_cons, show l.length + 1 + j = l.length + j + 1 by omega]
    simp only [List.cons_append, rayStart]
    rw [this]; congr 1; push_cast; ring

theorem channel_fits (pre : List ℕ) (l m b : ℕ) (hp : ∀ x ∈ pre, 1 ≤ x) (hl : 1 ≤ l) :
    Fits false (dirs 0 (pre ++ [l, 1])) (channelStart (rayStart (0, 0) 0 (pre ++ [l, 1]) (pre.length + 1)) (-(pre.length : ℤ)) m b)
      (dirs (channelDir (-(pre.length : ℤ)) m) (channelRays m b)) := by
  generalize he : -(pre.length : ℤ) = e
  have r1 := rayStart_append pre [l, 1] (0, 0) 0 0
  have r2 := rayStart_append pre [l, 1] (0, 0) 0 1
  have r3 := rayStart_append pre [l, 1] (0, 0) 0 2
  rw [show (0 : ℤ) - pre.length = e by omega] at r1 r2 r3
  simp only [rayStart, rayStart_zero] at r1 r2 r3
  rw [add_zero] at r1
  generalize hc : rayStart (0, 0) 0 (pre ++ [l, 1]) (pre.length + 1) = c at *
  generalize rayStart (0, 0) 0 pre pre.length = s0 at *
  have len : (pre ++ [l, 1]).length = pre.length + 2 := by simp
  have posF : ∀ x ∈ pre ++ [l, 1], 1 ≤ x := by
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact hp x h
    · simp at h; omega
  have posN : ∀ x ∈ channelRays m b, 1 ≤ x := by
    intro x hx; unfold channelRays at hx; split_ifs at hx <;> simp at hx <;> omega
  have hF : 1 ≤ (pre ++ [l, 1]).headD 0 := by cases pre with | nil => simpa using hl | cons x r => simpa using hp x (by simp)
  have hN : 1 ≤ (channelRays m b).headD 0 := by unfold channelRays; split_ifs <;> simp; omega
  have nN : channelRays m b ≠ [] := by unfold channelRays; split_ifs <;> simp
  have v3 : ∀ e : ℤ, adv (e + 2) (ux e) (uy e) = 0 := fun e => (adv_values e).2.2.1
  have v2 := (adv_values e).2.1
  have v1 := (adv_values e).1
  -- the rays of `N`: number, direction, start
  have rays : ∀ j, j < (channelRays m b).length → (channelDir e m - j = e ∧ rayStart (channelStart c e m b) (channelDir e m) (channelRays m b) j = channelStart c e m b ∧ 1 ≤ m) ∨
      (channelDir e m - j = e - 1 ∧ rayStart (channelStart c e m b) (channelDir e m) (channelRays m b) j = channelStart c e m b + ku m e ∧ j + 1 = (channelRays m b).length) := by
    intro j hj
    unfold channelRays channelDir at *
    by_cases h0 : m = 0
    · subst h0
      have hj' : j = 0 := by simpa using hj
      subst hj'
      right; exact ⟨by simp, by rw [rayStart_zero, ku_zero], by simp⟩
    · rw [ite_eq_right h0] at hj ⊢
      rw [ite_eq_right h0]
      match j, hj with
      | 0, _ => left; simp; omega
      | 1, _ => right; refine ⟨by push_cast; ring, by simp [rayStart], by simp⟩
  have endN : rayStart (channelStart c e m b) (channelDir e m) (channelRays m b) (channelRays m b).length = c + ku 1 (e - 1) := by
    have k : channelStart c e m b + ku m e + ku (b + 1) (e - 1) = c + ku 1 (e - 1) := by
      rw [← ku_succ, start_add, ← ku_succ 0, ku_zero]
    unfold channelRays channelDir
    by_cases h0 : m = 0
    · subst h0; rw [ku_zero] at k; simpa [rayStart] using k
    · rw [ite_eq_right h0, ite_eq_right h0]; simpa [rayStart] using k
  have eF : node (0, 0) (dirs 0 (pre ++ [l, 1])) (dirs 0 (pre ++ [l, 1])).length = c + ku 1 (e - 1) := by
    rw [node_end, len, r3, r2]
  have eN := (node_end (channelRays m b) (channelStart c e m b) (channelDir e m)).trans endN
  have lF := dirs_last (pre ++ [l, 1]) 0 (by simp) posF
  have lN := dirs_last (channelRays m b) (channelDir e m) nN posN
  have cnt : channelDir e m + 1 - (channelRays m b).length = e - 1 := by unfold channelRays channelDir; split_ifs <;> simp <;> omega
  -- a number that grows by one on every edge of `N`: steps along the long ray plus steps on the next line, doubled where needed
  have mono : ∀ t, t < (dirs (channelDir e m) (channelRays m b)).length →
      advance e (node (channelStart c e m b) (dirs (channelDir e m) (channelRays m b)) (t + 1)) =
        advance e (node (channelStart c e m b) (dirs (channelDir e m) (channelRays m b)) t) + 1 := by
    intro t ht
    obtain ⟨j, k, l', a1, -, a3, -⟩ := ray_index (channelRays m b) (channelStart c e m b) (channelDir e m) t ht
    rw [node_succ _ _ _ ht, advance_add, a3]
    change _ + adv e (ux _) (uy _) = _
    have w : adv e (ux (e - 1)) (uy (e - 1)) = 1 := by
      unfold adv; rcases u_cases (e - 1) with k | k | k | k | k | k <;> split_ifs <;> omega
    rcases rays j a1 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · rw [(adv_values e).2.2.2.1]
    · rw [w]
  have mono' : ∀ k t, t + k ≤ (dirs (channelDir e m) (channelRays m b)).length →
      advance e (node (channelStart c e m b) (dirs (channelDir e m) (channelRays m b)) (t + k)) =
        advance e (node (channelStart c e m b) (dirs (channelDir e m) (channelRays m b)) t) + k := by
    intro k
    induction k with
    | zero => intro t _; simp
    | succ k ih => intro t ht; rw [show t + (k + 1) = t + k + 1 by omega, mono _ (by omega), ih t (by omega)]; push_cast; ring
  refine ⟨(head_dirs hF 0).1, (head_dirs hN _).1, dirs_right _ 0 posF, dirs_right _ _ posN, ?_, ?_, fun _ => by rw [eN, eF], fun h => (by cases h), ?_, ?_, ?_⟩
  · intro s t hst ht h
    have := mono' (t - s) s (by omega)
    rw [show s + (t - s) = t by omega, ← h] at this
    omega
  · rw [lF, lN, cnt, len]; push_cast; omega
  · intro s t hs ht hd
    obtain ⟨j, k, l', a1, -, a3, a4, -⟩ := ray_index (channelRays m b) (channelStart c e m b) (channelDir e m) s hs
    obtain ⟨i, k', l'', b1, -, b3, b4, -⟩ := ray_index (pre ++ [l, 1]) (0, 0) 0 t ht
    have eq : channelDir e m - (j : ℤ) = 0 - i := by rw [← a3, ← b3, hd]
    rw [b3, a4, b4, eq, advance_ku, advance_ku, v3]
    rcases rays j a1 with ⟨h, h', -⟩ | ⟨h, h', -⟩
    · have : i = pre.length := by omega
      subst this
      rw [h', show (0 : ℤ) - pre.length = e by omega, r1, advance_start, r2, advance_ku, v3, adv_below]
      omega
    · have : i = pre.length + 1 := by omega
      subst this
      have z := v3 (e - 1)
      have z2 := start_add c e m b
      rw [h', show (0 : ℤ) - ((pre.length + 1 : ℕ) : ℤ) = e - 1 by push_cast; omega, hc]
      have : advance (e - 1 + 2) c = advance (e - 1 + 2) (channelStart c e m b + ku m e) := by
        conv_lhs => rw [← z2]
        rw [advance_ku, z]; ring
      omega
  · intro s t hs ht hd
    exfalso
    obtain ⟨j, k, l', a1, -, a3, -⟩ := ray_index (channelRays m b) (channelStart c e m b) (channelDir e m) s hs
    rw [(head_dirs hF 0).2, a3] at hd
    rcases rays j a1 with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  · intro s hs hcor t ht heq
    obtain ⟨j, k, l', a1, a2, a3, a4, a5, a6, a7⟩ := ray_index (channelRays m b) (channelStart c e m b) (channelDir e m) s (by omega)
    have hk : k + 1 = l' := by
      by_contra h
      have := a6 (by omega)
      omega
    have hj := a7 hk hs
    rcases rays j a1 with ⟨h, h', -⟩ | ⟨-, -, h⟩
    · -- the tip is one step farther in the direction `e`: beyond the line of the next ray
      have e2 : node (channelStart c e m b) (dirs (channelDir e m) (channelRays m b)) (s + 1) = channelStart c e m b + ku m e := by
        rw [node_succ _ _ _ (by omega), a3, a4, ku_succ, hk, ← a5]
        rcases rays (j + 1) hj with ⟨h2, -⟩ | ⟨-, h2, -⟩
        · push_cast at h2; omega
        · exact h2
      have big : advance (e + 1) (node (channelStart c e m b) (dirs (channelDir e m) (channelRays m b)) t) < advance (e + 1) c + 1 := by
        refine below (fun i hi => ?_) t ht
        have up : advance (e + 1) (channelStart c e m b) = advance (e + 1) c - m := by rw [advance_start, v1, v2]; omega
        rcases Nat.lt_or_ge i (channelRays m b).length with h3 | h3
        · rcases rays i h3 with ⟨-, h4, -⟩ | ⟨-, h4, -⟩
          · rw [h4, up]; omega
          · rw [h4, advance_ku, up, v1]; omega
        · rw [show i = (channelRays m b).length by omega, endN, advance_ku, v2]; omega
      rw [heq, e2, a3, h, advance_add, advance_ku, v1, advance_start, v1, v2] at big
      change _ + adv (e + 1) (ux e) (uy e) < _ at big
      rw [v1] at big
      omega
    · omega

end KagomeFront
