/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WallTri

/-! # The loop of a chord and the nodes outside of it -/

namespace KagomeFront

open Win Finset

/-- the loop of a chord -/
def ringP {n : ℕ} (P : Walk n) (m l i : ℕ) : ℤ × ℤ := if m + i ≤ l then P.p (m + i) else P.p m

theorem nb_rev {v w : ℤ × ℤ} (h : Nb v w) : Nb w v := by
  obtain ⟨d, rfl⟩ := h
  refine ⟨d + 3, ?_⟩
  have a1 := ux_add_three d
  have a2 := uy_add_three d
  refine Prod.ext ?_ ?_
  · change v.1 = v.1 + ux d + ux (d + 3); omega
  · change v.2 = v.2 + uy d + uy (d + 3); omega

theorem adv_opp (g x y : ℤ) : adv (g + 3) x y = -adv g x y := by
  unfold adv; split_ifs <;> omega

section ring

variable {n : ℕ} {P : Walk n} {m l : ℕ} {e : ℤ}

theorem ringP_in {i : ℕ} (h : m + i ≤ l) : ringP P m l i = P.p (m + i) := if_pos h

theorem ringP_end {i : ℕ} (h : l < m + i) : ringP P m l i = P.p m := if_neg (by omega)

theorem ring_st (ml : m < l) (ln : l ≤ n) (he : P.p l = P.p m + u e) : ∀ i, i < l - m + 1 → Nb (ringP P m l i) (ringP P m l (i + 1)) := by
  intro i hi
  rcases Nat.lt_or_ge (m + i) l with c | c
  · rw [ringP_in (by omega), ringP_in (by omega)]
    exact ⟨P.D (m + i), P.step (m + i) (by omega)⟩
  · obtain rfl : i = l - m := by omega
    rw [ringP_in (by omega), ringP_end (by omega), show m + (l - m) = l by omega]
    exact nb_rev ⟨e, he⟩

theorem ring_cl (ml : m < l) : ringP P m l (l - m + 1) = ringP P m l 0 := by
  rw [ringP_end (by omega), ringP_in (by omega)]; rfl

theorem ring_ne {k : ℕ} (ml : m ≤ l) (ln : l ≤ n) (kn : k ≤ n) (h : k < m ∨ l < k) (i : ℕ) : ringP P m l i ≠ P.p k := by
  intro q
  rcases Nat.lt_or_ge l (m + i) with c | c
  · rw [ringP_end c] at q
    rcases h with h | h
    · exact P.simple k m h (by omega) q.symm
    · exact P.simple m k (by omega) kn q
  · rw [ringP_in c] at q
    rcases h with h | h
    · exact P.simple k (m + i) (by omega) (by omega) q.symm
    · exact P.simple (m + i) k (by omega) kn q

theorem wind_later (ml : m < l) (ln : l < n) (he : P.p l = P.p m + u e) {g : ℤ} (tg : ∀ i, i < n → advance g (P.p i) < advance g (P.p n)) {k : ℕ} (lk : l < k) (kn : k ≤ n) :
    wind (P.p k) (ringP P m l) (l - m + 1) = 0 := by
  have st := ring_st ml ln.le he
  have cl := ring_cl (P := P) ml
  have a : ∀ i, i ≤ l - m + 1 → advance g (ringP P m l i) < advance g (P.p n) := fun i _ => by
    rcases Nat.lt_or_ge l (m + i) with c | c
    · rw [ringP_end c]; exact tg m (by omega)
    · rw [ringP_in c]; exact tg _ (by omega)
  have w : wind (P.p (k + 0)) (ringP P m l) (l - m + 1) = wind (P.p (k + (n - k))) (ringP P m l) (l - m + 1) :=
    wind_path st cl (r := fun i => P.p (k + i)) (k := n - k) (fun i hi => ⟨P.D (k + i), P.step (k + i) (by omega)⟩) (fun i hi i' _ => ring_ne ml.le ln.le (by omega) (.inr (by omega)) i')
  rw [show k + (n - k) = n by omega] at w
  exact w.trans (wind_far st cl a)

theorem wind_earlier (ml : m < l) (ln : l ≤ n) (he : P.p l = P.p m + u e) {g : ℤ} (dp : ∀ i, m ≤ i → i ≤ l → advance g (P.p 0) < advance g (P.p i)) {k : ℕ} (km : k < m) :
    wind (P.p k) (ringP P m l) (l - m + 1) = 0 := by
  have st := ring_st ml ln he
  have cl := ring_cl (P := P) ml
  have a : ∀ i, i ≤ l - m + 1 → advance (g + 3) (ringP P m l i) < advance (g + 3) (P.p 0) := fun i _ => by
    unfold advance
    rw [adv_opp, adv_opp]
    rcases Nat.lt_or_ge l (m + i) with c | c
    · rw [ringP_end c]; exact neg_lt_neg (dp m le_rfl ml.le)
    · rw [ringP_in c]; exact neg_lt_neg (dp _ (by omega) c)
  have w : wind (P.p (k - 0)) (ringP P m l) (l - m + 1) = wind (P.p (k - k)) (ringP P m l) (l - m + 1) :=
    wind_path st cl (r := fun i => P.p (k - i)) (k := k) (fun i hi => by
      obtain ⟨j, hj⟩ : ∃ j, k - i = j + 1 := ⟨k - i - 1, by omega⟩
      change Nb (P.p (k - i)) (P.p (k - (i + 1)))
      rw [hj, show k - (i + 1) = j by omega]
      exact nb_rev ⟨P.D j, P.step j (by omega)⟩) (fun i hi i' _ => ring_ne ml.le ln (by omega) (.inl (by omega)) i')
  rw [Nat.sub_self] at w
  exact w.trans (wind_far st cl a)

end ring

end KagomeFront
