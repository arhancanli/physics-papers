/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.UnitNeeds
import KagomeFront.LineB.Won

/-! # The real process gives `Done`

  **`unit_state_coinD`**: the coins of the table, and the completed unit is `Board.Done`.  **`unit_T`**: the field `unit` of `Holes` for the relation `TrT`; so `TrT` is met by the real process
and `UnitNeeds` is all that is left of `UnitIn`. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Pic Cost
open Finset

variable {ℓ : Gen.Line}

namespace Board

variable {B : Board}

/-- `m` straight edges, `3 m` steps -/
theorem done_same {m q len : ℕ} {l : List ℕ} (hl : B.Rays ((m + q) :: l)) (hq : 1 ≤ q) (m1 : 1 ≤ m) (m2 : m ≤ 2) (h : B.o + m < B.n) (e : len = 3 * m) : B.Done len m := by
  obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
  · exact Or.inl ⟨e, rfl, (rays_go hq h hl).2⟩
  · have a := (rays_go hq h hl).2
    have b := (rays_go (m := 1) (q := 1 + q) (by omega) (show B.o + 1 < B.n by omega) (by rw [show 1 + (1 + q) = 2 + q by omega]; exact hl)).2
    exact Or.inr (Or.inl ⟨e, rfl, b, a.trans b.symm⟩)

theorem Sound.successD {l : List ℕ} {T N : ℕ} (S : B.Sound l T N) (rm : 9 ≤ B.rr) : ∃ (m : ℕ) (h : B.o + m < B.n) (l' : List ℕ) (T' N' : ℕ), 1 ≤ m ∧ m ≤ 2 ∧ (B.go m h).Sound l' T' N' ∧
    Gen.oldCost ℓ ⟨true, l', 0⟩ T' N' + H ℓ.w (unitK ⟨true, l, 0⟩ N) T N (if Beg.lone ⟨true, l, 0⟩ then 4 else l.headD 0 - 1) = Gen.oldCost ℓ ⟨true, l, 0⟩ T N ∧ (N ≠ 0 → l.tail = [] → m = 2) ∧ B.Done (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length m := by
  obtain ⟨F, hl, h1, h2, K, od⟩ := S
  have N3 := K.small.2
  -- `m` edges of the same ray
  have same : ∀ (m q : ℕ) (r : List ℕ), l = (m + q) :: r → 1 ≤ q → 1 ≤ m → m ≤ 2 → (min (N + m) 3 = 1 → r ≠ [] → q % 2 = 1) → ∃ h : B.o + m < B.n, (B.go m h).Sound (q :: r) T (min (N + m) 3) := by
    rintro m q r rfl hq m1 m2 od'
    have h := go_lt rm m2
    obtain ⟨R, e⟩ := rays_go hq h hl
    refine ⟨h, F.go rm m2 h, R, fun x hx => ?_, h2, kind_go h (fun t ht => ?_) K, od'⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact hq
      · exact h1 x (List.mem_cons_of_mem _ hx)
    · have h' : B.o + t < B.n := by omega
      exact (rays_go (m := t) (q := m - t + q) (by omega) h' (by rw [show t + (m - t + q) = m + q by omega]; exact hl)).2
  rcases l with _ | ⟨L, _ | ⟨L', r⟩⟩
  · have a := hl.1
    rw [dirs_sum, List.sum_nil] at a
    have := B.o_lt; omega
  · -- the last and only ray
    have L8 : 9 ≤ L := by
      obtain ⟨z, z1, z2, -, z4, -⟩ := B.corner
      have := hl.1; rw [dirs_sum, List.sum_cons, List.sum_nil] at this; omega
    rcases Nat.eq_zero_or_pos N with rfl | n0
    · obtain ⟨q, rfl⟩ : ∃ q, L = 1 + q := ⟨L - 1, by omega⟩
      obtain ⟨h, S'⟩ := same 1 q [] rfl (by omega) le_rfl (by omega) (fun _ k => absurd rfl k)
      refine ⟨1, h, _, _, _, le_rfl, by omega, S', ?_, fun k => absurd rfl k, done_same hl (by omega) le_rfl (by omega) h (by rw [unit_one]; split_ifs <;> first | rfl | (exfalso; omega))⟩
      rw [old_oneG, old_oneG, unit_one, if_pos rfl, if_pos rfl, if_neg (by omega)]
      change ltail ℓ.w T q 1 + H ℓ.w 0 T 0 4 = H ℓ.w 0 T 0 4 + ltail ℓ.w T (1 + q - 1) 1
      rw [Nat.add_sub_cancel_left, Nat.add_comm]
    · obtain ⟨q, rfl⟩ : ∃ q, L = 2 + q := ⟨L - 2, by omega⟩
      obtain ⟨h, S'⟩ := same 2 q [] rfl (by omega) (by omega) le_rfl (fun _ k => absurd rfl k)
      refine ⟨2, h, _, _, _, by omega, le_rfl, S', ?_, fun _ _ => rfl, done_same hl (by omega) (by omega) le_rfl h (by rw [unit_one]; split_ifs <;> first | rfl | (exfalso; omega))⟩
      rw [old_oneG, old_oneG, unit_one, if_neg (show ¬ min (N + 2) 3 = 0 by omega), if_neg (show ¬ N = 0 by omega), if_neg (show ¬ N = 0 by omega), Nat.add_comm 2 q]
      change ltail ℓ.w T q (min (N + 2) 3) + H ℓ.w 2 T N 4 = H ℓ.w 2 T N 4 + ltail ℓ.w T q (N + 2)
      rw [ltail_n T q (min (N + 2) 3) (N + 2) (by omega) (by omega), Nat.add_comm]
  · have L1 := h1 L List.mem_cons_self
    have hd : (L :: L' :: r).headD 0 - 1 = L - 1 := rfl
    rw [old_moreG, unit_more, lone_more, hd]
    simp only [Bool.false_eq_true, if_false]
    by_cases one : L = 1
    · -- the ray is completed, with the overshoot
      subst one
      have h := go_lt rm (show 1 ≤ 2 by omega)
      have hq : 1 ≤ (L' :: r).headD 0 := h1 L' (by simp)
      obtain ⟨R, e⟩ := rays_next hq h hl
      refine ⟨1, h, L' :: r, 1, 0, le_rfl, by omega, ⟨F.go rm (by omega) h, R, fun x hx => h1 x (List.mem_cons_of_mem _ hx), fun x hx => h2 x (List.mem_of_mem_tail hx), kind_next h e, fun k => absurd k (by omega)⟩, ?_, fun _ k => absurd k (by simp), Or.inr (Or.inr ⟨(by split_ifs <;> first | rfl | (exfalso; omega)), rfl, by rw [e]; omega⟩)⟩
      rw [old_nextG, Nat.add_comm]
      congr 1
      rcases Nat.eq_zero_or_pos N with rfl | n0
      · simp [ray, tail]
      · rw [if_neg (show ¬ N = 0 by omega), if_neg (show ¬ N = 0 by omega)]; simp [tip, tail]
    · rcases Nat.mod_two_eq_zero_or_one L with ev | ev
      · obtain ⟨q, rfl⟩ : ∃ q, L = 1 + q := ⟨L - 1, by omega⟩
        obtain ⟨h, S'⟩ := same 1 q (L' :: r) rfl (by omega) le_rfl (by omega) (fun _ _ => by omega)
        refine ⟨1, h, _, _, _, le_rfl, by omega, S', ?_, fun _ k => absurd k (by simp), done_same hl (by omega) le_rfl (by omega) h (by split_ifs <;> first | rfl | (exfalso; omega))⟩
        have t1 : ∀ n, tip ℓ.w T n q = tail ℓ.w T (q + 1) n := fun n => by unfold tip; rw [if_neg (by omega)]
        rw [old_moreG, if_neg (show ¬ min (N + 1) 3 = 0 by omega), t1, if_neg (show ¬ (1 + q) % 2 = 1 by omega), if_neg (show ¬ (1 + q) % 2 = 1 by omega), Nat.add_comm 1 q]
        rcases Nat.eq_zero_or_pos N with rfl | n0
        · rw [if_pos rfl, if_pos rfl]
          unfold ray
          rw [if_pos (by omega)]
          change tail ℓ.w T (q + 1) 1 + _ + _ = _
          ring
        · have n1 : N ≠ 1 := fun k => by have := od k (by simp); simp at this; omega
          rw [if_neg (show ¬ N = 0 by omega), if_neg (show ¬ N = 0 by omega)]
          unfold tip
          rw [if_pos (by omega), tail_n T (q + 1) (min (N + 1) 3) (N + 1) (by omega) (by omega)]
          ring
      · obtain ⟨q, rfl⟩ : ∃ q, L = 2 + q := ⟨L - 2, by omega⟩
        obtain ⟨h, S'⟩ := same 2 q (L' :: r) rfl (by omega) (by omega) le_rfl (fun _ _ => by omega)
        refine ⟨2, h, _, _, _, by omega, le_rfl, S', ?_, fun _ k => absurd k (by simp), done_same hl (by omega) (by omega) le_rfl h (by split_ifs <;> first | rfl | (exfalso; omega))⟩
        have t1 : ∀ n, tip ℓ.w T n q = tail ℓ.w T (q + 1) n := fun n => by unfold tip; rw [if_neg (by omega)]
        rw [old_moreG, if_neg (show ¬ min (N + 2) 3 = 0 by omega), t1, if_pos ev, if_pos ev, Nat.add_comm 2 q]
        rcases Nat.eq_zero_or_pos N with rfl | n0
        · rw [if_pos rfl, if_pos rfl]
          unfold ray
          rw [if_neg (by omega)]
          change tail ℓ.w T (q + 1) 2 + _ + _ = H ℓ.w 1 T 0 (q + 2 - 1) + tail ℓ.w T (q + 1) 2 + _
          ring
        · rw [if_neg (show ¬ N = 0 by omega), if_neg (show ¬ N = 0 by omega)]
          unfold tip
          rw [if_neg (by omega)]
          change _ = H ℓ.w 2 T N (q + 1) + tail ℓ.w T (q + 1) (N + 2) + _
          rw [tail_n T (q + 1) (min (N + 2) 3) (N + 2) (by omega) (by omega)]
          change _ + _ + H ℓ.w 2 T N (q + 1) = _
          ring

end Board

theorem Board.fall_coinD {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} (Fl : ℓ.Full) (Nu : ℓ.Num) (hb : Gen.BeginningsK ℓ) (hL : LegalisesG ℓ Q) : ∃ J₀ J₁ : ℕ, ∀ (B : Board) (l : List ℕ) (T N : ℕ), B.Sound l T N → 9 ≤ B.rr → (∀ j, j < 34 → B.g - 1 ≤ B.Γ.D (B.o - 1 - j)) →
    ((Gen.oldCost ℓ ⟨true, l, 0⟩ T N + J₀ : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) →
    ∃ (p : Fin 7 → ℝ) (R : Fin 7 → B.Result), (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, p i = 0 ∨ 1 / 10 ^ 24 ≤ p i) ∧ (∀ i, (R i).fare (costG ℓ) ≤ Gen.oldCost ℓ ⟨true, l, 0⟩ T N + J₁) ∧
      ∑ i, p i * (((R i).fare (costG ℓ) : ℝ) - (Gen.oldCost ℓ ⟨true, l, 0⟩ T N : ℕ)) ≤ -800 ∧
      1 / 10 ^ 24 ≤ p 6 ∧ ∃ (m : ℕ) (h : B.o + m < B.n), 1 ≤ m ∧ m ≤ 2 ∧ (R 6).t = B.go m h ∧ B.Done (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length m ∧ (N ≠ 0 → l.tail = [] → m = 2) ∧
        (∀ i : Fin 7, p i = coin (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)) i) ∧ ∀ i : Fin 7, (i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length → Q B l N i (R i).t (R i).l := by
  obtain ⟨J, C, U⟩ := unit_whole_qG Fl hb hL
  refine ⟨J + 64 * ℓ.eta + C, C + ℓ.allow, fun B l T N S rm low cheap => ?_⟩
  obtain ⟨r, G⟩ := Board.Fine.goodG Fl (J := J + 64 * ℓ.eta) (by omega) S.fine rm S.rays S.pos S.pos' S.kind low (by push_cast at cheap ⊢; omega)
  obtain ⟨m, h, l', T', N', m1, m2, S', hc, two, dn⟩ := S.successD rm
  have even : ¬ (unitK ⟨true, l, 0⟩ N = 3 ∧ N = 1) := by
    rintro ⟨a, rfl⟩
    rcases l with _ | ⟨L, _ | ⟨L', q⟩⟩
    · have q := S.rays.1
      have on := B.o_lt
      rw [dirs_sum, List.sum_nil] at q
      omega
    · rw [Board.unit_one] at a; simp at a
    · have o := S.odd rfl (by simp)
      have o : L % 2 = 1 := o
      rw [Board.unit_more, if_neg (by omega), if_pos o] at a; omega
  have u := (U B l r T N S.fine rm (G.mono (by omega))).resolve_left even
  obtain ⟨cs, c1, c2, c4, c3⟩ := u
  obtain ⟨s1, s2, s3⟩ := probs_sumG Fl.toGood (unitK ⟨true, l, 0⟩ N)
  obtain ⟨n1, n2, n3⟩ := Nu (unitK ⟨true, l, 0⟩ N)
  have pl : (probs (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N))).length = (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length := length_probs _
  generalize hps : probs (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)) = ps at pl c1 c2 c3 c4 s1 s3 n3
  generalize hF : full (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)) = F at c3 s1 s2 n2
  generalize hZ : 10000 ^ (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length = Z at s1 n1 n2
  have Z0 : 0 < Z := by rw [← hZ]; positivity
  -- the boards
  let R₀ : B.Result := ⟨B.go m h, l', T', N', Or.inl (Board.go_ahead m1 m2 h), rfl, S'⟩
  have ex : ∀ i, ∃ R : B.Result, i < ps.length → R.fare (costG ℓ) ≤ cs.getD i 0 + ℓ.allow ∧ Q B l N i R.t R.l := fun i => by
    by_cases hi : i < ps.length
    · have b := c4 i hi
      obtain ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, a7⟩ := c2 i hi (by push_cast at cheap ⊢; omega)
      exact ⟨⟨t, l₁, T₁, N₁, Or.inr w, g, ⟨Ft, a1, a2, a3, a4, fun k => absurd k a5⟩⟩, fun _ => ⟨a6, a7⟩⟩
    · exact ⟨R₀, fun k => absurd k hi⟩
  choose Rf hR using ex
  have cost₀ : R₀.fare (costG ℓ) + H ℓ.w (unitK ⟨true, l, 0⟩ N) T N (if Beg.lone ⟨true, l, 0⟩ then 4 else l.headD 0 - 1) = Gen.oldCost ℓ ⟨true, l, 0⟩ T N := hc
  let p : ℕ → ℝ := fun i => if i = 6 then (F : ℝ) / Z else ((ps.getD i 0 : ℕ) : ℝ) / Z
  let R : ℕ → B.Result := fun i => if i < ps.length then Rf i else R₀
  have z : (0 : ℝ) < Z := by exact_mod_cast Z0
  have zb : (Z : ℝ) ≤ 10 ^ 24 := by exact_mod_cast n1
  have big : ∀ x : ℕ, 0 < x → 1 / 10 ^ 24 ≤ (x : ℝ) / Z := fun x hx => by
    have : (1 : ℝ) ≤ x := by exact_mod_cast hx
    exact div_le_div₀ (by linarith) this z zb
  have p6 : p 6 = (F : ℝ) / Z := if_pos rfl
  have pi : ∀ i, i < 6 → p i = ((ps.getD i 0 : ℕ) : ℝ) / Z := fun i hi => if_neg (by omega)
  have R6 : R 6 = R₀ := if_neg (by omega)
  have sm := sum_range_getD ps 6 n3
  refine ⟨fun i => p i, fun i => R i, fun i => ?_, ?_, fun i => ?_, fun i => ?_, ?_, ?_, m, h, m1, m2, ?_, dn, two, fun i => ?_, fun i hi => ?_⟩
  · change 0 ≤ p i
    simp only [p]; split_ifs <;> positivity
  · rw [Fin.sum_univ_eq_sum_range p 7, Finset.sum_range_succ, p6, Finset.sum_congr rfl (fun i hi => pi i (Finset.mem_range.1 hi)), ← Finset.sum_div, ← add_div, div_eq_one_iff_eq z.ne']
    rw [← s1, ← sm]; push_cast; rfl
  · change p i = 0 ∨ 1 / 10 ^ 24 ≤ p i
    simp only [p]
    split_ifs with c
    · exact Or.inr (big F s2)
    · rcases Nat.lt_or_ge (i : ℕ) ps.length with c' | c'
      · right
        rw [List.getD_eq_getElem _ _ c']
        exact big _ (s3 _ (List.getElem_mem c'))
      · left; rw [List.getD_eq_default _ _ c']; simp
  · change (R i).fare (costG ℓ) ≤ _
    simp only [R]
    split_ifs with c
    · have := (hR i c).1; have := c4 i c; omega
    · omega
  · have key := unit_mean (P := fun i => ps.getD i 0) (v := fun i => (R i).fare (costG ℓ)) (c := fun i => cs.getD i 0) (E := ℓ.allow) (W := R₀.fare (costG ℓ)) Z0 (by rw [sm]; exact s1) (fun i _ hp => by
      have c : i < ps.length := by
        by_contra c
        exact hp (List.getD_eq_default _ _ (by omega))
      change (R i).fare (costG ℓ) ≤ _
      simp only [R, if_pos c]
      exact (hR i c).1) (zip_range ℓ.allow ps cs 6 c1 n3) cost₀ (by rw [sm]; exact c3) n2
    have e : ∑ i : Fin 7, p i * (((R i).fare (costG ℓ) : ℝ) - (Gen.oldCost ℓ ⟨true, l, 0⟩ T N : ℕ)) = ∑ i ∈ range 7, p i * (((R i).fare (costG ℓ) : ℝ) - (Gen.oldCost ℓ ⟨true, l, 0⟩ T N : ℕ)) :=
      Fin.sum_univ_eq_sum_range (fun i => p i * (((R i).fare (costG ℓ) : ℝ) - (Gen.oldCost ℓ ⟨true, l, 0⟩ T N : ℕ))) 7
    change ∑ i : Fin 7, p i * (((R i).fare (costG ℓ) : ℝ) - (Gen.oldCost ℓ ⟨true, l, 0⟩ T N : ℕ)) ≤ -800
    rw [e, Finset.sum_range_succ, p6, R6]
    refine le_trans (le_of_eq ?_) key
    congr 1
  · change 1 / 10 ^ 24 ≤ p 6
    rw [p6]; exact big F s2
  · change (R 6).t = _
    rw [R6]
  · change p i = _
    have z' : (10000 : ℝ) ^ (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length = (Z : ℝ) := by rw [← hZ]; push_cast; rfl
    rw [coin, hps, hF, z']
    simp only [p]
    split_ifs <;> rfl
  · have hi' : (i : ℕ) < ps.length := by rw [pl]; exact hi
    have e : R i = Rf i := if_pos hi'
    change Q B l N i (R i).t (R i).l
    rw [e]; exact (hR i hi').2

def UnitQD (ℓ : Gen.Line) (c : Params) (K Kf : ℝ) (Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop) : Prop := ∀ (C : Coins (State c K Kf (lawF (costG ℓ) c.n)) (Fin 7)) (s : State c K Kf (lawF (costG ℓ) c.n)), s.ph ≤ 5 → ¬ s.start → ¬ s.turn → (ruleOf C).safe c s →
  (1 ≤ s.ph → Round s ∧ (ruleOf C).Sector c s) →
  ∃ D : Coins (State c K Kf (lawF (costG ℓ) c.n)) (Fin 7), (ruleOf D).Fall c s ∧ (∀ i, UnitMove s (D.next s i)) ∧ (s.late → (ruleOf D).Two c.p₀ State.turn (fun t => t.B.Half) s) ∧
    ∃ l T N, s.B.Sound l T N ∧ s.V = (costG ℓ l T N : ℕ) ∧ (∀ i : Fin 7, D.p s i = coin (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)) i) ∧
      (∀ i : Fin 7, (i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length → ∃ l', (D.next s i).B.Rays l' ∧ Q s.B l N i (D.next s i).B l') ∧
      ∃ (m : ℕ) (h : s.B.o + m < s.B.n), s.B.Done (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length m ∧ (D.next s 6).B = s.B.go m h

theorem unit_state_coinD {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} (Fl : ℓ.Full) (Nu : ℓ.Num) (P : Fare (costG ℓ) ℓ.eta) (hb : Gen.BeginningsK ℓ) (hL : LegalisesG ℓ Q) : ∃ J₀ J₁ : ℕ, ∀ (c : Params) (K Kf : ℝ), Room c K Kf → c.η = ℓ.eta → 14 * (ℓ.eta : ℝ) ≤ K → 0 ≤ c.K₂ → (J₀ : ℝ) ≤ c.J + c.K₁ + c.K₃ → (J₁ : ℝ) ≤ c.J → c.p₀ ≤ 1 / 10 ^ 24 → c.q ≤ 800 →
    73 * 1048576 ≤ c.n → UnitQD ℓ c K Kf Q := by
  classical
  obtain ⟨J₀, J₁, U⟩ := Board.fall_coinD Fl Nu hb hL
  refine ⟨J₀ + 64 * ℓ.eta, J₁, fun c K Kf Rm hη hK hK₂ hJ₀ hJ₁ hp hq hn C s h5 st tu sf RS => ?_⟩
  obtain ⟨E, -, -, -, l, T, N, S, hV⟩ := s.legal.2 st (by omega)
  have rm : 9 ≤ s.B.rr := by
    have h : (9 : ℝ) ≤ ((s.B.rr : ℤ) : ℝ) := sf.2.2 h5
    exact_mod_cast h
  have dg : (ruleOf C).dir s = s.B.g := s.dir_eq.symm
  have cheap : ((costG ℓ l T N + (J₀ + 64 * ℓ.eta) : ℕ) : ℤ) ≤ ℓ.eta * (advance s.B.g (s.B.Γ.p s.B.n) - advance s.B.g (s.B.Γ.p s.B.a)) := by
    have h := sf.1
    unfold Rule.X Rule.depth at h
    rw [dg, hη] at h
    have h : s.V - ℓ.eta * ((s.B.rr : ℤ) : ℝ) + c.J + c.K₁ + c.K₃ < ℓ.eta * (((advance s.B.g (s.B.Γ.p s.B.n) : ℤ) : ℝ) - ((s.B.rr : ℤ) : ℝ) - ((advance s.B.g (s.B.Γ.p s.B.a) : ℤ) : ℝ)) := h
    rw [hV] at h
    push_cast at hJ₀
    have : (((costG ℓ l T N + (J₀ + 64 * ℓ.eta) : ℕ) : ℤ) : ℝ) ≤ ((ℓ.eta * (advance s.B.g (s.B.Γ.p s.B.n) - advance s.B.g (s.B.Γ.p s.B.a)) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have far : s.B.a + 34 ≤ s.B.o := P.chain34 S (J := J₀ + 64 * ℓ.eta) (by omega) cheap
  obtain ⟨p, R, p0, p1, p2, r1, r2, p6, m, h, m1, m2, R6, dn, two, hco, hqq⟩ := U s.B l T N S rm (low_of Rm hn RS E h5 far) (by change ((costG ℓ l T N + _ : ℕ) : ℤ) ≤ _; push_cast at cheap ⊢; omega)
  choose nx n1 n2 n3 n4 using fun i => next_stateF P hη hK hK₂ s h5 st sf.2.1 (R i)
  let D : Coins (State c K Kf (lawF (costG ℓ) c.n)) (Fin 7) := ⟨fun _ => p, fun _ => nx, fun _ => p0, fun _ => p1⟩
  have one : ∀ P : State c K Kf (lawF (costG ℓ) c.n) → Prop, P (nx 6) → c.p₀ ≤ (ruleOf D).chance P s := fun P hP => by
    unfold Coins.chance
    have q := Finset.single_le_sum (f := fun i => if P (nx i) then p i else 0) (fun i _ => by split_ifs; exacts [p0 i, le_rfl]) (Finset.mem_univ (6 : Fin 7))
    simp only [if_pos hP] at q
    exact (hp.trans p6).trans q
  have rdy := Board.go_ready h m1 m2
  refine ⟨D, ⟨fun i => ?_, fun i => ?_, ?_⟩, n1, fun lt => ⟨fun hh => ?_, fun _ => ?_⟩, l, T, N, S, hV, hco, fun i hi => ⟨(R i).l, ?_, ?_⟩, m, h, dn, ?_⟩
  · rcases p2 i with e | e
    · exact Or.inl e
    · exact Or.inr (hp.trans e)
  · change (nx i).V - s.V ≤ c.J
    rw [n2, hV]
    have : ((R i).fare (costG ℓ) : ℝ) ≤ (costG ℓ l T N : ℕ) + J₁ := by exact_mod_cast r1 i
    linarith
  · change ∑ i, p i * ((nx i).V - s.V) ≤ -c.q
    simp only [n2, hV]
    linarith
  · -- the front is on the last ray: two edges are cut
    have hh : s.B.Γ.D s.B.o = s.B.g ∧ s.B.Γ.D (s.B.o - 1) = s.B.g := hh
    refine one _ (n4 6 lt ?_)
    rw [R6]
    have m2' : m = 2 := two (fun N0 => ?_) ?_
    · rcases rdy with r | ⟨r, -⟩
      · exact r
      · omega
    · rcases S.kind with ⟨r, -, C'⟩ | ⟨-, -, h3⟩
      · have r0 : r = 0 := by have := C'.N; omega
        subst r0
        exact C'.corner (by change s.B.Γ.D (s.B.o - 1 - 0) - s.B.Γ.D s.B.o = 0; rw [Nat.sub_zero, hh.1, hh.2]; ring)
      · have := S.fine.a_lt; omega
    · have f := dirs_last l 0 (by rintro rfl; have a := S.rays.1; rw [dirs_sum, List.sum_nil] at a; have := s.B.o_lt; omega) S.pos
      rw [S.rays.1] at f
      have on := s.B.o_lt
      have e := S.rays.2 (s.B.n - s.B.o - 1) (by omega)
      rw [show s.B.o + (s.B.n - s.B.o - 1) = s.B.n - 1 by omega, s.B.last (s.B.n - 1) (by omega), f, hh.1] at e
      rw [← List.length_eq_zero_iff, List.length_tail]; omega
  · refine one _ ?_
    rcases rdy with r | ⟨-, r⟩
    · exact Or.inl (n4 6 lt (by rw [R6]; exact r))
    · right; change (nx 6).B.Half; rw [n3, R6]; exact r
  · change (nx i).B.Rays _; rw [n3]; exact (R i).sound.rays
  · change Q s.B l N i (nx i).B _; rw [n3]; exact hqq i hi
  · change (nx 6).B = _; rw [n3, R6]

section

variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {w W : ℤ} {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} {I : Inv} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop}

theorem unit_T (Nu : ℓ.Num) (Rm : Room c K Kf) (hm : 2 ≤ c.n / 1048576) (hW : (W : ℝ) + 2 ≤ c.n / 1048576) (hW2 : (W : ℝ) ≤ c.K₂) (Kp : Keep c K Kf (lawF (costG ℓ) c.n) x W I id Q) (hU : UnitQD ℓ c K Kf Q) :
    UnitN c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I) ℓ (TrT ℓ Q) := by
  intro C s h5 ns nt sf RS
  have H := sameI s (by omega)
  obtain ⟨D, u1, u2, u3, l, T, N, S, -, co, q1, m₆, hm₆, dn, q6⟩ := hU (Coins.still _) s.mark.low (by rw [H.ph]; exact h5) (fun h => ns (H.start.1 h)) (lawK_turn s.toL ns h5 nt) (H.safe sf)
    (fun p => ⟨H.round (RS (by rw [← H.ph]; exact p)).1, H.sector (RS (by rw [← H.ph]; exact p)).2⟩)
  have len : (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ≤ 6 := by rw [← length_probs]; exact (Nu _).2.2
  rw [H.B] at S q1 hm₆ dn
  have q6 : (D.next s.mark.low 6).B = s.B.go m₆ hm₆ := by rw [q6]; congr 1; exact H.B
  have R : 1 ≤ s.ph → Round s := fun p => (RS p).1
  have six : ∃ t : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I), UnitMove s t ∧ t.V = (D.next s.mark.low 6).V ∧ t.B = (D.next s.mark.low 6).B ∧ (s.ph ≤ 4 → (t.turn ↔ (D.next s.mark.low 6).turn)) ∧ TrI id Q s l N 6 t ∧ (∃ (k : ℕ) (h : s.B.o + k < s.B.n), s.B.Done (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length k ∧ t.B = s.B.go k h) := by
    obtain ⟨t, M, e1, e2, e3, e4⟩ := unit_K Rm hm hW hW2 s.toL h5 ns nt R (u2 6) (id s.mark.lost)
    have go : ∃ (m : ℕ) (h : s.B.o + m < s.B.n), t.B = s.B.go m h := ⟨m₆, hm₆, e2.trans q6⟩
    have i := Kp.ahead s t ns h5 R M go (by rw [e3]; rfl) (by rw [e3])
    exact ⟨t.toI (fun h => absurd h M.start) (fun _ _ => i) (by have q := M.ph; change t.ph = s.ph at q; omega), M.toI _ _ _, e1, e2, e4, ⟨by change t.mark.past = _; rw [e3]; rfl, fun h => absurd rfl h, fun _ => ⟨by change t.mark.lost = _; rw [e3], go⟩⟩, m₆, hm₆, dn, e2.trans q6⟩
  have all : ∀ i : Fin 7, ∃ t : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I), UnitMove s t ∧ t.V - s.V ≤ c.J ∧
      (D.p s.mark.low i = 0 ∨ (t.V = (D.next s.mark.low i).V ∧ t.B = (D.next s.mark.low i).B ∧ (s.ph ≤ 4 → (t.turn ↔ (D.next s.mark.low i).turn)))) ∧
      (((i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → TrI id Q s l N i t ∧ (i = 6 → (∃ (k : ℕ) (h : s.B.o + k < s.B.n), s.B.Done (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length k ∧ t.B = s.B.go k h))) := by
    intro i
    by_cases i6 : i = 6
    · subst i6
      obtain ⟨t, M, e1, e2, e3, e4⟩ := six
      exact ⟨t, M, by rw [e1, ← H.V]; exact u1.2.1 6, Or.inr ⟨e1, e2, e3⟩, fun _ => ⟨e4.1, fun _ => e4.2⟩⟩
    by_cases il : (i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length
    · obtain ⟨l', r1, r2⟩ := q1 i il
      obtain ⟨t, M, e1, e2, e3, e4⟩ := unit_K Rm hm hW hW2 s.toL h5 ns nt R (u2 i) (id (s.mark.lost ∪ {lostPt s.B i}))
      rw [← e2] at r1 r2
      have j := Kp.loss s t l l' N i ns h5 R M (by omega) r1 r2 (by rw [e3]; rfl) (by rw [e3])
      exact ⟨t.toI (fun h => absurd h M.start) (fun _ _ => j) (by have q := M.ph; change t.ph = s.ph at q; omega), M.toI _ _ _, by change t.V - s.V ≤ _; rw [e1, ← H.V]; exact u1.2.1 i, Or.inr ⟨e1, e2, e4⟩,
        fun _ => ⟨⟨by change t.mark.past = _; rw [e3]; rfl, fun _ => ⟨by change t.mark.lost = _; rw [e3], l', r1, r2⟩, fun h => absurd h i6⟩, fun h => absurd h i6⟩⟩
    · obtain ⟨t, M, e1, e2, e3, e4⟩ := six
      refine ⟨t, M, by rw [e1, ← H.V]; exact u1.2.1 6, Or.inl ?_, fun h => (h.elim il i6).elim⟩
      rw [co i, coin, if_neg (show ¬ (i : ℕ) = 6 from fun h => i6 (Fin.ext h)), List.getD_eq_default _ _ (by rw [length_probs]; omega)]
      simp
  choose n a1 a2 a3 a4 using all
  let N' : Coins (State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I)) (Fin 7) := ⟨fun _ => D.p s.mark.low, fun _ => n, fun _ => D.p_nonneg _, fun _ => D.p_sum _⟩
  refine ⟨N', ⟨u1.1, a2, ?_⟩, a1, fun sl => ?_, l, T, N, S, co, fun i hi => ⟨(a4 i hi).1, a1 i, ⟨sf, nt, RS⟩, (a4 i hi).2⟩⟩
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) u1.2.2
    change D.p s.mark.low i * ((n i).V - s.V) = D.p s.mark.low i * ((D.next s.mark.low i).V - s.mark.low.V)
    rcases a3 i with e | ⟨e, -⟩
    · rw [e, zero_mul, zero_mul]
    · rw [e, H.V]
  · rcases Nat.lt_or_ge s.ph 5 with p | p
    · have iffs := (s.legal.1.1 (by omega)).2.2.2.2.2.2 (by omega)
      obtain ⟨v1, v2⟩ := u3 (iffs.1.2 sl)
      have tr : ∀ i, D.p s.mark.low i = 0 ∨ ((n i).turn ↔ (D.next s.mark.low i).turn) := fun i => (a3 i).imp id fun q => q.2.2 (by omega)
      have hf : ∀ i, D.p s.mark.low i = 0 ∨ ((n i).turn ∨ (n i).B.Half ↔ (D.next s.mark.low i).turn ∨ (D.next s.mark.low i).B.Half) := fun i => (a3 i).imp id fun q => by rw [q.2.2 (by omega), q.2.1]
      have e : s.mark.low.B.Half ↔ s.B.Half := by rw [H.B]
      have c1 : N'.chance State.turn s = D.chance State.turn s.mark.low := chance_eq N' D (fun _ => rfl) tr
      have c2 : N'.chance (fun t => t.turn ∨ t.B.Half) s = D.chance (fun t => t.turn ∨ t.B.Half) s.mark.low := chance_eq (P := fun t => t.turn ∨ t.B.Half) (P' := fun t => t.turn ∨ t.B.Half) N' D (fun _ => rfl) hf
      exact ⟨fun h => le_trans (v1 (e.2 h)) (le_of_eq c1.symm), fun h => le_trans (v2 (fun q => h (e.1 q))) (le_of_eq c2.symm)⟩
    · exact absurd ((s.legal.1.2.2.2.2.1 ns (by omega)).1.2 sl) nt

end

end KagomeFront

#print axioms KagomeFront.unit_state_coinD
#print axioms KagomeFront.unit_T
