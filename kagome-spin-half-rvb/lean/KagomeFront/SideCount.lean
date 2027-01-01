/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.SideEdge

/-! # Crossings on the left of a point; the right side of a path that hangs from the top row

`val P y`: how often the path `P` (with one more step above its first node) passes the half-row to the LEFT of the point `y` downwards, counted with sign.
`val_nb`: two neighbours off the path have the same value.  `lane`: along the right bank of the path the value is 0, from the top down to the target line.
**`right_val`**: every node of the flood `Flood` (so of `Board.Right`) has the value 0.  `point_val`: so has every inner point of an edge with such an end. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Finset

/-! ## The path -/

section
variable {n : ℕ}

/-- no point of the path -/
def OffP (P : Walk n) (y : ℤ × ℤ) : Prop := ∀ i, i < n → ∀ r : ℤ, 0 ≤ r → r ≤ 3 → third (P.p i) (P.p (i + 1)) r ≠ y

/-- the path begins with a step straight down from the top row and ends on the lowest row -/
structure Hung (P : Walk n) : Prop where
  one : 1 ≤ n
  down : P.D 0 = 4
  top : ∀ i, 1 ≤ i → i ≤ n → (P.p i).2 + 1 ≤ (P.p 0).2
  bot : ∀ i, i < n → (P.p n).2 + 1 ≤ (P.p i).2

/-- the points of the path, one point above its first node in front -/
def hang (P : Walk n) (i : ℕ) : ℤ × ℤ := if i = 0 then (3 * (P.p 0).1, 3 * (P.p 0).2 + 1) else fineP P.p (i - 1)

/-- the value of `y` -/
def val (P : Walk n) (y : ℤ × ℤ) : ℤ := cnt y (hang P) (3 * n + 1)

variable {P : Walk n}

theorem hang_at {i r : ℕ} (r3 : r ≤ 3) : hang P (3 * i + r + 1) = third (P.p i) (P.p (i + 1)) r := by unfold hang; rw [if_neg (by omega), Nat.add_sub_cancel]; exact fineP_at _ _ _ r3

theorem hang_one : hang P (0 + 1) = third (P.p 0) (P.p (0 + 1)) ((0 : ℕ) : ℤ) := hang_at (i := 0) (r := 0) (by norm_num)

theorem hang_zero : hang P 0 = (3 * (P.p 0).1, 3 * (P.p 0).2 + 1) := rfl

theorem hang_last (H : Hung P) : hang P (3 * n + 1) = tr (P.p n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := H.one; omega⟩
  rw [show 3 * (k + 1) + 1 = 3 * k + 3 + 1 by ring, hang_at le_rfl, P.step k (by omega)]; exact third_three _ _

theorem hang_nb (i : ℕ) (hi : i < 3 * n + 1) : Nb (hang P i) (hang P (i + 1)) := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · refine ⟨4, ?_⟩
    rw [hang_one, hang_zero]; unfold third; ext <;> simp [u, ux, uy]
  · obtain ⟨j, t, t3, rfl⟩ : ∃ j t, t < 3 ∧ i = 3 * j + t + 1 := ⟨(i - 1) / 3, (i - 1) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
    refine ⟨P.D j, ?_⟩
    rw [show 3 * j + t + 1 + 1 = 3 * j + (t + 1) + 1 by ring, hang_at t3, hang_at t3.le, P.step j (by omega)]; unfold third; ext <;> simp <;> ring

theorem hang_off {y : ℤ × ℤ} (h : OffP P y) (H : Hung P) (r : y.2 ≤ 3 * (P.p 0).2) : ∀ i, i ≤ 3 * n + 1 → hang P i ≠ y := fun i hi e => by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [hang_zero] at e; subst e; dsimp only at r; omega
  · rcases Nat.lt_or_ge i (3 * n + 1) with q | q
    · obtain ⟨j, t, t3, rfl⟩ : ∃ j t, t < 3 ∧ i = 3 * j + t + 1 := ⟨(i - 1) / 3, (i - 1) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
      rw [hang_at t3.le] at e; exact h j (by omega) t (by omega) (by omega) e
    · obtain rfl : i = 3 * n + 1 := by omega
      have o := H.one
      refine h (n - 1) (by omega) 3 (by norm_num) le_rfl ?_
      rw [← e, hang_last H]
      have s := P.step (n - 1) (by omega)
      rw [show n - 1 + 1 = n by omega] at s ⊢
      rw [s]; exact third_three _ _

theorem val_nb (H : Hung P) {y y' : ℤ × ℤ} (h : Nb y y') (o : OffP P y) (o' : OffP P y') (r : 3 * (P.p n).2 ≤ y.2 ∧ y.2 ≤ 3 * (P.p 0).2) (r' : 3 * (P.p n).2 ≤ y'.2 ∧ y'.2 ≤ 3 * (P.p 0).2) : val P y = val P y' :=
  cnt_nb h (fun i hi => hang_nb i hi) (hang_off o H r.2) (hang_off o' H r'.2) (by rw [hang_zero]; dsimp only; omega) (by rw [hang_zero]; dsimp only; omega) (by rw [hang_last H]; exact r.1) (by rw [hang_last H]; exact r'.1)

/-- the value at the first centre on the right bank -/
theorem lane_zero (H : Hung P) : val P (tr (P.p 0) + u (P.D 0 - 1) + u (P.D 0)) = 0 := by
  have e : tr (P.p 0) + u (P.D 0 - 1) + u (P.D 0) = (3 * (P.p 0).1 - 1, 3 * (P.p 0).2 - 1) := by rw [H.down]; unfold tr; ext <;> simp [u, ux, uy] <;> ring
  rw [e]
  unfold val cnt
  refine sum_eq_zero fun i hi => ?_
  have hi := mem_range.1 hi
  rcases Nat.eq_zero_or_pos i with rfl | h
  · rw [hang_one, hang_zero]
    refine cl_zero (fun h => ?_) (fun h => ?_) <;> simp [third] at h ⊢ <;> omega
  · obtain ⟨j, t, t3, rfl⟩ : ∃ j t, t < 3 ∧ i = 3 * j + t + 1 := ⟨(i - 1) / 3, (i - 1) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
    rw [show 3 * j + t + 1 + 1 = 3 * j + (t + 1) + 1 by ring, hang_at t3, hang_at t3.le]
    rcases Nat.eq_zero_or_pos j with rfl | j1
    · rw [P.step 0 H.one, H.down]
      refine cl_zero (fun _ => ?_) (fun _ => ?_) <;> simp [third, u, ux] 
    · have a1 := H.top j j1 (by omega)
      have a2 := H.top (j + 1) (by omega) (by omega)
      have T : ∀ s : ℕ, s ≤ 3 → (third (P.p j) (P.p (j + 1)) s).2 ≤ 3 * (P.p 0).2 - 3 := fun s s3 => by unfold third; dsimp only; interval_cases s <;> push_cast <;> omega
      have b1 := T t t3.le
      have b2 := T (t + 1) t3
      exact cl_zero (fun h => absurd (h.ge.trans b2) (by dsimp only; omega)) (fun h => absurd (h.ge.trans b1) (by dsimp only; omega))

theorem p_ne {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (h : P.p i = P.p j) : i = j := by
  rcases lt_trichotomy i j with q | q | q
  · exact absurd h (P.simple i j q hj)
  · exact q
  · exact absurd h.symm (P.simple j i q hi)

/-- the points next to a node between the two edges, on the right -/
theorem arc_off {k : ℕ} (k1 : k + 1 < n) {e : ℤ} (e1 : P.D k - 2 ≤ e) (e2 : e ≤ P.D (k + 1) - 1) : OffP P (tr (P.p (k + 1)) + u e) := fun i hi r r0 r3 h => by
  have t := P.turn k k1
  rw [P.step i hi] at h
  rcases one_eq r0 r3 h with ⟨a, b⟩ | ⟨a, b⟩
  · obtain rfl := p_ne (by omega) hi.le a
    have q := u_same b; omega
  · rw [← P.step i hi] at a
    obtain rfl : k = i := by have := p_ne (P := P) (by omega) (by omega) a; omega
    have z : u e = u (P.D k + 3) := by have := u_rev (P.D k); exact add_right_cancel (b.trans (by rw [add_comm]; exact this.symm))
    have q := u_same z; omega

theorem centre_off {a : ℤ × ℤ} {d : ℤ} : OffP P (tr a + u (d - 1) + u d) := fun i hi r r0 r3 h => by
  rw [P.step i hi] at h; exact ctr_off r0 r3 h

/-- **the right bank has the value 0** -/
theorem lane (H : Hung P) : ∀ k, k < n → val P (tr (P.p k) + u (P.D k - 1) + u (P.D k)) = 0 ∧ ∀ j, k = j + 1 → ∀ e, P.D j - 2 ≤ e → e ≤ P.D k - 1 → val P (tr (P.p k) + u e) = 0
  | 0, _ => ⟨lane_zero H, fun j h => by omega⟩
  | k + 1, hk => by
    have ih := (lane H k (by omega)).1
    have t := P.turn k hk
    have row : ∀ v : ℤ × ℤ, -2 ≤ v.2 → v.2 ≤ 2 → 3 * (P.p n).2 ≤ (tr (P.p (k + 1)) + v).2 ∧ (tr (P.p (k + 1)) + v).2 ≤ 3 * (P.p 0).2 := fun v v1 v2 => by
      have a1 := H.top (k + 1) (by omega) hk.le
      have a2 := H.bot (k + 1) hk
      rw [Prod.snd_add]; unfold tr; dsimp only; constructor <;> omega
    have l1 := u_left (P.D k - 2)
    rw [show P.D k - 2 + 1 = P.D k - 1 by ring, show P.D k - 2 + 2 = P.D k by ring] at l1
    have s0 : tr (P.p k) + u (P.D k - 1) + u (P.D k) + u (P.D k) = tr (P.p (k + 1)) + u (P.D k - 2) := by rw [P.step k (by omega), tr_add, l1]; abel
    have ur := u_row
    by_cases sh : P.D (k + 1) = P.D k - 2
    · refine ⟨?_, fun j hj e e1 e2 => (by obtain rfl : k = j := (by omega); omega)⟩
      have l2 := u_rev (P.D k - 3)
      rw [show P.D k - 3 + 3 = P.D k by ring] at l2
      have q : tr (P.p (k + 1)) + u (P.D (k + 1) - 1) + u (P.D (k + 1)) = tr (P.p k) + u (P.D k - 1) + u (P.D k) := by
        rw [sh, show P.D k - 2 - 1 = P.D k - 3 by ring, P.step k (by omega), tr_add, l1, show u (P.D k - 3) = -u (P.D k) from eq_neg_of_add_eq_zero_left l2]; abel
      rw [q]; exact ih
    · have rc : 3 * (P.p n).2 ≤ (tr (P.p k) + u (P.D k - 1) + u (P.D k)).2 ∧ (tr (P.p k) + u (P.D k - 1) + u (P.D k)).2 ≤ 3 * (P.p 0).2 := by
        have q : tr (P.p k) + u (P.D k - 1) + u (P.D k) = tr (P.p (k + 1)) + (u (P.D k - 2) - u (P.D k)) := by rw [← sub_eq_iff_eq_add.2 s0.symm]; abel
        have a := ur (P.D k - 2)
        have b := ur (P.D k)
        rw [q]; exact row _ (by rw [Prod.snd_sub]; omega) (by rw [Prod.snd_sub]; omega)
      have first : val P (tr (P.p (k + 1)) + u (P.D k - 2)) = 0 := by
        rw [← ih]; exact (val_nb H ⟨_, s0.symm⟩ centre_off (arc_off hk le_rfl (by omega)) rc (row _ (by have := ur (P.D k - 2); omega) (by have := ur (P.D k - 2); omega))).symm
      have arc : ∀ m : ℕ, P.D k - 2 + m ≤ P.D (k + 1) - 1 → val P (tr (P.p (k + 1)) + u (P.D k - 2 + m)) = 0 := fun m => by
        induction m with
        | zero => intro _; simpa using first
        | succ m im =>
          intro hm
          push_cast at hm ⊢
          rw [← im (by omega), ← add_assoc]
          have a := ur (P.D k - 2 + m)
          have b := ur (P.D k - 2 + m + 1)
          exact (val_nb H (nb_arc _ _) (arc_off hk (by omega) (by omega)) (arc_off hk (by omega) (by omega)) (row _ (by omega) (by omega)) (row _ (by omega) (by omega))).symm
      have arc' : ∀ e, P.D k - 2 ≤ e → e ≤ P.D (k + 1) - 1 → val P (tr (P.p (k + 1)) + u e) = 0 := fun e e1 e2 => by
        have q := arc (e - (P.D k - 2)).toNat (by omega)
        rwa [show P.D k - 2 + ((e - (P.D k - 2)).toNat : ℤ) = e by omega] at q
      refine ⟨?_, fun j hj e e1 e2 => (by obtain rfl : k = j := (by omega); exact arc' e e1 e2)⟩
      rw [← arc' (P.D (k + 1) - 1) (by omega) le_rfl]
      have a := ur (P.D (k + 1) - 1)
      have b := ur (P.D (k + 1))
      refine (val_nb H ⟨_, rfl⟩ (arc_off hk (by omega) le_rfl) centre_off (row _ (by omega) (by omega)) ?_).symm
      rw [add_assoc]; exact row _ (by rw [Prod.snd_add]; omega) (by rw [Prod.snd_add]; omega)

/-- points of an edge that ends off the path -/
theorem off_edge {a : ℤ × ℤ} {e s : ℤ} (h : ∀ j, j ≤ n → P.p j ≠ a + u e) (s1 : 1 ≤ s) (s3 : s ≤ 3) : OffP P (third a (a + u e) s) := fun i hi r r0 r3 q => by
  rw [P.step i hi] at q
  rcases side_edge_eq r0 r3 s1 s3 q with z | z
  · exact h i hi.le z.symm
  · exact h (i + 1) hi (by rw [P.step i hi]; exact z.symm)

/-- along an edge that ends off the path the value does not change -/
theorem edge_val (H : Hung P) {a : ℤ × ℤ} {e : ℤ} (h : ∀ j, j ≤ n → P.p j ≠ a + u e) (ra : (P.p n).2 ≤ a.2 ∧ a.2 ≤ (P.p 0).2) (rb : (P.p n).2 ≤ (a + u e).2 ∧ (a + u e).2 ≤ (P.p 0).2) :
    val P (tr a + u e) = val P (tr (a + u e)) ∧ val P (tr a + u e + u e) = val P (tr (a + u e)) := by
  have o1 := off_edge h le_rfl (by norm_num)
  have o2 := off_edge h (s := 2) (by norm_num) (by norm_num)
  have o3 := off_edge h (s := 3) (by norm_num) le_rfl
  rw [third_one] at o1
  rw [third_two] at o2
  rw [third_three] at o3
  rw [Prod.snd_add] at rb
  have h2 : val P (tr a + u e + u e) = val P (tr (a + u e)) := val_nb H ⟨e, tr_add a _⟩ o2 o3 (by simp only [Prod.snd_add, tr]; constructor <;> omega) (by simp only [Prod.snd_add, tr]; constructor <;> omega)
  exact ⟨(val_nb H ⟨e, rfl⟩ o1 o2 (by simp only [Prod.snd_add, tr]; constructor <;> omega) (by simp only [Prod.snd_add, tr]; constructor <;> omega)).trans h2, h2⟩

/-- **every node on the right side of the path has the value 0** -/
theorem right_val (H : Hung P) {k m : ℕ} {V : ℤ × ℤ} {W : Walk m} (F : Flood P 5 (k + 1) V m W) (k1 : k + 1 < n) : val P (tr V) = 0 := by
  have rows : ∀ i, i ≤ m → (P.p n).2 ≤ (W.p i).2 ∧ (W.p i).2 ≤ (P.p 0).2 := fun i hi => by
    have a := F.low i hi
    have b := F.high i hi
    rw [adv_five, adv_five] at a b; constructor <;> omega
  have lt := F.lt
  have go : ∀ j, k + 2 + j ≤ m → val P (tr (W.p (k + 2 + j))) = 0 := fun j => by
    induction j with
    | zero =>
      intro hj
      have st := W.step (k + 1) lt
      have t := W.turn k (by omega)
      rw [F.same_D k (by omega)] at t
      have r1 := rows (k + 1) (by omega)
      have r2 := rows (k + 2) hj
      have off := F.off (k + 2) (by omega) hj
      have rt := F.right
      rw [show k + 1 + 1 = k + 2 by ring] at st
      rw [st] at r2 off
      rw [F.same_p (k + 1) le_rfl] at st r1 r2 off
      have z := (lane H (k + 1) k1).2 k rfl (W.D (k + 1)) (by omega) (by omega)
      rw [Nat.add_zero, st, ← (edge_val H off r1 r2).1]; exact z
    | succ j ij =>
      intro hj
      have st := W.step (k + 2 + j) (by omega)
      have r1 := rows (k + 2 + j) (by omega)
      have r2 := rows (k + 2 + j + 1) hj
      have o1 := F.off (k + 2 + j) (by omega) (by omega)
      have o2 := F.off (k + 2 + j + 1) (by omega) hj
      rw [st] at r2 o2
      have z := ij (by omega)
      rw [show k + 2 + (j + 1) = k + 2 + j + 1 by ring, st, ← (edge_val H o2 r1 r2).1, ← z]
      have q1 := off_edge o2 le_rfl (by norm_num)
      rw [third_one] at q1
      have q0 : OffP P (tr (W.p (k + 2 + j))) := fun i hi r r0 r3 q => by
        rw [P.step i hi] at q
        have e0 := node_add (W.p (k + 2 + j))
        have q : third (P.p i) (P.p i + u (P.D i)) r = third (W.p (k + 2 + j) + u 3) (W.p (k + 2 + j) + u 3 + u 0) 3 := by rw [third_three, e0]; exact q
        rcases side_edge_eq r0 r3 (by norm_num) le_rfl q with z | z <;> rw [e0] at z
        · exact o1 i hi.le z.symm
        · exact o1 (i + 1) hi (by rw [P.step i hi]; exact z.symm)
      have ur := u_row (W.D (k + 2 + j))
      rw [Prod.snd_add] at r2
      exact (val_nb H ⟨_, rfl⟩ q0 q1 (by simp only [tr]; constructor <;> omega) (by simp only [Prod.snd_add, tr]; constructor <;> omega)).symm
  have q := go (m - (k + 2)) (by omega)
  rwa [show k + 2 + (m - (k + 2)) = m by omega, F.ends] at q
end

end KagomeFront

#print axioms KagomeFront.right_val
