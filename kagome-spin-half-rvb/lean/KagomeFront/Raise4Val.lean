/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Raise4Pot

/-! # The old board gives 0

A board of phase 3, turned by 120 degrees (`rho`), is a path that hangs from its top row (`Hung`): one node `topp` in front of the base path makes the first step go straight down.  Then the value of the points next to a node on the right side is 0.
`up_sum`: for a point `y` of the star of a node on the right side, the half-line straight up crosses base path, chain and plan `0` times in all. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Finset

def rho (v : ℤ × ℤ) : ℤ × ℤ := (-v.1 - v.2, v.1)

theorem rho_inj {a b : ℤ × ℤ} (h : rho a = rho b) : a = b := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [rho] at h1 h2
  exact Prod.ext h2 (by omega)

theorem rho_u (v : ℤ × ℤ) (e : ℤ) : rho (v + u e) = rho v + u (e + 2) := by
  have a := u_cases e
  have b := u_cases (e + 2)
  refine Prod.ext ?_ ?_ <;> simp only [rho, u, Prod.fst_add, Prod.snd_add] <;> omega

theorem third_rho (a b : ℤ × ℤ) (r : ℤ) : third (rho a) (rho b) r = rho (third a b r) := by unfold third rho; ext <;> dsimp only <;> ring

theorem cl_rho (y v w : ℤ × ℤ) : cl (rho y) (rho v) (rho w) = cu y v w := by unfold cl cu rho; dsimp only; split_ifs <;> omega

theorem eg_rho (y a b : ℤ × ℤ) : eg (rho y) (rho a) (rho b) = eu y a b := by unfold eg; rw [eu_three]; simp only [third_rho, cl_rho]

/-- the inner points of the star of the node `V`, and `3 V` itself -/
def Star (V y : ℤ × ℤ) : Prop := (-2 ≤ y.1 - 3 * V.1 ∧ y.1 - 3 * V.1 ≤ 2) ∧ (-2 ≤ y.2 - 3 * V.2 ∧ y.2 - 3 * V.2 ≤ 2) ∧ (-2 ≤ y.1 + y.2 - 3 * V.1 - 3 * V.2 ∧ y.1 + y.2 - 3 * V.1 - 3 * V.2 ≤ 2)

theorem star_edge {X y : ℤ × ℤ} {e : ℤ} (a : y = third X (X + u e) 1 ∨ y = third X (X + u e) 2) : Star (X + u e) y := by
  have q := u_cmp e
  unfold Star
  rcases a with rfl | rfl <;> unfold third <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

theorem star_star {X y : ℤ × ℤ} (h : ∀ j : ℤ, advance j (y - tr X) ≤ 2) : Star X y := by
  have a0 := h 0; have a1 := h 1; have a2 := h 2; have a3 := h 3; have a4 := h 4; have a5 := h 5
  simp [advance, adv, tr] at a0 a1 a2 a3 a4 a5
  unfold Star; omega

theorem nb_of {v w : ℤ × ℤ} (h : (w.1 = v.1 + 1 ∧ w.2 = v.2) ∨ (w.1 = v.1 ∧ w.2 = v.2 + 1) ∨ (w.1 = v.1 - 1 ∧ w.2 = v.2 + 1) ∨ (w.1 = v.1 - 1 ∧ w.2 = v.2) ∨ (w.1 = v.1 ∧ w.2 = v.2 - 1) ∨ (w.1 = v.1 + 1 ∧ w.2 = v.2 - 1)) : Nb v w := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨0, Prod.ext (by simp [u, ux]; omega) (by simp [u, uy]; omega)⟩
  · exact ⟨1, Prod.ext (by simp [u, ux]; omega) (by simp [u, uy]; omega)⟩
  · exact ⟨2, Prod.ext (by simp [u, ux]; omega) (by simp [u, uy]; omega)⟩
  · exact ⟨3, Prod.ext (by simp [u, ux]; omega) (by simp [u, uy]; omega)⟩
  · exact ⟨4, Prod.ext (by simp [u, ux]; omega) (by simp [u, uy]; omega)⟩
  · exact ⟨5, Prod.ext (by simp [u, ux]; omega) (by simp [u, uy]; omega)⟩

/-- two steps lead from a point of the star to its middle, inside the star -/
theorem star_two {V y : ℤ × ℤ} (s : Star V y) : ∃ z, Star V z ∧ (z = tr V ∨ Nb z (tr V)) ∧ (y = z ∨ Nb y z) := by
  obtain ⟨a, ha⟩ : ∃ a, a = y.1 - 3 * V.1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = y.2 - 3 * V.2 := ⟨_, rfl⟩
  have go : ∀ a' b' : ℤ, (-2 ≤ a' ∧ a' ≤ 2) ∧ (-2 ≤ b' ∧ b' ≤ 2) ∧ (-2 ≤ a' + b' ∧ a' + b' ≤ 2) →
      ((a' = 0 ∧ b' = 0) ∨ (0 = a' + 1 ∧ 0 = b') ∨ (0 = a' ∧ 0 = b' + 1) ∨ (0 = a' - 1 ∧ 0 = b' + 1) ∨ (0 = a' - 1 ∧ 0 = b') ∨ (0 = a' ∧ 0 = b' - 1) ∨ (0 = a' + 1 ∧ 0 = b' - 1)) →
      ((a' = a ∧ b' = b) ∨ (a' = a + 1 ∧ b' = b) ∨ (a' = a ∧ b' = b + 1) ∨ (a' = a - 1 ∧ b' = b + 1) ∨ (a' = a - 1 ∧ b' = b) ∨ (a' = a ∧ b' = b - 1) ∨ (a' = a + 1 ∧ b' = b - 1)) →
      ∃ z, Star V z ∧ (z = tr V ∨ Nb z (tr V)) ∧ (y = z ∨ Nb y z) := fun a' b' h1 h2 h3 => by
    refine ⟨(3 * V.1 + a', 3 * V.2 + b'), ?_, ?_, ?_⟩
    · unfold Star; dsimp only; omega
    · rcases h2 with ⟨c, d⟩ | h2
      · exact Or.inl (Prod.ext (by simp only [tr]; omega) (by simp only [tr]; omega))
      · exact Or.inr (nb_of (by simp only [tr]; omega))
    · rcases h3 with ⟨c, d⟩ | h3
      · exact Or.inl (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
      · exact Or.inr (nb_of (by dsimp only; omega))
  unfold Star at s
  have a1 : -2 ≤ a := by omega
  have a2 : a ≤ 2 := by omega
  have b1 : -2 ≤ b := by omega
  have b2 : b ≤ 2 := by omega
  have ab : -2 ≤ a + b ∧ a + b ≤ 2 := by omega
  clear ha hb s
  interval_cases a <;> interval_cases b <;> first
    | (exfalso; omega)
    | exact go 0 0 (by omega) (by omega) (by omega)
    | exact go 1 0 (by omega) (by omega) (by omega)
    | exact go 0 1 (by omega) (by omega) (by omega)
    | exact go (-1) 1 (by omega) (by omega) (by omega)
    | exact go (-1) 0 (by omega) (by omega) (by omega)
    | exact go 0 (-1) (by omega) (by omega) (by omega)
    | exact go 1 (-1) (by omega) (by omega) (by omega)

section
variable {n : ℕ} {P : Walk n}

/-- the star of a node off the path is off the path -/
theorem star_off {V y : ℤ × ℤ} (off : ∀ j, j ≤ n → P.p j ≠ V) (s : Star V y) : OffP P y := fun i hi r r0 r3 h => by
  have q := u_cmp (P.D i)
  have a := ne_pair (off i hi.le)
  have b := ne_pair (off (i + 1) hi)
  rw [P.step i hi] at h b
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  unfold third at e1 e2
  unfold Star at s
  simp only [Prod.fst_add, Prod.snd_add] at e1 e2 b
  generalize (u (P.D i)).1 = c at *
  generalize (u (P.D i)).2 = d at *
  clear h off
  interval_cases r <;> omega

theorem star_val (H : Hung P) {V y : ℤ × ℤ} (off : ∀ j, j ≤ n → P.p j ≠ V) (s : Star V y) (r1 : 3 * (P.p n).2 + 2 ≤ 3 * V.2) (r2 : 3 * V.2 + 2 ≤ 3 * (P.p 0).2) : val P y = val P (tr V) := by
  have row : ∀ z, Star V z → 3 * (P.p n).2 ≤ z.2 ∧ z.2 ≤ 3 * (P.p 0).2 := fun z h => by unfold Star at h; omega
  have mid : Star V (tr V) := by unfold Star tr; dsimp only; omega
  obtain ⟨z, h0, h1, h2⟩ := star_two s
  have e1 : val P z = val P (tr V) := by
    rcases h1 with rfl | h1
    · rfl
    · exact val_nb H h1 (star_off off h0) (star_off off mid) (row _ h0) (row _ mid)
  rcases h2 with rfl | h2
  · exact e1
  · rw [← e1]; exact val_nb H h2 (star_off off s) (star_off off h0) (row _ s) (row _ h0)

/-- the path turned by 120 degrees -/
def Walk.rot (P : Walk n) : Walk n where
  p i := rho (P.p i)
  D i := P.D i + 2
  step i h := by rw [P.step i h, rho_u]
  simple i j h1 h2 h := P.simple i j h1 h2 (rho_inj h)
  turn i h := by have := P.turn i h; constructor <;> omega

/-- the node in front of the base path -/
def topp (P : Walk n) : ℤ × ℤ := ((P.p 0).1 + 1, (P.p 0).2 - 1)

/-- turned, and with one step straight down in front -/
def Walk.ext3 (P : Walk n) (lo : ∀ j, j ≤ n → (P.p j).1 ≤ (P.p 0).1) (t : 0 ≤ P.D 0 ∧ P.D 0 ≤ 4) : Walk (n + 1) :=
  Walk.cons P.rot (rho (topp P)) 4 (by change rho (P.p 0) = _; unfold rho topp; ext <;> simp [u, ux, uy] <;> ring)
    (fun j hj h => by have a := congrArg Prod.fst (rho_inj (a := topp P) (b := P.p j) h); have b := lo j hj; unfold topp at a; dsimp only at a; omega)
    (fun _ => by change -2 ≤ P.D 0 + 2 - 4 ∧ P.D 0 + 2 - 4 ≤ 2; omega)

variable {lo : ∀ j, j ≤ n → (P.p j).1 ≤ (P.p 0).1} {t : 0 ≤ P.D 0 ∧ P.D 0 ≤ 4}

theorem ext3_hung (ta : ∀ i, i < n → (P.p n).1 + 1 ≤ (P.p i).1) : Hung (P.ext3 lo t) where
  one := by omega
  down := rfl
  top i i1 hi := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    change (P.p j).1 + 1 ≤ (P.p 0).1 + 1
    have := lo j (by omega); omega
  bot i hi := by
    cases i with
    | zero => change (P.p n).1 + 1 ≤ (P.p 0).1 + 1; have := lo n le_rfl; omega
    | succ j => exact ta j (by omega)

theorem ext3_val (y : ℤ × ℤ) (y1 : y.1 ≤ 3 * (P.p 0).1) (y2 : y.1 = 3 * (P.p 0).1 → 3 * (P.p 0).2 ≤ y.2) : val (P.ext3 lo t) (rho y) = ∑ i ∈ range n, eu y (P.p i) (P.p (i + 1)) := by
  have h : ∀ i, hang (P.ext3 lo t) (i + 1) = fineP (P.ext3 lo t).p i := fun i => by unfold hang; rw [if_neg (by omega), Nat.add_sub_cancel]
  have z0 : cl (rho y) (hang (P.ext3 lo t) 0) (hang (P.ext3 lo t) (0 + 1)) = 0 := by
    rw [hang_one, hang_zero]
    refine cl_zero (fun e => ?_) (fun e => ?_)
    · change 3 * ((P.p 0).1 + 1) + ((0 : ℕ) : ℤ) * _ = y.1 at e; push_cast at e; omega
    · change 3 * ((P.p 0).1 + 1) + 1 = y.1 at e; omega
  have z1 : eu y (topp P) (P.p 0) = 0 := eu_zero fun r r0 r3 e => by
    unfold third topp at e ⊢
    dsimp only at e ⊢
    interval_cases r <;> omega
  unfold val cnt
  rw [sum_range_succ', z0, add_zero]
  have s1 : ∑ i ∈ range (3 * (n + 1)), cl (rho y) (hang (P.ext3 lo t) (i + 1)) (hang (P.ext3 lo t) (i + 1 + 1)) = cnt (rho y) (fineP (P.ext3 lo t).p) (3 * (n + 1)) := sum_congr rfl fun i _ => by rw [h i, h (i + 1)]
  rw [s1, cnt_fine, sum_range_succ']
  have s2 : eg (rho y) ((P.ext3 lo t).p 0) ((P.ext3 lo t).p (0 + 1)) = 0 := (eg_rho y (topp P) (P.p 0)).trans z1
  rw [s2, add_zero]
  exact sum_congr rfl fun i _ => eg_rho y (P.p i) (P.p (i + 1))
end

/-- **the old board gives 0** -/
theorem up_sum {B : Board} (g3 : B.g = 3) (d0 : 0 ≤ B.Γ.D 0 ∧ B.Γ.D 0 ≤ 4) {V y : ℤ × ℤ} (r : B.Right V) (s : Star V y) (far : (B.Γ.p B.n).1 < V.1)
    (q : y.1 = 3 * (B.Γ.p 0).1 → 3 * (B.Γ.p 0).2 ≤ y.2) : ∑ i ∈ range B.n, eu y (B.Γ.p i) (B.Γ.p (i + 1)) = 0 := by
  have a3 : ∀ v : ℤ × ℤ, advance 3 v = -v.1 := fun v => (adv_xy v).2.2.2.1
  have lo : ∀ j, j ≤ B.n → (B.Γ.p j).1 ≤ (B.Γ.p 0).1 := fun j hj => by have := B.base j hj; rw [g3, a3, a3] at this; omega
  have ta : ∀ i, i < B.n → (B.Γ.p B.n).1 + 1 ≤ (B.Γ.p i).1 := fun i hi => by have := B.target i hi; rw [g3, a3, a3] at this; omega
  rcases lt_or_ge (3 * (B.Γ.p 0).1) y.1 with big | small
  · refine sum_eq_zero fun i hi => eu_zero fun ρ r0 r3 e => ?_
    have hi := mem_range.1 hi
    have h1 := lo i hi.le
    have h2 := lo (i + 1) hi
    unfold third at e
    dsimp only at e
    exfalso
    interval_cases ρ <;> omega
  obtain ⟨y₀, ya, yo, m, W, F⟩ := r
  have a1 := B.a_pos
  have on := B.o_lt
  have W0 : W.p 0 = B.Γ.p 0 := F.same_p 0 (Nat.zero_le _)
  have WD : W.D 0 = B.Γ.D 0 := F.same_D 0 (by omega)
  have Wl : ∀ j, j ≤ m → (W.p j).1 ≤ (W.p 0).1 := fun j hj => by have := F.low j hj; rw [g3, a3, a3] at this; rw [W0]; omega
  have Wh : ∀ j, j ≤ m → (B.Γ.p B.n).1 ≤ (W.p j).1 := fun j hj => by have := F.high j hj; rw [g3, a3, a3] at this; omega
  have Wt : 0 ≤ W.D 0 ∧ W.D 0 ≤ 4 := by rw [WD]; exact d0
  have tt : topp W = topp B.Γ := by unfold topp; rw [W0]
  have a5 : ∀ v : ℤ × ℤ, advance 5 v = -v.2 := fun v => (adv_xy v).2.2.2.2.2
  have H := ext3_hung (P := B.Γ) (lo := lo) (t := d0) ta
  have F' : Flood (B.Γ.ext3 lo d0) 5 (y₀ + 1) (rho V) (m + 1) (W.ext3 Wl Wt) :=
    { lt := by have := F.lt; omega
      same_p := fun i hi => by
        cases i with
        | zero => exact congrArg rho tt
        | succ i => exact congrArg rho (F.same_p i (by omega))
      same_D := fun i hi => by
        cases i with
        | zero => rfl
        | succ i => exact congrArg (· + 2) (F.same_D i (by omega))
      right := by have := F.right; change W.D y₀ + 2 < B.Γ.D y₀ + 2; omega
      ends := congrArg rho F.ends
      off := fun i h1 h2 j hj e => by
        obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        cases j with
        | zero =>
          have e1 := congrArg Prod.fst (rho_inj (a := topp B.Γ) (b := W.p i) e)
          have := Wl i (by omega)
          rw [W0] at this; unfold topp at e1; dsimp only at e1; omega
        | succ j => exact F.off i (by omega) (by omega) j (by omega) (rho_inj e)
      low := fun i hi => by
        rw [a5, a5]
        cases i with
        | zero => exact le_of_eq (by change -(rho (topp B.Γ)).2 = -(rho (topp W)).2; rw [tt])
        | succ i => change -((B.Γ.p 0).1 + 1) ≤ -(W.p i).1; have := Wl i (by omega); rw [W0] at this; omega
      high := fun i hi => by
        rw [a5, a5]
        cases i with
        | zero => change -((W.p 0).1 + 1) ≤ -(B.Γ.p B.n).1; have := Wh 0 (Nat.zero_le _); omega
        | succ i => change -(W.p i).1 ≤ -(B.Γ.p B.n).1; have := Wh i (by omega); omega }
  have vz := right_val H F' (by omega)
  have Vw : V = W.p m := F.ends.symm
  have V1 : V.1 ≤ (B.Γ.p 0).1 := by rw [Vw, ← W0]; exact Wl m le_rfl
  have offV : ∀ j, j ≤ B.n + 1 → (B.Γ.ext3 lo d0).p j ≠ rho V := fun j hj e => F'.off (m + 1) F'.lt le_rfl j hj (e.trans F'.ends.symm)
  have s' : Star (rho V) (rho y) := by unfold Star at s ⊢; unfold rho; dsimp only; omega
  have e := star_val H offV s' (by change 3 * (B.Γ.p B.n).1 + 2 ≤ 3 * V.1; omega) (by change 3 * V.1 + 2 ≤ 3 * ((B.Γ.p 0).1 + 1); omega)
  rw [vz, ext3_val y small q] at e
  exact e

end KagomeFront

#print axioms KagomeFront.up_sum
#print axioms KagomeFront.star_val
