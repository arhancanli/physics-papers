/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Raise4Cut

/-! # The wedge between the old and the new last ray, and `MemFree` at the raise to 4

```
 old target line c = corner where the new last ray leaves the old one
 <-  o  o  o  o  o  o  o  o  o  o  o  o  c row `cy` (old last ray, direction 3)
 W  W  W  W  W  W  W  W  W  W  W  W  |
 W  W  W  W  W  W  W  W  W  W  W  W | column `ρ`  (new last ray, direction 4; way out: ρ = x(c) + 1)
 W  W  W  W  W  W  W  W  W  W  W  W|
```
`wedge_free`: NO node of the old board lies in W (`x ≤ ρ`, row below `cy`).  The path begins outside (`p 0` has `x ≥ 0 > ρ`); a step into W comes from the column `ρ + 1` or from the row `cy`, so it meets the new ray (excluded: `free`, from `ray_chain`, `ray_base`) or starts on the old ray (excluded: the path is simple).
`wedge_right`: so no point next to a node on the right side of the old board lies in W: there the half-row on the left meets nothing, but it should give -1, because the half-line straight up gives 0 and the old plan ends between the two.
`mem_of_plan`: outside W the two last rays do not cross the half-line straight up.  The old board gives 0 for memory + common part, the new board 0 for the common part alone.  So the memory gives 0. -/

set_option maxHeartbeats 3200000

namespace KagomeFront

open Finset

theorem third_nb {a b : ℤ × ℤ} (h : Nb a b) (r : ℤ) : Nb (third a b r) (third a b (r + 1)) := by
  have q := nb_cases h
  refine nb_of ?_
  unfold third; dsimp only
  rcases q with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · left; constructor <;> ring
  · right; left; constructor <;> ring
  · right; right; left; constructor <;> ring
  · right; right; right; left; constructor <;> ring
  · right; right; right; right; left; constructor <;> ring
  · right; right; right; right; right; constructor <;> ring

theorem third_ends (a b : ℤ × ℤ) : third a b 0 = tr a ∧ third a b 3 = tr b := by unfold third tr; constructor <;> ext <;> dsimp only <;> ring

/-- between the half-line up and the left half-row -/
def Jw (y v : ℤ × ℤ) : ℤ := if y.2 + 1 ≤ v.2 ∧ v.1 ≤ y.1 then 1 else 0
/-- between the half-line up and the half-line in the direction 2 -/
def Kw (y v : ℤ × ℤ) : ℤ := if v.1 ≤ y.1 ∧ y.1 + y.2 + 1 ≤ v.1 + v.2 then 1 else 0

theorem eg_eu {y a b : ℤ × ℤ} (h : Nb a b) (off : ∀ r : ℤ, 0 ≤ r → r ≤ 3 → third a b r ≠ y) : eg y a b = eu y a b - (Jw y (tr b) - Jw y (tr a)) := by
  have c0 := cl_cu (third_nb h 0) (off 0 (by norm_num) (by norm_num)) (off (0 + 1) (by norm_num) (by norm_num))
  have c1 := cl_cu (third_nb h 1) (off 1 (by norm_num) (by norm_num)) (off (1 + 1) (by norm_num) (by norm_num))
  have c2 := cl_cu (third_nb h 2) (off 2 (by norm_num) (by norm_num)) (off (2 + 1) (by norm_num) (by norm_num))
  norm_num at c0 c1 c2
  rw [← (third_ends a b).1, ← (third_ends a b).2, eu_three]
  unfold eg Jw; rw [c0, c1, c2]; ring

/-! ## The new board: turned by 60 degrees -/

def rsx (v : ℤ × ℤ) : ℤ × ℤ := (-v.2, v.1 + v.2)

theorem rsx_inj {a b : ℤ × ℤ} (h : rsx a = rsx b) : a = b := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [rsx] at h1 h2
  exact Prod.ext (by omega) (by omega)

theorem rsx_u (v : ℤ × ℤ) (e : ℤ) : rsx (v + u e) = rsx v + u (e + 1) := by
  have a := u_cases e
  have b := u_cases (e + 1)
  refine Prod.ext ?_ ?_ <;> simp only [rsx, u, Prod.fst_add, Prod.snd_add] <;> omega

theorem third_rsx (a b : ℤ × ℤ) (r : ℤ) : third (rsx a) (rsx b) r = rsx (third a b r) := by unfold third rsx; ext <;> dsimp only <;> ring

theorem cl_rsx {y v w : ℤ × ℤ} (h : Nb v w) (a : v ≠ y) (b : w ≠ y) : cl (rsx y) (rsx v) (rsx w) = cu y v w - (Kw y w - Kw y v) := by
  have a := ne_pair a
  have b := ne_pair b
  have q := nb_cases h
  unfold cl cu rsx Kw
  dsimp only
  rcases q with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> clear h <;> split_ifs <;> omega

theorem eg_rsx {y a b : ℤ × ℤ} (h : Nb a b) (off : ∀ r : ℤ, 0 ≤ r → r ≤ 3 → third a b r ≠ y) : eg (rsx y) (rsx a) (rsx b) = eu y a b - (Kw y (tr b) - Kw y (tr a)) := by
  have c0 := cl_rsx (third_nb h 0) (off 0 (by norm_num) (by norm_num)) (off (0 + 1) (by norm_num) (by norm_num))
  have c1 := cl_rsx (third_nb h 1) (off 1 (by norm_num) (by norm_num)) (off (1 + 1) (by norm_num) (by norm_num))
  have c2 := cl_rsx (third_nb h 2) (off 2 (by norm_num) (by norm_num)) (off (2 + 1) (by norm_num) (by norm_num))
  norm_num at c0 c1 c2
  rw [← (third_ends a b).1, ← (third_ends a b).2, eu_three]
  unfold eg; rw [third_rsx, third_rsx, third_rsx, third_rsx, c0, c1, c2]; ring

section
variable {n : ℕ} {P : Walk n}

def Walk.rot6 (P : Walk n) : Walk n where
  p i := rsx (P.p i)
  D i := P.D i + 1
  step i h := by rw [P.step i h, rsx_u]
  simple i j h1 h2 h := P.simple i j h1 h2 (rsx_inj h)
  turn i h := by have := P.turn i h; constructor <;> omega

def top6 (P : Walk n) : ℤ × ℤ := ((P.p 0).1 + 1, (P.p 0).2)

def Walk.ext6 (P : Walk n) (lo : ∀ j, j ≤ n → (P.p j).1 + (P.p j).2 ≤ (P.p 0).1 + (P.p 0).2) (t : P.D 0 = 4) : Walk (n + 1) :=
  Walk.cons P.rot6 (rsx (top6 P)) 4 (by change rsx (P.p 0) = _; unfold rsx top6; ext <;> simp [u, ux, uy]; ring)
    (fun j hj h => by
      have e := rsx_inj (a := top6 P) (b := P.p j) h
      have a := congrArg Prod.fst e
      have a' := congrArg Prod.snd e
      have b := lo j hj; unfold top6 at a a'; dsimp only at a a'; omega)
    (fun _ => by change -2 ≤ P.D 0 + 1 - 4 ∧ P.D 0 + 1 - 4 ≤ 2; omega)
end

/-- **the new board gives 0** -/
theorem up_sum6 {B : Board} (g4 : B.g = 4) (d0 : B.Γ.D 0 = 4) {V y : ℤ × ℤ} (r : B.Right V) (s : Star V y) (far : (B.Γ.p B.n).1 + (B.Γ.p B.n).2 < V.1 + V.2) (near : V.1 + V.2 + 1 ≤ (B.Γ.p 0).1 + (B.Γ.p 0).2) :
    ∑ i ∈ range B.n, eg (rsx y) (rsx (B.Γ.p i)) (rsx (B.Γ.p (i + 1))) = 0 := by
  have a4 : ∀ v : ℤ × ℤ, advance 4 v = -v.1 - v.2 := fun v => (adv_xy v).2.2.2.2.1
  have a5 : ∀ v : ℤ × ℤ, advance 5 v = -v.2 := fun v => (adv_xy v).2.2.2.2.2
  have lo : ∀ j, j ≤ B.n → (B.Γ.p j).1 + (B.Γ.p j).2 ≤ (B.Γ.p 0).1 + (B.Γ.p 0).2 := fun j hj => by have := B.base j hj; rw [g4, a4, a4] at this; omega
  have ta : ∀ i, i < B.n → (B.Γ.p B.n).1 + (B.Γ.p B.n).2 + 1 ≤ (B.Γ.p i).1 + (B.Γ.p i).2 := fun i hi => by have := B.target i hi; rw [g4, a4, a4] at this; omega
  obtain ⟨y₀, ya, yo, m, W, F⟩ := r
  have a1 := B.a_pos
  have on := B.o_lt
  have W0 : W.p 0 = B.Γ.p 0 := F.same_p 0 (Nat.zero_le _)
  have Wl : ∀ j, j ≤ m → (W.p j).1 + (W.p j).2 ≤ (W.p 0).1 + (W.p 0).2 := fun j hj => by have := F.low j hj; rw [g4, a4, a4] at this; rw [W0]; omega
  have Wh : ∀ j, j ≤ m → (B.Γ.p B.n).1 + (B.Γ.p B.n).2 ≤ (W.p j).1 + (W.p j).2 := fun j hj => by have := F.high j hj; rw [g4, a4, a4] at this; omega
  have Wt : W.D 0 = 4 := by rw [F.same_D 0 (by omega)]; exact d0
  have tt : top6 W = top6 B.Γ := by unfold top6; rw [W0]
  have H : Hung (B.Γ.ext6 lo d0) :=
    { one := by omega
      down := rfl
      top := fun i i1 hi => by
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        change (B.Γ.p j).1 + (B.Γ.p j).2 + 1 ≤ (B.Γ.p 0).1 + 1 + (B.Γ.p 0).2
        have := lo j (by omega); omega
      bot := fun i hi => by
        cases i with
        | zero => change (B.Γ.p B.n).1 + (B.Γ.p B.n).2 + 1 ≤ (B.Γ.p 0).1 + 1 + (B.Γ.p 0).2; have := lo B.n le_rfl; omega
        | succ j => exact ta j (by omega) }
  have F' : Flood (B.Γ.ext6 lo d0) 5 (y₀ + 1) (rsx V) (m + 1) (W.ext6 Wl Wt) :=
    { lt := by have := F.lt; omega
      same_p := fun i hi => by
        cases i with
        | zero => exact congrArg rsx tt
        | succ i => exact congrArg rsx (F.same_p i (by omega))
      same_D := fun i hi => by
        cases i with
        | zero => rfl
        | succ i => exact congrArg (· + 1) (F.same_D i (by omega))
      right := by have := F.right; change W.D y₀ + 1 < B.Γ.D y₀ + 1; omega
      ends := congrArg rsx F.ends
      off := fun i h1 h2 j hj e => by
        obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        cases j with
        | zero =>
          have e0 := rsx_inj (a := top6 B.Γ) (b := W.p i) e
          have e1 := congrArg Prod.fst e0
          have e2 := congrArg Prod.snd e0
          have := Wl i (by omega)
          rw [W0] at this; unfold top6 at e1 e2; dsimp only at e1 e2; omega
        | succ j => exact F.off i (by omega) (by omega) j (by omega) (rsx_inj e)
      low := fun i hi => by
        rw [a5, a5]
        cases i with
        | zero => exact le_of_eq (by change -(rsx (top6 B.Γ)).2 = -(rsx (top6 W)).2; rw [tt])
        | succ i => change -((B.Γ.p 0).1 + 1 + (B.Γ.p 0).2) ≤ -((W.p i).1 + (W.p i).2); have := Wl i (by omega); rw [W0] at this; omega
      high := fun i hi => by
        rw [a5, a5]
        cases i with
        | zero => change -((W.p 0).1 + 1 + (W.p 0).2) ≤ -((B.Γ.p B.n).1 + (B.Γ.p B.n).2); have := Wh 0 (Nat.zero_le _); omega
        | succ i => change -((W.p i).1 + (W.p i).2) ≤ -((B.Γ.p B.n).1 + (B.Γ.p B.n).2); have := Wh i (by omega); omega }
  have vz := right_val H F' (by omega)
  have offV : ∀ j, j ≤ B.n + 1 → (B.Γ.ext6 lo d0).p j ≠ rsx V := fun j hj e => F'.off (m + 1) F'.lt le_rfl j hj (e.trans F'.ends.symm)
  have s' : Star (rsx V) (rsx y) := by unfold Star at s ⊢; unfold rsx; dsimp only; omega
  have e := star_val H offV s' (by change 3 * ((B.Γ.p B.n).1 + (B.Γ.p B.n).2) + 2 ≤ 3 * (V.1 + V.2); omega) (by change 3 * (V.1 + V.2) + 2 ≤ 3 * ((B.Γ.p 0).1 + 1 + (B.Γ.p 0).2); omega)
  rw [vz] at e
  have sy : y.1 + y.2 < 3 * ((B.Γ.p 0).1 + (B.Γ.p 0).2) := by unfold Star at s; omega
  have h : ∀ i, hang (B.Γ.ext6 lo d0) (i + 1) = fineP (B.Γ.ext6 lo d0).p i := fun i => by unfold hang; rw [if_neg (by omega), Nat.add_sub_cancel]
  have z0 : cl (rsx y) (hang (B.Γ.ext6 lo d0) 0) (hang (B.Γ.ext6 lo d0) (0 + 1)) = 0 := by
    rw [hang_one, hang_zero]
    refine cl_zero (fun e => ?_) (fun e => ?_)
    · change 3 * ((B.Γ.p 0).1 + 1 + (B.Γ.p 0).2) + ((0 : ℕ) : ℤ) * _ = y.1 + y.2 at e; push_cast at e; omega
    · change 3 * ((B.Γ.p 0).1 + 1 + (B.Γ.p 0).2) + 1 = y.1 + y.2 at e; omega
  have z1 : eg (rsx y) (rsx (top6 B.Γ)) (rsx (B.Γ.p 0)) = 0 := by
    have q : ∀ r : ℤ, 0 ≤ r → r ≤ 3 → (third (rsx (top6 B.Γ)) (rsx (B.Γ.p 0)) r).2 = (rsx y).2 → (rsx y).1 ≤ (third (rsx (top6 B.Γ)) (rsx (B.Γ.p 0)) r).1 := fun r r0 r3 e => by
      exfalso; unfold third rsx top6 at e; dsimp only at e; interval_cases r <;> omega
    unfold eg; rw [cl_zero (q 1 (by norm_num) (by norm_num)) (q 0 (by norm_num) (by norm_num)), cl_zero (q 2 (by norm_num) (by norm_num)) (q 1 (by norm_num) (by norm_num)), cl_zero (q 3 (by norm_num) (by norm_num)) (q 2 (by norm_num) (by norm_num))]; rfl
  unfold val cnt at e
  rw [sum_range_succ', z0, add_zero] at e
  have s1 : ∑ i ∈ range (3 * (B.n + 1)), cl (rsx y) (hang (B.Γ.ext6 lo d0) (i + 1)) (hang (B.Γ.ext6 lo d0) (i + 1 + 1)) = cnt (rsx y) (fineP (B.Γ.ext6 lo d0).p) (3 * (B.n + 1)) := sum_congr rfl fun i _ => by rw [h i, h (i + 1)]
  rw [s1, cnt_fine, sum_range_succ'] at e
  have s2 : eg (rsx y) ((B.Γ.ext6 lo d0).p 0) ((B.Γ.ext6 lo d0).p (0 + 1)) = 0 := z1
  rw [s2, add_zero] at e
  exact e

/-! ## The two last rays -/

/-- the two plans: common up to the corner `c` of the old path, then the old last ray (direction 3) and the new one (direction 4, in the column `ρ`) -/
structure Plan4 (n : ℝ) (B t : Board) (a' c : ℕ) (ρ : ℤ) : Prop where
  c1 : a' ≤ c
  c2 : c < B.n
  old : ∀ j, c + j ≤ B.n → B.Γ.p (c + j) = ((B.Γ.p c).1 - j, (B.Γ.p c).2)
  same : ∀ i, a' + i ≤ c → t.Γ.p (t.a + i) = B.Γ.p (a' + i)
  new : ∀ j, 1 ≤ j → t.a + (c - a') + j ≤ t.n → t.Γ.p (t.a + (c - a') + j) = (ρ, (B.Γ.p c).2 - j)
  tn : t.a + (c - a') ≤ t.n
  rho : ρ = (B.Γ.p c).1 ∨ ρ = (B.Γ.p c).1 + 1
  neg : ρ ≤ -1
  free : ∀ i, i < c → ∀ Y, Y < (B.Γ.p c).2 → B.Γ.p i ≠ (ρ, Y)
  wideT : ∀ v : ℤ × ℤ, (∀ j, av j v ≤ n + 1) → (t.Γ.p t.n).1 + (t.Γ.p t.n).2 < v.1 + v.2 ∧ v.1 + v.2 + 1 ≤ (t.Γ.p 0).1 + (t.Γ.p 0).2

variable {n : ℝ} {B t : Board} {a' c : ℕ} {ρ : ℤ}

/-- **no node of the old board in the wedge** -/
theorem wedge_free (g : B.g = 3) (P : Plan4 n B t a' c ρ) (p0 : 0 ≤ (B.Γ.p 0).1) : ∀ i, i ≤ B.n → ρ < (B.Γ.p i).1 ∨ (B.Γ.p c).2 ≤ (B.Γ.p i).2 := by
  have a3 : ∀ v : ℤ × ℤ, advance 3 v = -v.1 := fun v => (adv_xy v).2.2.2.1
  have c2 := P.c2
  have ne := P.neg
  have rh := P.rho
  have en := P.old (B.n - c) (by omega)
  rw [show c + (B.n - c) = B.n by omega] at en
  have en := congrArg Prod.fst en
  dsimp only at en
  have before : ∀ i, i ≤ c → ρ < (B.Γ.p i).1 ∨ (B.Γ.p c).2 ≤ (B.Γ.p i).2 := fun i => by
    induction i with
    | zero => intro _; left; omega
    | succ i ih =>
      intro hi
      by_contra h
      rw [not_or, not_lt, not_le] at h
      obtain ⟨h1, h2⟩ := h
      have ic : i + 1 < c := by
        rcases hi.lt_or_eq with q | q
        · exact q
        · rw [q] at h2; exact absurd h2 (lt_irrefl _)
      have hit : (B.Γ.p (i + 1)).1 ≠ ρ := fun e => P.free (i + 1) ic _ h2 (Prod.ext e rfl)
      have nb := nb_cases (B.Γ.nb (i := i) (by omega))
      rcases ih (by omega) with q | q
      · omega
      · have tg := B.target i (by omega)
        rw [g, a3, a3] at tg
        by_cases w : (B.Γ.p i).1 ≤ (B.Γ.p c).1
        · have e := P.old ((B.Γ.p c).1 - (B.Γ.p i).1).toNat (by omega)
          refine B.Γ.simple i (c + ((B.Γ.p c).1 - (B.Γ.p i).1).toNat) (by omega) (by omega) ?_
          rw [e]; exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
        · omega
  intro i hi
  rcases le_total i c with q | q
  · exact before i q
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le q
    right; rw [P.old j hi]

/-- **no point next to a node on the right of the old board lies in the wedge** -/
theorem wedge_right (g : B.g = 3) (d0 : 0 ≤ B.Γ.D 0 ∧ B.Γ.D 0 ≤ 4) (P : Plan4 n B t a' c ρ) (p0 : 0 ≤ (B.Γ.p 0).1) {V y : ℤ × ℤ} (rV : B.Right V) (s : Star V y) (off : OffP B.Γ y) (far : (B.Γ.p B.n).1 < V.1) (y1 : y.1 ≤ -1) :
    ¬ (y.2 < 3 * (B.Γ.p c).2 ∧ y.1 ≤ 3 * ρ) := by
  rintro ⟨h1, h2⟩
  have fr := wedge_free g P p0
  have tot := up_sum g d0 rV s far fun e => by omega
  have z : ∑ i ∈ range B.n, eg y (B.Γ.p i) (B.Γ.p (i + 1)) = 0 := sum_eq_zero fun i hi => by
    have hi := mem_range.1 hi
    have q : ∀ r : ℤ, 0 ≤ r → r ≤ 3 → (third (B.Γ.p i) (B.Γ.p (i + 1)) r).2 = y.2 → y.1 ≤ (third (B.Γ.p i) (B.Γ.p (i + 1)) r).1 := fun r r0 r3 e => by
      have nb := nb_cases (B.Γ.nb hi)
      have f1 := fr i hi.le
      have f2 := fr (i + 1) hi
      unfold third at e ⊢
      dsimp only at e ⊢
      interval_cases r <;> omega
    unfold eg; rw [cl_zero (q 1 (by norm_num) (by norm_num)) (q 0 (by norm_num) (by norm_num)), cl_zero (q 2 (by norm_num) (by norm_num)) (q 1 (by norm_num) (by norm_num)), cl_zero (q 3 (by norm_num) (by norm_num)) (q 2 (by norm_num) (by norm_num))]; rfl
  have e : ∑ i ∈ range B.n, eg y (B.Γ.p i) (B.Γ.p (i + 1)) = ∑ i ∈ range B.n, (eu y (B.Γ.p i) (B.Γ.p (i + 1)) - (Jw y (tr (B.Γ.p (i + 1))) - Jw y (tr (B.Γ.p i)))) := sum_congr rfl fun i hi => eg_eu (B.Γ.nb (mem_range.1 hi)) (off i (mem_range.1 hi))
  rw [sum_sub_distrib, tot, z, sum_range_sub (fun i => Jw y (tr (B.Γ.p i)))] at e
  have c2 := P.c2
  have en := P.old (B.n - c) (by omega)
  rw [show c + (B.n - c) = B.n by omega] at en
  have en2 := congrArg Prod.snd en
  dsimp only at en2
  have j1 : Jw y (tr (B.Γ.p B.n)) = 1 := by unfold Jw tr; exact if_pos ⟨by dsimp only; omega, by dsimp only; unfold Star at s; omega⟩
  have j0 : Jw y (tr (B.Γ.p 0)) = 0 := by unfold Jw tr; exact if_neg fun h => by have := h.2; dsimp only at this; omega
  rw [j1, j0] at e; norm_num at e

/-- **`MemFree` at the raise to 4** -/
theorem mem_of_plan {A' : Past} (g : B.g = 3) (d0 : 0 ≤ B.Γ.D 0 ∧ B.Γ.D 0 ≤ 4) (back : ∀ i, i < B.a → B.Γ.D i = 1 ∨ B.Γ.D i = 2) (rowA : (B.Γ.p B.a).2 ≤ -1) (le : B.a ≤ a') (col : (B.Γ.p a').1 = 0)
    (wide : ∀ v : ℤ × ℤ, (∀ j, av j v ≤ n + 1) → (B.Γ.p B.n).1 < v.1) (gt : t.g = 4) (base : ∀ i, i < t.a → t.Γ.D i = 4) (e : A'.e = a' - B.a) (p : ∀ i, i ≤ A'.e → A'.p i = B.Γ.p (B.a + i)) (P : Plan4 n B t a' c ρ)
    {V y : ℤ × ℤ} (rV : B.Right V) (rt : t.Right V) (s : Star V y) (nf : ¬ PtFar n y) (y2 : 0 < y.2) (y1 : y.1 ≤ -1) : MemFree A' y := by
  have a3 : ∀ v : ℤ × ℤ, advance 3 v = -v.1 := fun v => (adv_xy v).2.2.2.1
  have c1 := P.c1
  have c2 := P.c2
  have tn := P.tn
  have rh := P.rho
  have a1 := t.a_pos
  have offs : ∀ {T : Board}, T.Right V → OffP T.Γ y := fun {T} r => by
    obtain ⟨y₀, -, -, m₀, W, F⟩ := r
    exact star_off (fun j hj e => F.off m₀ F.lt le_rfl j hj (e.trans F.ends.symm)) s
  have off := offs rV
  have offt := offs rt
  have nV := star_near nf s
  have p0 : 0 ≤ (B.Γ.p 0).1 := by have := B.base a' (by omega); rw [g, a3, a3, col] at this; omega
  have nw := wedge_right g d0 P p0 rV s off (wide V nV) y1
  have tot := up_sum g d0 rV s (wide V nV) fun e => by omega
  have tot6 := up_sum6 gt (base 0 (by omega)) rt s (P.wideT V nV).1 (P.wideT V nV).2
  have E6 : ∑ i ∈ range t.n, eg (rsx y) (rsx (t.Γ.p i)) (rsx (t.Γ.p (i + 1))) = ∑ i ∈ range t.n, (eu y (t.Γ.p i) (t.Γ.p (i + 1)) - (Kw y (tr (t.Γ.p (i + 1))) - Kw y (tr (t.Γ.p i)))) := sum_congr rfl fun i hi => eg_rsx (t.Γ.nb (mem_range.1 hi)) (offt i (mem_range.1 hi))
  rw [tot6, sum_sub_distrib, sum_range_sub (fun i => Kw y (tr (t.Γ.p i)))] at E6
  -- the new base path stands on the column 0
  have bc : ∀ i, i ≤ t.a → (t.Γ.p i).1 = 0 := fun i hi => by
    have pa : (t.Γ.p t.a).1 = 0 := by have := P.same 0 (by omega); rw [Nat.add_zero, Nat.add_zero] at this; rw [this]; exact col
    have go : ∀ d, d ≤ t.a → (t.Γ.p (t.a - d)).1 = 0 := fun d => by
      induction d with
      | zero => intro _; exact pa
      | succ d ih =>
        intro hd
        have st := t.Γ.step (t.a - (d + 1)) (by omega)
        rw [show t.a - (d + 1) + 1 = t.a - d by omega, base _ (by omega)] at st
        have st := congrArg Prod.fst st
        rw [ih (by omega), Prod.fst_add, show (u 4).1 = 0 by decide] at st; omega
    have := go (t.a - i) (by omega); rwa [show t.a - (t.a - i) = i by omega] at this
  have sy : y.1 + y.2 ≥ 3 * ((t.Γ.p t.n).1 + (t.Γ.p t.n).2) + 1 := by have := (P.wideT V nV).1; unfold Star at s; omega
  have k1 : Kw y (tr (t.Γ.p t.n)) = 0 := by unfold Kw tr; exact if_neg fun h => by have := h.2; dsimp only at this; omega
  have k0 : Kw y (tr (t.Γ.p 0)) = 0 := by unfold Kw tr; exact if_neg fun h => by have := h.1; dsimp only at this; rw [bc 0 (Nat.zero_le _)] at this; omega
  rw [k1, k0, sub_self, sub_zero] at E6
  -- the pieces
  have sh : ∑ i ∈ range (c - a'), eu y (B.Γ.p (a' + i)) (B.Γ.p (a' + i + 1)) = 0 := by
    have sp := sum_split (fun i => eu y (t.Γ.p i) (t.Γ.p (i + 1))) (a := t.a) (b := c - a') (c := t.n - (t.a + (c - a'))) (n := t.n) (by omega)
    beta_reduce at sp
    have b0 : ∑ i ∈ range t.a, eu y (t.Γ.p i) (t.Γ.p (i + 1)) = 0 := sum_eq_zero fun i hi => eu_zero fun r r0 r3 e => by
      have hi := mem_range.1 hi
      have q1 := bc i hi.le
      have q2 := bc (i + 1) hi
      unfold third at e; dsimp only at e; rw [q1, q2] at e; exfalso; omega
    have n0 : ∑ i ∈ range (t.n - (t.a + (c - a'))), eu y (t.Γ.p (t.a + (c - a' + i))) (t.Γ.p (t.a + (c - a' + i) + 1)) = 0 := sum_eq_zero fun i hi => eu_zero fun r r0 r3 e => by
      have hi := mem_range.1 hi
      have q2 := P.new (i + 1) (by omega) (by omega)
      rw [show t.a + (c - a') + (i + 1) = t.a + (c - a' + i) + 1 by ring] at q2
      have q1 : (t.Γ.p (t.a + (c - a' + i))).1 ≤ ρ ∧ (t.Γ.p (t.a + (c - a' + i))).2 = (B.Γ.p c).2 - i := by
        rcases Nat.eq_zero_or_pos i with rfl | i1
        · have := P.same (c - a') (by omega)
          rw [show a' + (c - a') = c by omega] at this
          rw [Nat.add_zero, this]; constructor
          · omega
          · simp
        · have := P.new i i1 (by omega)
          rw [show t.a + (c - a') + i = t.a + (c - a' + i) by ring] at this
          rw [this]; exact ⟨le_rfl, rfl⟩
      obtain ⟨q1, q3⟩ := q1
      unfold third at e ⊢
      rw [q2] at e ⊢
      dsimp only at e ⊢
      rw [q3]
      push_cast
      by_contra h
      refine nw ?_
      interval_cases r <;> constructor <;> omega
    have cg : ∑ i ∈ range (c - a'), eu y (t.Γ.p (t.a + i)) (t.Γ.p (t.a + i + 1)) = ∑ i ∈ range (c - a'), eu y (B.Γ.p (a' + i)) (B.Γ.p (a' + i + 1)) := sum_congr rfl fun i hi => by
      have hi := mem_range.1 hi
      rw [P.same i (by omega), show t.a + i + 1 = t.a + (i + 1) by ring, P.same (i + 1) (by omega), show a' + (i + 1) = a' + i + 1 by ring]
    linarith
  have me : ∑ i ∈ range (a' - B.a), eu y (B.Γ.p (B.a + i)) (B.Γ.p (B.a + i + 1)) = 0 := by
    have sp := sum_split (fun i => eu y (B.Γ.p i) (B.Γ.p (i + 1))) (a := B.a) (b := a' - B.a) (c := (c - a') + (B.n - c)) (n := B.n) (by omega)
    beta_reduce at sp
    rw [sum_range_add (fun i => eu y (B.Γ.p (B.a + (a' - B.a + i))) (B.Γ.p (B.a + (a' - B.a + i) + 1)))] at sp
    have b0 : ∑ i ∈ range B.a, eu y (B.Γ.p i) (B.Γ.p (i + 1)) = 0 := sum_eq_zero fun i hi => eu_zero fun r r0 r3 _ => by
      have hi := mem_range.1 hi
      have q1 := base_rows back (B.a - i) (by omega)
      have q2 := base_rows back (B.a - (i + 1)) (by omega)
      rw [show B.a - (B.a - i) = i by omega] at q1
      rw [show B.a - (B.a - (i + 1)) = i + 1 by omega] at q2
      unfold third; dsimp only; interval_cases r <;> omega
    have s0 : ∑ i ∈ range (c - a'), eu y (B.Γ.p (B.a + (a' - B.a + i))) (B.Γ.p (B.a + (a' - B.a + i) + 1)) = 0 := by
      rw [← sh]; exact sum_congr rfl fun i _ => by rw [show B.a + (a' - B.a + i) = a' + i by omega]
    have o0 : ∑ i ∈ range (B.n - c), eu y (B.Γ.p (B.a + (a' - B.a + (c - a' + i)))) (B.Γ.p (B.a + (a' - B.a + (c - a' + i)) + 1)) = 0 := sum_eq_zero fun i hi => eu_zero fun r r0 r3 e => by
      have hi := mem_range.1 hi
      have q1 := P.old i (by omega)
      have q2 := P.old (i + 1) (by omega)
      rw [show B.a + (a' - B.a + (c - a' + i)) = c + i by omega, show c + i + 1 = c + (i + 1) by ring, q1, q2] at e ⊢
      unfold third at e ⊢
      dsimp only at e ⊢
      push_cast at e ⊢
      by_contra h
      refine nw ?_
      interval_cases r <;> constructor <;> omega
    linarith
  refine ⟨fun i hi r r0 r3 => ?_, ?_⟩
  · rw [p i hi.le, p (i + 1) hi]; exact off (B.a + i) (by omega) r r0 r3
  · rw [e, sum_congr rfl fun i hi => show eg y (A'.p i) (A'.p (i + 1)) = eu y (B.Γ.p (B.a + i)) (B.Γ.p (B.a + i + 1)) - (Jw y (tr (B.Γ.p (B.a + (i + 1)))) - Jw y (tr (B.Γ.p (B.a + i)))) by
      have hi := mem_range.1 hi
      rw [p i (by omega), p (i + 1) (by omega)]
      exact eg_eu (B.Γ.nb (i := B.a + i) (by omega)) (off (B.a + i) (by omega)), sum_sub_distrib, me, sum_range_sub (fun i => Jw y (tr (B.Γ.p (B.a + i)))), show B.a + (a' - B.a) = a' by omega, Nat.add_zero]
    have j1 : Jw y (tr (B.Γ.p a')) = 0 := by unfold Jw tr; exact if_neg fun h => by have := h.2; dsimp only at this; omega
    have j0 : Jw y (tr (B.Γ.p B.a)) = 0 := by unfold Jw tr; exact if_neg fun h => by have := h.1; dsimp only at this; omega
    rw [j1, j0]; norm_num

end KagomeFront

#print axioms KagomeFront.wedge_free
#print axioms KagomeFront.wedge_right
#print axioms KagomeFront.mem_of_plan
