/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.TurnE
import KagomeFront.Raise4All

/-! # The field `turn` and `LeftW` for line A, without premises (joining file, 1 January 2027)

**Order of the constants** (`TurnEAt`, `LeftW`, `circuit_line`): `f₁`, `w`, then `J`, `J₀`, `δ`, `c₂`, then `lam`, then `p_s`, `p_c`, then the depth `n`, then the line `K'`.  Each inequality below is a LOWER bound on a constant that is chosen later than all others in it:
`0 ≤ J` (and `2 η ≤ J` for the other fields); `12 ≤ lam`, `w + 6 ≤ lam`; `farL lam = 2^20 (lam + 73) ≤ n`.  So nothing can contradict itself: `numbers_all` derives all inequalities from these, `constants_together` says that they hold together with ANY further lower bounds in this order (the bounds of the trees, of `LegalisesG` and of `circuit_real` are of this kind), `tuple_ex` is one explicit tuple.
* `turnE_at`: `TurnEAt` for every line of the paper (`raiseB`, `ends_left_raise_five`, `turnE_of_raise`); `turnE`: line A.
* **`leftW_lA : LeftW lA`**, no premise. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

/-- every inequality between the constants that the raises, the last move, the unit and the start ask for -/
def NumbersFit (η J K₃ δ c₂ ps pc n : ℝ) (lam : ℕ) (w : ℤ) : Prop :=
  Room (cst η J K₃ δ c₂ lam ps pc n) (14 * η) (wideL lam) ∧ 0 ≤ K₃ ∧ 14 * η ≤ η * wideL lam ∧ 8 + 14 * η ≤ lam + 14 * η + 16 ∧ 32 ≤ n / 1048576 ∧ ((w + 6 : ℤ) : ℝ) + 2 ≤ n / 1048576 ∧ ((w + 6 : ℤ) : ℝ) ≤ lam + 14 * η + 16 ∧
    30 * 1048576 ≤ n ∧ 73 * 1048576 ≤ n ∧ 4 * wideL lam + 8 ≤ n ∧ w + 6 ≤ lam

theorem numbers_all {η J K₃ δ c₂ ps pc n : ℝ} {lam : ℕ} {w : ℤ} (e1 : 1 ≤ η) (e6 : η ≤ 1000000) (j0 : 0 ≤ J) (k3 : 0 ≤ K₃) (w0 : 0 ≤ w) (wl : w + 6 ≤ lam) (hn : farL lam ≤ n) : NumbersFit η J K₃ δ c₂ ps pc n lam w := by
  obtain ⟨r1, r2, r3, r4⟩ := relations e1 lam
  obtain ⟨-, a2, a3, -⟩ := consts e1 e6 hn w0 wl
  have l0 : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
  have q : 1048576 * ((lam : ℝ) + 73) ≤ n := hn
  exact ⟨room_cst e1 j0 hn, k3, r1, r2, by rw [le_div_iff₀ (by norm_num)]; linarith, a2, a3, by linarith, by linarith, r3.trans hn, wl⟩

/-- **no hidden contradiction**: whatever lower bounds `J₁`, `L`, `N` (each may depend on the constants chosen before it) and whatever `δ`, `c₂` are asked for, there are constants that satisfy them and all inequalities of `NumbersFit` -/
theorem constants_together {η : ℝ} (e1 : 1 ≤ η) (e6 : η ≤ 1000000) {w : ℤ} (w0 : 0 ≤ w) (J₁ : ℝ) (J₀ : ℕ) (d e : ℝ → ℝ) (L : ℝ → ℕ) (ps pc : ℕ → ℝ) (N : ℝ → ℕ → ℝ) :
    ∃ (J : ℝ) (lam : ℕ) (n : ℝ), J₁ ≤ J ∧ 2 * η ≤ J ∧ L J ≤ lam ∧ 12 ≤ lam ∧ N J lam ≤ n ∧ NumbersFit η J J₀ (d J) (e J) (ps lam) (pc lam) n lam w := by
  obtain ⟨J, hJ⟩ : ∃ J, J = max J₁ (2 * η) := ⟨_, rfl⟩
  obtain ⟨lam, hl⟩ : ∃ l, l = max (L J) (max 12 (w + 6).toNat) := ⟨_, rfl⟩
  have j2 : 2 * η ≤ J := hJ ▸ le_max_right _ _
  exact ⟨J, lam, max (N J lam) (farL lam), hJ ▸ le_max_left _ _, j2, by omega, by omega, le_max_left _ _, numbers_all e1 e6 (by linarith) (Nat.cast_nonneg _) w0 (by omega) (le_max_right _ _)⟩

/-- one explicit tuple for line A: `η = 616177`, `w = 1`, `J = 2 η`, `J₀ = 0`, `lam = 12`, `f₁ = 1/2`, `n = 2^27`; `δ`, `c₂` are free.  The constants of the theorem are larger (`J`, `J₀` from the trees, `lam` from `circuit_real`) -/
theorem tuple_ex (δ c₂ : ℝ) : NumbersFit 616177 1232354 0 δ c₂ ((1 - 1 / 2) ^ (3 * 12)) (pcF (1 / 2)) 134217728 12 1 :=
  numbers_all (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by change (1048576 : ℝ) * (((12 : ℕ) : ℝ) + 73) ≤ 134217728; norm_num)

/-- **the field `turn` for `InvE`**, no premise -/
theorem turnE_at {ℓ : Gen.Line} (Fl : ℓ.Full) (Up : ℓ.Upper) (Ab : ℓ.Above) (e6 : ℓ.eta ≤ 1000000) : TurnEAt ℓ := by
  intro f₁ _ _ _ w
  have e1 : (1 : ℝ) ≤ ℓ.eta := by exact_mod_cast Fl.pos
  have e6' : (ℓ.eta : ℝ) ≤ 1000000 := by exact_mod_cast e6
  refine ⟨0, fun J J₀ δ c₂ j0 _ _ => ⟨(w + 6).toNat, fun lam hl _ => ⟨farL lam, fun n hn x k => ?_⟩⟩⟩
  obtain ⟨Rm, k3, r1, r2, big, a2, a3, h30, -⟩ := numbers_all (δ := δ) (c₂ := c₂) (ps := (1 - f₁) ^ (3 * lam)) (pc := pcF f₁) e1 e6' j0 (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀) k.w0 (by omega : w + 6 ≤ lam) hn
  exact turnE_of_raise (fun s t p4 R col M => ends_left_raise_five h30 k s t p4 R col M) (raiseB (fareG Fl Up Ab) Rm rfl le_rfl k3 r1 r2 k big a2 a3)

/-- line A -/
theorem turnE : TurnE := turnE_at Gen.fulllA Gen.upperlA aboveA (by rw [numerals.2.2.1]; norm_num)

/-- **all fields of the walk for line A**, no premise -/
theorem leftW_lA : LeftW Gen.lA := leftW_of_turnE turnE

end KagomeFront

#print axioms KagomeFront.constants_together
#print axioms KagomeFront.tuple_ex
#print axioms KagomeFront.turnE_at
#print axioms KagomeFront.leftW_lA
