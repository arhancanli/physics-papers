/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.AssembledI
import KagomeFront.Sane

/-! # The hypotheses of the assembled theorem can be satisfied, for the ONE law and without any assumption

`left_one`: for the model with one state and one ratio (`oneModel`: every step may be tried with every loss probability between 0 and 1) and for EVERY invariant that holds when nothing is lost, `Left` holds for every line; `K'`: `x j = (j + 1) / 2`.  So `Holes`, `Fills`, `Left` do not contradict each other, and the
walk exists: it begins, goes round and closes.  WARNING: the conclusion is trivial in this model, and phase 7 is reached with the arm `hexP`, which has nothing to do with the arm of the state before: that the arm of phase 7 is cut is asked by the states of the model that fit (`shut_I`), and here every state fits.  Nothing is shown about the real model. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Pic Cost

/-- the six neighbours of `e_0` -/
def hexP : ℕ → ℤ × ℤ
  | 0 => (0, -1)
  | 1 => (1, -1)
  | 2 => (1, 0)
  | 3 => (0, 1)
  | 4 => (-1, 1)
  | 5 => (-1, 0)
  | _ => (0, -1)

theorem hex_surrounds (x : ℕ → ℤ) {n : ℝ} (hn : 1 ≤ n) : Surrounds (fineCut (cutBy x hexP 6)) ∅ (3 * n) (3 * 6) (fineP hexP) := by
  refine fine_surrounds (n := n) (M := 6) (q := hexP) ⟨rfl, fun i hi => ⟨⟨(i : ℤ), ?_⟩, Or.inl (Or.inr ⟨i, hi, rfl, rfl⟩)⟩, ?_, fun i hi => ?_, fun i hi j => ?_, fun z hz => hz.elim⟩ (fun z hz => hz.elim)
  · interval_cases i <;> first | decide | simp [hexP, u, ux, uy]
  · first | decide | simp [wind, Finset.sum_range_succ, cross, hexP]
  · interval_cases i <;> decide
  · have : advance j (hexP i) ≤ 1 := by
      change adv j (hexP i).1 (hexP i).2 ≤ 1
      unfold adv
      interval_cases i <;> simp only [hexP] <;> split_ifs <;> norm_num
    unfold av
    exact le_trans (by exact_mod_cast this) hn

variable {c : Params} {K Kf : ℝ} {Λ Λ' : Law} {x : ℕ → ℤ} {w W : ℤ} {I : Inv} {ℓ : Gen.Line} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop}

theorem close_one (hn : 1 ≤ c.n) (J0 : 0 ≤ c.J) (pc1 : c.pc ≤ 1) : CloseR c K Kf (lawI c K Kf Λ x W I) oneModel (fun _ => Set.univ) := by
  intro C s p6 ns _ _ _ _
  let t : State c K Kf (lawI c K Kf Λ x W I) := s.closedI p6 hexP 6 ∅ ⟨3 * 6, fineP hexP, hex_surrounds x hn⟩
  refine ⟨Coins.to t, Or.inr ⟨fun i => ⟨?_, Or.inl rfl⟩, ?_⟩, fun _ _ h => h, one_real _ s⟩
  · change s.V - s.V ≤ c.J
    rw [sub_self]; exact J0
  · refine pc1.trans (le_of_eq ?_)
    unfold Coins.chance
    exact ((Coins.to t).p_sum s).symm.trans (Finset.sum_congr rfl fun i _ => (if_pos (show (fun t' : State c K Kf (lawI c K Kf Λ x W I) => t'.ph = 7) ((ruleOf (Coins.to t)).next s i) from rfl)).symm)

theorem runs_one (Fl : ℓ.Full) {Tr} : RunsU c K Kf (lawI c K Kf Λ x W I) oneModel (fun _ => Set.univ) ℓ Tr := by
  intro s l T N _ _ _ t _ _ u _
  obtain ⟨-, q1, -⟩ := probs_sumG Fl.toGood (unitK ⟨true, l, 0⟩ N)
  obtain ⟨ws, ls, v, r⟩ := one_run ((Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).map (fun f : ℕ => (f : ℝ) / 10000)) u fun g hg => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg
    have e : (f : ℝ) ≤ 10000 := by exact_mod_cast le_of_full _ q1 f hf
    exact ⟨by change (0 : ℝ) ≤ (f : ℝ) / 10000; positivity, by change (f : ℝ) / 10000 ≤ 1; rw [div_le_one (by norm_num)]; exact e⟩
  exact ⟨ws, ls, v, r, fun _ _ => Set.mem_univ _, Set.mem_univ _⟩

theorem keep_empty (h : ∀ ph A B, I ph A B ∅) : Keep c K Kf Λ x W I (fun _ => ∅) Q where
  first := fun s t _ _ _ _ _ _ e => by rw [e]; exact h _ _ _
  ahead := fun s t _ _ _ _ _ _ e => by rw [e]; exact h _ _ _
  loss := fun s t _ _ _ _ _ _ _ _ _ _ _ _ e => by rw [e]; exact h _ _ _
  turn := fun s t _ _ _ _ _ _ e => by rw [e]; exact h _ _ _
  last := fun s t _ _ _ _ _ _ e => by rw [e]; exact h _ _ _

theorem zok_one (ps0 : 0 < c.ps) (ps1 : c.ps < 1) {up : ℕ} {pick} : Zok c K Kf Λ x W I (fun _ => ∅) oneModel (fun _ => Set.univ) 1 up pick where
  turn := fun _ _ _ _ _ _ _ _ => Set.subset_univ _
  last := fun _ _ _ _ _ _ _ _ => Set.subset_univ _
  fail := fun _ _ _ _ _ _ _ => Set.subset_univ _
  begin_ := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u _ => by
    obtain ⟨ws, ls, v, r⟩ := one_run [1 - c.ps] u fun g hg => by
      rw [List.mem_singleton] at hg
      subst hg
      constructor <;> linarith
    exact ⟨ws, [1 - c.ps], ls, v, r, by simp, fun _ _ => Set.mem_univ _, Set.mem_univ _⟩
  osc := fun _ u _ => one_osc u zero_le_one
  shut := fun _ _ u _ => one_osc u le_rfl

/-- `K'` straight down -/
theorem kline_half : KLine (fun j => ((j : ℤ) + 1) / 2) 1 := ⟨by norm_num, fun j => by push_cast; omega, fun j => by constructor <;> omega⟩

/-- **(3) What is left can be satisfied**, for every line, every set of places, every invariant that holds when nothing is lost; no assumption. -/
theorem left_one (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) (e6 : ℓ.eta ≤ 1000000) (h0 : ∀ ph A B, I ph A B ∅) {P : Type*} (dep : P → ℝ) : Left ℓ dep (fun _ => {1}) 1 := by
  have e1 : (1 : ℝ) ≤ ℓ.eta := by exact_mod_cast Fl.pos
  have e6' : (ℓ.eta : ℝ) ≤ 1000000 := by exact_mod_cast e6
  refine ⟨_, legalises_trueG Fl Mo, 1, 0, fun J J₀ δ c₂ hJ _ _ => ⟨7, fun lam hl => ⟨1 / 2, 1, farL lam, 0, by norm_num, by norm_num, by norm_num, le_rfl, by push_cast; positivity, fun p hp => ?_⟩⟩⟩
  have wl : (1 : ℤ) + 6 ≤ lam := by omega
  obtain ⟨a1, -, -, a4, -, -, -, a8⟩ := consts e1 e6' hp (by norm_num : (0 : ℤ) ≤ 1) wl
  have Rm : Room (cstL ℓ J J₀ δ c₂ lam (1 / 2) 1 (dep p)) (14 * (ℓ.eta : ℝ)) (wideL lam) := room_cst e1 hJ hp
  obtain ⟨pick, pk⟩ := exists_pick (c := cstL ℓ J J₀ δ c₂ lam (1 / 2) 1 (dep p)) (f := costG ℓ) (W := 1 + 6) (I := I) Rm kline_half a4 a8
  have n1 : 1 ≤ dep p := by rw [le_div_iff₀ (by norm_num)] at a1; linarith
  exact ⟨_, I, fun _ => ∅, oneModel, fun _ => Set.univ, pick, kline_half, keep_empty h0, zok_one (by change (0 : ℝ) < 1 / 2; norm_num) (by change (1 / 2 : ℝ) < 1; norm_num), pk, runs_one Fl, close_one n1 hJ le_rfl, fun _ _ _ _ _ _ => ⟨(), Set.mem_univ _, subset_rfl⟩⟩

/-- for the lines A, B, C -/
theorem left_one_ABC (h0 : ∀ ph A B, I ph A B ∅) {P : Type*} (dep : P → ℝ) : Left Gen.lA dep (fun _ => {1}) 1 ∧ Left Gen.lineB dep (fun _ => {1}) 1 ∧ Left Gen.lineC dep (fun _ => {1}) 1 :=
  ⟨left_one Gen.fulllA monoA (by rw [numerals.2.2.1]; norm_num) h0 dep, left_one Gen.fullB monoB (by rw [numerals.2.2.2.1]; norm_num) h0 dep, left_one Gen.fullC monoC (by rw [numerals.2.2.2.2]; norm_num) h0 dep⟩

end KagomeFront

#print axioms KagomeFront.left_one
#print axioms KagomeFront.left_one_ABC
