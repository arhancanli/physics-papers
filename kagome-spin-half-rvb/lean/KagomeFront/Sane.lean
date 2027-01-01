/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Assembled

/-! # Sanity: the hypotheses `Holes` of the assembled theorem can be satisfied

`oneModel`: a model with one state and one ratio; every coin is real there.  **`sane`**: with it `Holes` holds for the law `lawF` of a line itself (nothing on top), and start states exist at every place `A` of `K'`; assumed: `LastF` (step (f) for `lawF`).
WARNING: in `lawF` a state of phase 7 is empty, and in `oneModel` the conclusion of `circuit_line` is trivial.  So this shows that the hypotheses do not contradict each other, and NOTHING about the real model or about `lawK`, `lawO`. -/

namespace KagomeFront

open Pic Cost

/-- one state, one ratio -/
def oneModel : Ensemble where
  St := Unit
  Step := Unit
  R _ := {1}
  cut _ _ := ()
  lose _ _ := ()
  Tries _ _ f := 0 ≤ f ∧ f ≤ 1
  unit _ _ _ h := h
  split _ _ f _ x hx := ⟨1, rfl, 1, rfl, by have e : x = 1 := hx; rw [e]; ring⟩

theorem one_osc (u : oneModel.St) {d : ℝ} (h : 0 ≤ d) : oneModel.Osc u d := fun x hx y hy => by
  have e : x = 1 := hx
  have e' : y = 1 := hy
  rw [e, e', sub_self, abs_zero]; exact h

theorem one_real {S ι : Type*} [Fintype ι] (C : Coins S ι) (s : S) : oneModel.RealAt C (fun _ => Set.univ) s := fun d h u _ => by
  refine one_osc u (Finset.sum_nonneg fun i _ => ?_)
  rcases (C.p_nonneg s i).eq_or_lt with e | e
  · rw [← e, zero_mul]
  · have q := h i e () trivial 1 rfl 1 rfl
    rw [sub_self, abs_zero] at q
    exact mul_nonneg e.le q

theorem one_run : ∀ (fs : List ℝ) (u : oneModel.St), (∀ f ∈ fs, 0 ≤ f ∧ f ≤ 1) → ∃ ws ls v, oneModel.Run u ws fs ls v
  | [], u, _ => ⟨[], [], u, by simp [Ensemble.Run]⟩
  | f :: fs, u, h => by
    obtain ⟨ws, ls, v, r⟩ := one_run fs () fun g hg => h g (List.mem_cons_of_mem _ hg)
    refine ⟨() :: ws, () :: ls, v, ?_⟩
    simp only [Ensemble.Run]
    exact ⟨h f List.mem_cons_self, ls, rfl, r⟩

/-- **`Holes` can be satisfied, and start states exist.**  Assumed: `LastF`. -/
theorem sane {ℓ : Gen.Line} (Fl : ℓ.Full) (U : ℓ.Upper) (Ab : ℓ.Above) {J K₃ δ c₂ ps pc n : ℝ} {lam : ℕ} (j0 : 0 ≤ J) (l3 : 3 ≤ lam) (p1 : 0 ≤ ps) (p2 : ps ≤ 1) (p4 : pc ≤ 1) (hn : farL lam ≤ n)
    (hl : LastF (costG ℓ) (cst ℓ.eta J K₃ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) (Fin 7)) :
    Holes ℓ (fun _ _ _ _ _ _ => True) (cst ℓ.eta J K₃ δ c₂ lam ps pc n) (wideL lam) (lawF (costG ℓ) n) oneModel (fun _ => Set.univ) 1 (fun _ _ _ _ _ => True) ∧
      ∀ i i' : ℕ, |(i : ℝ) - i'| ≤ lam + 14 * ℓ.eta + 16 → (∀ j, |av j ((i' : ℤ), -(i : ℤ) - i')| ≤ n / 4) →
        ∃ t : State (cst ℓ.eta J K₃ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) n), t.start ∧ t.ph = 0 ∧ t.B.Γ.p t.B.a = ((i' : ℤ), -(i : ℤ) - i') := by
  classical
  have P := fareG Fl U Ab
  have e1 : (1 : ℝ) ≤ ℓ.eta := by exact_mod_cast Fl.pos
  have l0 : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
  have Rm : Room (cst ℓ.eta J K₃ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) := room_cst e1 j0 hn
  obtain ⟨r1, r2, r3, r4⟩ := relations e1 lam
  have k2 : (0 : ℝ) ≤ lam + 14 * ℓ.eta + 16 := by linarith
  refine ⟨{ unit := ?_, runs := ?_, turned := ?_, begins := ?_, fails := ?_, last := ?_, close := ?_, osc := fun _ u _ => one_osc u zero_le_one, shut := fun _ _ u _ => one_osc u le_rfl },
    fun i i' hi hs => lawF_start (c := cst ℓ.eta J K₃ δ c₂ lam ps pc n) hi hs⟩
  · intro h C s a1 a2 a3 a4 a5
    obtain ⟨D, u1, u2, u3, l, T, N, S, -, co, -⟩ := h C s a1 a2 a3 a4 a5
    exact ⟨D, u1, u2, u3, l, T, N, S, co, fun _ _ => trivial⟩
  · intro s l T N _ _ _ t _ _ u _
    obtain ⟨-, q1, -⟩ := probs_sumG Fl.toGood (unitK ⟨true, l, 0⟩ N)
    obtain ⟨ws, ls, v, r⟩ := one_run ((Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).map (fun f : ℕ => (f : ℝ) / 10000)) u fun g hg => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg
      have e : (f : ℝ) ≤ 10000 := by exact_mod_cast le_of_full _ q1 f hf
      exact ⟨by change (0 : ℝ) ≤ (f : ℝ) / 10000; positivity, by change (f : ℝ) / 10000 ≤ 1; rw [div_le_one (by norm_num)]; exact e⟩
    exact ⟨ws, ls, v, r, fun _ _ => Set.mem_univ _, Set.mem_univ _⟩
  · intro h C s a1 a2 a3 a4 a5 a6 a7 a8
    obtain ⟨D, hD⟩ := h C s a1 a2 a3 a4 a5 a6 a7 a8
    exact ⟨D, fun i => ⟨hD i, subset_rfl⟩⟩
  · intro _ C s st p0
    obtain ⟨_, _, t, t', D, _, q1, q2, _, _, _, _, q6, q7, q8, b1, b2⟩ := begins_f P Rm rfl le_rfl le_rfl l3 (by change (lam : ℝ) ≤ lam + 14; linarith) (r3.trans hn) p1 p2 (up := 0) (by push_cast; exact k2) C s st p0
    refine ⟨D, b1, fun j => ?_, fun _ => one_real D s⟩
    by_cases j6 : j = 6
    · exact Or.inl (by rw [j6, q6]; exact q8)
    · exact (b2 j).imp id fun q => ⟨q.1, by rw [q7 j j6]; exact q2, q.2⟩
  · intro _ C s fa
    have p0 : s.ph = 0 := fa.1
    obtain ⟨i, i', e, d⟩ := s.below (by omega)
    obtain ⟨t, t1, t2, t3⟩ := lawF_start (f := costG ℓ) (c := cst ℓ.eta J K₃ δ c₂ lam ps pc n) (K := 14 * (ℓ.eta : ℝ)) (Kf := wideL lam) (d p0) (fun j => by rw [← e]; exact s.legal.1 (Or.inr p0) j)
    refine ⟨⟨fun _ i => if i = 6 then 1 else 0, fun _ _ => t, fun _ i => by split_ifs <;> norm_num, fun _ => by simp⟩, fun _ => ⟨t1, t2, ?_, ?_, subset_rfl⟩⟩
    · change av 0 (s.B.Γ.p s.B.a) - (lam + 14 * (ℓ.eta : ℝ) + 16) * (s.clock + 1) ≤ av 0 (t.B.Γ.p t.B.a)
      rw [t3, e]
      have : (0 : ℝ) ≤ (lam + 14 * (ℓ.eta : ℝ) + 16) * (s.clock + 1) := mul_nonneg k2 (by positivity)
      linarith
    · refine le_of_eq ?_
      change av 0 (t.B.Γ.p t.B.a) = av 0 (s.B.Γ.p s.B.a)
      rw [t3, e]
  · intro C s a1 a2 a3 a4 a5 a6 a7
    obtain ⟨D, hD⟩ := hl C s a1 a2 a3 a4 a5 a6 a7
    exact ⟨D, fun i => ⟨hD i, subset_rfl⟩⟩
  · intro C s p6 ns _ _ _ _
    let t : State (cst ℓ.eta J K₃ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) n) :=
      { s with
        ph := 7, start := False
        dir_eq := by have e := s.dir_eq; rw [if_neg (by omega)] at e; simpa using e
        below := fun h => absurd h (by norm_num)
        above := fun _ h => absurd h (by norm_num)
        cost_ge := fun _ h => absurd h (by norm_num)
        cost_last := fun _ h => absurd h (by norm_num)
        late_of := fun h => absurd h (by norm_num)
        tag_le := fun i a b => (s.tag_le i a b).trans (by omega)
        legal := ⟨fun h => absurd h (by simp), fun _ h => absurd h (by norm_num)⟩
        fresh := fun h => absurd h (by norm_num) }
    refine ⟨⟨fun _ i => if i = 6 then 1 else 0, fun _ _ => t, fun _ i => by split_ifs <;> norm_num, fun _ => by simp⟩, Or.inr ⟨fun i => ⟨?_, Or.inl rfl⟩, ?_⟩, fun _ _ h => h, one_real _ s⟩
    · change s.V - s.V ≤ J
      rw [sub_self]; exact j0
    · refine p4.trans (le_of_eq ?_)
      unfold Coins.chance
      first
        | simp [ruleOf, t]
        | (simp only [ruleOf]; rw [Finset.sum_congr rfl (fun i _ => if_pos (rfl : t.ph = 7))]; simp)

end KagomeFront

#print axioms KagomeFront.sane
