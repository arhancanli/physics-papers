/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.Law
import KagomeFront.Real

/-! # Step (a): a try begins, for every line

`begins_f`: from a start in phase 0 the first `lam` edges of the ray in the direction `0` are cut with the probability `ps`; the board is then `Sound` with one ray, `T = 0`, `N = 3`.  After a loss the next start is `up` double steps nearer to `e₀`.
`BeginsF` (and `BeginsA`) as written asks for `ph = 0` in every state with `start`, but the law does not say it: the statement was FALSE.  Here `ph = 0` is a premise.
Near `e₀` the state after these edges may be `late`; the board is `Ready`, so the law asks for `turn` (`fresh_turn` against `fresh_state`). -/

namespace KagomeFront

open Pic

section

variable {c : Params} {K Kf : ℝ} {Λ : Law} {ι : Type*} [Fintype ι] (h : Room c K Kf)

include h

/-- `fresh_state` with `turn` as soon as `late` holds, and with the length of the plan -/
theorem fresh_turn {i i' : ℕ} (hi : |(i : ℝ) - i'| ≤ c.K₂) (l1 : 1 ≤ c.lam) (lf : (c.lam : ℝ) ≤ Kf) (sm : ∀ j, -c.n + c.lam ≤ av j ((i' : ℤ), -(i : ℤ) - i')) :
    ∃ B' : Board, B'.Γ.p B'.a = ((i' : ℤ), -(i : ℤ) - i') ∧ B'.g = 0 ∧ B'.a + c.lam = B'.o ∧ (∀ k, B'.Γ.D k = 0) ∧ B'.Tagged (fun _ => 0) ∧ c.n ≤ (B'.n : ℝ) - B'.o ∧ ∀ (V' : ℝ) (late' : Prop) (mk : Λ.Mark),
      c.η * ((B'.n : ℝ) - B'.o) ≤ V' + K → V' ≤ c.η * ((B'.n : ℝ) - B'.o) + K → V' ≤ c.η * ((B'.n : ℝ) - B'.o) + c.K₀ →
        (late' ↔ 2 * av (-1) (B'.Γ.p B'.o) ≤ av 0 (B'.Γ.p B'.o)) → Λ.legal 0 0 False late' late' V' B' (fun _ => 0) mk →
        ∃ t : State c K Kf Λ, t.B = B' ∧ t.V = V' ∧ Under t ∧ ∀ (C : Coins (State c K Kf Λ) ι) (s : State c K Kf Λ), s.B.Γ.p s.B.a = ((i' : ℤ), -(i : ℤ) - i') → (ruleOf C).Fresh c s t := by
  obtain ⟨M, hM⟩ := exists_nat_ge c.n
  obtain ⟨B, hB⟩ : ∃ B, B = Board.straight ((i' : ℤ), -(i : ℤ) - i') 1 (1 + c.lam) (1 + c.lam + (M + 1)) le_rfl (by omega) (by omega) := ⟨_, rfl⟩
  have bg : B.g = 0 := by rw [hB]; rfl
  have ba : B.a = 1 := by rw [hB]; rfl
  have bo : B.o = 1 + c.lam := by rw [hB]; rfl
  have bn : B.n = 1 + c.lam + (M + 1) := by rw [hB]; rfl
  have bD : ∀ k, B.Γ.D k = 0 := fun k => by rw [hB]; rfl
  have bp : ∀ k, B.Γ.p k = ((i' : ℤ) + (k : ℤ) - ((1 : ℕ) : ℤ), -(i : ℤ) - i') := fun k => by rw [hB]; rfl
  clear hB
  have foot : B.Γ.p B.a = ((i' : ℤ), -(i : ℤ) - i') := by
    rw [bp, ba]; apply Prod.ext
    · change (i' : ℤ) + ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = i'; ring
    · rfl
  have a0 : ∀ k, advance 0 (B.Γ.p k) = (i' : ℤ) + k - 1 := fun k => by rw [bp, (adv_xy _).1]; push_cast; ring
  have top : B.top = (i' : ℤ) + c.lam := by
    obtain ⟨k, k1, k2, k3⟩ := B.top_at
    have k4 := B.le_top B.a_le le_rfl
    rw [bg, a0] at k3 k4
    rw [bo] at k2 k4
    push_cast at k4
    omega
  have rr : B.rr = (M : ℤ) + 1 := by
    have : B.rr = advance B.g (B.Γ.p B.n) - B.top := rfl
    rw [this, bg, a0, top, bn]; push_cast; ring
  have len : (B.n : ℝ) - B.o = (M : ℝ) + 1 := by rw [bn, bo]; push_cast; ring
  have near : ∀ k, B.a ≤ k → k ≤ B.o → ∀ j, |av j (B.Γ.p k) - av j (B.Γ.p B.a)| ≤ c.lam := fun k k1 k2 j => B.Γ.near j k1 (by omega) (by have := B.o_lt; omega)
  have near' : ∀ k, B.a ≤ k → k ≤ B.o → ∀ j, |av j (B.Γ.p k) - av j (B.Γ.p B.o)| ≤ c.lam := fun k k1 k2 j => by
    rw [abs_sub_comm]; exact B.Γ.near j k2 (by omega) B.o_lt.le
  have hf := h.K₂
  refine ⟨B, foot, bg, by omega, bD, fun k _ _ => Or.inl (by rw [bD]; exact le_rfl), by rw [len]; linarith, fun V' late' mk v1 v2 v3 hl leg => ?_⟩
  refine ⟨⟨0, 0, False, late', late', V', B, fun _ => 0, by rw [bg]; rfl, fun _ => ⟨i, i', foot, fun _ => hi⟩, fun p _ => by omega, fun _ _ => v1, fun _ _ _ => v2, fun _ _ x => ?_,
    id, fun _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, mk, leg, fun _ _ _ k k1 k2 => ⟨rfl, fun j => (near' k k1 k2 j).trans lf⟩⟩, rfl, rfl, ?_, fun C s hs => ?_⟩
  · refine hl.mpr ?_
    rw [bg] at x; exact x
  · refine ⟨fun _ k _ => bD k, fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_, fun k k1 k2 j => ?_⟩
    · change 1 ≤ 0 at p; omega
    · change 4 ≤ 0 at p; omega
    · change 1 ≤ 0 at p; omega
    · change 4 ≤ 0 at p; omega
    · change -c.n ≤ av j (B.Γ.p k)
      have q := (abs_le.mp (near k k1 k2 j)).1
      rw [foot] at q
      have := sm j
      linarith
  · have g0 : B.g = 0 := bg
    refine ⟨rfl, fun x => x, rfl, ?_, ?_, ?_, ?_, fun j => ?_, fun x => ?_⟩
    · change B.Γ.p B.a = s.B.Γ.p s.B.a; rw [foot, hs]
    · change V' - c.η * ((B.rr : ℤ) : ℝ) ≤ c.K₀
      rw [rr]; rw [len] at v3; push_cast; linarith
    · unfold Rule.depth
      rw [dir_g]
      change (c.lam : ℝ) ≤ av B.g (B.Γ.p B.n) - ((B.rr : ℤ) : ℝ) - av B.g (B.Γ.p B.a)
      unfold av
      rw [bg, a0, a0, rr, bn, ba]; push_cast; linarith
    · change c.n ≤ av 0 (B.Γ.p B.n)
      unfold av
      rw [a0, bn]; push_cast
      have : (0 : ℝ) ≤ i' := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ c.lam := Nat.cast_nonneg _
      linarith
    · change |av j (B.Γ.p B.o) - av j (B.Γ.p B.a)| ≤ c.K₂
      have := near B.o B.a_le le_rfl j
      linarith
    · change late' at x
      change 2 * av (-1) (B.Γ.p B.o) ≤ av 0 (B.Γ.p B.o) + c.K₂
      have := hl.mp x
      have := h.Kf2
      linarith

end

/-- a board whose steps all have the direction `0` -/
theorem Board.line_sound {B : Board} (g0 : B.g = 0) (D0 : ∀ k, B.Γ.D k = 0) (ao : B.a + 3 ≤ B.o) (far : B.o + 8 ≤ B.n) : B.Sound [B.n - B.o] 0 3 := by
  have a1 := B.a_pos
  have x : ∀ i, i ≤ B.n → advance 0 (B.Γ.p i) = advance 0 (B.Γ.p 0) + i := fun i => by
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have u0 : u 0 = ((1 : ℤ), (0 : ℤ)) := by decide
      have e := ih (by omega)
      rw [(adv_xy _).1] at e ⊢
      rw [(adv_xy _).1] at e ⊢
      rw [B.Γ.step i (by omega), D0, u0]
      change (B.Γ.p i).1 + 1 = _
      rw [e]; push_cast; ring
  have ds : dirs 0 [B.n - B.o] = List.replicate (B.n - B.o) 0 := by simp [dirs]
  refine ⟨⟨by omega, fun i i1 i2 => ?_, fun i hi => ?_, fun k _ _ => Or.inl (by rw [D0, D0]), fun k _ _ e => ?_, fun k _ _ e => absurd (by rw [D0, D0]) e, fun k k' _ _ _ e => absurd (by rw [D0, D0]) e⟩,
    ⟨by rw [ds, List.length_replicate], fun t ht => ?_⟩, fun q hq => ?_, fun q hq => absurd hq (by simp), Or.inr ⟨fun j _ => ?_, by omega, by omega⟩, fun e => absurd e (by omega)⟩
  · rw [g0, x i i2]; omega
  · rw [g0, x i (by omega), x B.n le_rfl]; omega
  · rw [D0, D0] at e; omega
  · rw [D0, D0, ds, List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact ht), List.getElem_replicate]; rfl
  · rw [List.mem_singleton] at hq; omega
  · unfold Board.back; rw [D0, D0]; rfl

/-- **Step (a), a try begins.**  Index `6`: all edges are cut; every other index: a loss, and the next start. -/
theorem begins_f {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} (P : Fare f η) {c : Params} {K Kf : ℝ} (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (hK₀ : 14 * (η : ℝ) ≤ c.K₀) (l3 : 3 ≤ c.lam) (lf : (c.lam : ℝ) ≤ Kf)
    (hn : 4 * Kf + 8 ≤ c.n) (ps0 : 0 ≤ c.ps) (ps1 : c.ps ≤ 1) {up : ℕ} (hup : (up : ℝ) ≤ c.K₂) (C : Coins (State c K Kf (lawF f c.n)) (Fin 7)) (s : State c K Kf (lawF f c.n)) (st : s.start) (p0 : s.ph = 0) :
    ∃ (i i' : ℕ) (t t' : State c K Kf (lawF f c.n)) (D : Coins (State c K Kf (lawF f c.n)) (Fin 7)), s.B.Γ.p s.B.a = ((i' : ℤ), -(i : ℤ) - i') ∧
      t'.start ∧ t'.ph = 0 ∧ t'.B.Γ.p t'.B.a = (((i' - up : ℕ) : ℤ), -((i - up : ℕ) : ℤ) - (i' - up : ℕ)) ∧
      t.B.a + c.lam = t.B.o ∧ (∀ k, t.B.Γ.D k = 0) ∧ D.p s 6 = c.ps ∧ D.next s 6 = t ∧ (∀ j, j ≠ 6 → D.next s j = t') ∧ (ruleOf D).Fresh c s t ∧
      c.ps ≤ (ruleOf D).chance (fun t => ¬ t.start) s ∧ ∀ j, (ruleOf D).Fresh c s (D.next s j) ∨ ((D.next s j).start ∧
        av 0 (s.B.Γ.p s.B.a) - c.K₂ ≤ av 0 ((D.next s j).B.Γ.p (D.next s j).B.a) ∧ av 0 ((D.next s j).B.Γ.p (D.next s j).B.a) ≤ av 0 (s.B.Γ.p s.B.a)) := by
  classical
  obtain ⟨i, i', e, hi⟩ := s.below (by omega)
  have hi := hi p0
  have small : ∀ j, |av j (s.B.Γ.p s.B.a)| ≤ c.n / 4 := s.legal.1 (Or.inl st)
  have B := small
  rw [e] at B
  have b5 : ((i : ℝ) + i') ≤ c.n / 4 := by
    have a : advance 5 ((i' : ℤ), -(i : ℤ) - i') = i + i' := by unfold advance adv; norm_num; ring
    have h := (abs_le.1 (B 5)).2
    unfold av at h
    rw [a] at h
    exact_mod_cast h
  -- the new start
  have m1 : i - up ≤ i := Nat.sub_le _ _
  have m2 : i' - up ≤ i' := Nat.sub_le _ _
  have m3 : |((i - up : ℕ) : ℝ) - (i' - up : ℕ)| ≤ |(i : ℝ) - i'| := by
    have z : |((i - up : ℕ) : ℤ) - (i' - up : ℕ)| ≤ |(i : ℤ) - i'| := by
      rcases le_total i i' with q | q
      · rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]; omega
      · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega
    exact_mod_cast z
  have m4 : (i' : ℝ) - up ≤ ((i' - up : ℕ) : ℝ) := by
    have : (i' : ℤ) - up ≤ ((i' - up : ℕ) : ℤ) := by omega
    exact_mod_cast this
  generalize hr : i - up = r at m1 m3
  generalize hr' : i' - up = r' at m2 m3 m4
  obtain ⟨t', t1, t2, t3⟩ := lawF_start (f := f) (c := c) (K := K) (Kf := Kf) (i := r) (i' := r') (m3.trans hi) (fun j => by
    have h : advance j ((r' : ℤ), -(r : ℤ) - r') ≤ i + i' ∧ -((i : ℤ) + i') ≤ advance j ((r' : ℤ), -(r : ℤ) - r') := by
      change adv j (r' : ℤ) (-(r : ℤ) - r') ≤ _ ∧ _ ≤ adv j (r' : ℤ) (-(r : ℤ) - r')
      unfold adv
      split_ifs <;> constructor <;> omega
    have h1 : av j ((r' : ℤ), -(r : ℤ) - r') ≤ i + i' := by unfold av; exact_mod_cast h.1
    have h2 : -((i : ℝ) + i') ≤ av j ((r' : ℤ), -(r : ℤ) - r') := by unfold av; exact_mod_cast h.2
    rw [abs_le]; constructor <;> linarith)
  -- the board after the first edges
  have Kf2 := Rm.Kf2
  obtain ⟨B', foot, g0, ao, D0, tg, len, mk⟩ := fresh_turn (Λ := lawF f c.n) (ι := Fin 7) Rm hi (by omega) lf (fun j => by have := (abs_le.1 (B j)).1; linarith)
  have on := B'.o_lt
  have far : B'.o + 8 ≤ B'.n := by
    have : ((B'.o + 8 : ℕ) : ℝ) ≤ (B'.n : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have So := Board.line_sound g0 D0 (by omega) far
  have v1 := P.real_ge So
  have v2 := P.real_last So (fun k _ _ => by rw [D0, g0])
  have ready : B'.Ready := Or.inr (Or.inr ⟨by rw [D0, g0], Or.inl (by rw [D0, g0])⟩)
  have near : ∀ k, B'.a ≤ k → k ≤ B'.o → ∀ j, |av j (B'.Γ.p k)| ≤ c.n / 2 := fun k k1 k2 j => by
    have q := abs_le.1 (B'.Γ.near j k1 (show k ≤ B'.a + c.lam by omega) (by omega))
    have q' := abs_le.1 (B j)
    rw [foot] at q
    rw [abs_le]; constructor <;> linarith [q.1, q.2, q'.1, q'.2]
  obtain ⟨t, tB, -, -, F⟩ := mk (f [B'.n - B'.o] 0 3 : ℕ) (2 * av (-1) (B'.Γ.p B'.o) ≤ av 0 (B'.Γ.p B'.o)) () (by rw [hη]; linarith) (by rw [hη]; linarith) (by rw [hη]; linarith) Iff.rfl
    ⟨fun _ j => by rw [foot]; exact B j, fun _ _ => ⟨tg, ⟨fun _ k _ => D0 k, fun p => absurd p (by omega), fun p => absurd p (by omega)⟩,
      ⟨fun k k1 k2 j => (near k k1 k2.le j).trans (by linarith), fun j => (near B'.o B'.a_le le_rfl j).trans (by linarith)⟩, ⟨fun q => ⟨q, by omega, ready⟩, fun q => q.1⟩, _, 0, 3, So, rfl⟩⟩
  have two : ∀ j : Fin 7, (if j = 6 then c.ps else if j = 0 then 1 - c.ps else 0) = (if j = 6 then c.ps else 0) + (if j = 0 then 1 - c.ps else 0) := fun j => by
    by_cases a : j = 6
    · subst a; simp
    · simp [a]
  have one : ∑ j : Fin 7, (if j = 6 then c.ps else if j = 0 then 1 - c.ps else 0) = 1 := by
    rw [Finset.sum_congr rfl (fun j _ => two j), Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]; ring
  let D : Coins (State c K Kf (lawF f c.n)) (Fin 7) := ⟨fun _ j => if j = 6 then c.ps else if j = 0 then 1 - c.ps else 0, fun _ j => if j = 6 then t else t',
    fun _ j => by split_ifs <;> linarith, fun _ => one⟩
  have F' := F D s e
  have q6 : D.p s 6 = c.ps := show (if (6 : Fin 7) = 6 then c.ps else if (6 : Fin 7) = 0 then 1 - c.ps else 0) = c.ps from if_pos rfl
  have n6 : D.next s 6 = t := show (if (6 : Fin 7) = 6 then t else t') = t from if_pos rfl
  have n0 : ∀ j, j ≠ 6 → D.next s j = t' := fun j hj => show (if j = 6 then t else t') = t' from if_neg hj
  have win : ∀ W : State c K Kf (lawF f c.n) → Prop, W (D.next s 6) → c.ps ≤ (ruleOf D).chance W s := fun W hW => by
    unfold Coins.chance
    have q := Finset.single_le_sum (f := fun j => if W (D.next s j) then D.p s j else 0) (fun j _ => by split_ifs; exacts [D.p_nonneg s j, le_rfl]) (Finset.mem_univ (6 : Fin 7))
    simp only [if_pos hW] at q
    exact le_trans (le_of_eq q6.symm) q
  have x0 : ∀ x y : ℤ, av 0 (x, y) = x := fun x y => by unfold av advance adv; simp
  refine ⟨i, i', t, t', D, e, t1, t2, ?_, by rw [tB]; exact ao, fun k => by rw [tB]; exact D0 k, q6, n6, n0, F', ?_, fun j => ?_⟩
  · rw [t3, hr, hr']
  · exact win (fun t => ¬ t.start) (by rw [n6]; exact F'.start)
  · by_cases hj : j = 6
    · left; rw [hj, n6]; exact F'
    · right
      rw [n0 j hj, t3, e, x0, x0]
      refine ⟨t1, ?_, ?_⟩
      · push_cast; linarith
      · exact_mod_cast m2

end KagomeFront

#print axioms KagomeFront.begins_f
