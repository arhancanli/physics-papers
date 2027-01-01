/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Walker
import KagomeFront.Pictures

/-! # The coins of the walk and the comparison of Section 5

The coins of Section 9 are NOT the loss probabilities of cells in the state of the model, and no independence and no conditional probability of the model is used.  Section 5 of the text compares two boundary functionals:
with `D(U, M)` the largest difference of `Z(M + e₀) / Z(M)`, Lemma 5.1 says `D(U, M) ≤ (1 - f) D(U, M + w) + f D(U ∪ X, M without the steps inside X)` for EVERY number `f` with `f(X) ≤ f < 1`.  So the coin of a step is a number that
we choose (the one of the table, `.0434` for `S`), and `D ≤ h₁ · P(no circuit)` (formula (P)) follows by induction on the number of units, for the worst functional.

`Ensemble`: what is used of the model (Lemma 5.1).  `RealAt`: the coins of a walk in one state are coins of this comparison.  `osc_le_pr` = formula (P).  `real_unit`, `real_start`, `real_same`: how one gets `RealAt` for a unit, for the beginning of a
try, and for a move without coins.  `circuit_real`: with `StepsReal` in place of `Steps`, (LT) of the text: the ratios differ by at most `C exp (-κ n)`.  Nothing here depends on the line (A, B, C). -/

namespace KagomeFront

open Finset

/-- **What is used of the model.**  `St`: the states `(U, M)`, lost cells and cut steps; `R z`: all values of `Z(M + e₀) / Z(M)`, `Z` a positive functional of the state with `Z(M) > 0`; `cut z w`: the state `(U, M + w)`; `lose z w`:
the state `(U ∪ X, M without the steps inside X)`, `X` the window of `w` in the state `z`; `Tries z w f`: `X` does not contain `e₀`, has no triangle and no uncut step in common with `U`, and `f(X) ≤ f < 1`. -/
structure Ensemble where
  St : Type
  Step : Type
  R : St → Set ℝ
  cut : St → Step → St
  lose : St → Step → St
  Tries : St → Step → ℝ → Prop
  unit : ∀ z w f, Tries z w f → 0 ≤ f ∧ f ≤ 1
  /-- **Lemma 5.1**, last sentence of its proof: the ratio is an average with weights that are the same for all functionals -/
  split : ∀ z w f, Tries z w f → ∀ x ∈ R z, ∃ a ∈ R (cut z w), ∃ b ∈ R (lose z w), x = (1 - f) * a + f * b

/-- the bound for `D` after a list of steps: `f` the losses, `d` the bounds after the losses, `e` the bound after the success -/
def mean : List ℝ → List ℝ → ℝ → ℝ
  | f :: fs, d :: ds, e => f * d + (1 - f) * mean fs ds e
  | _, _, e => e

theorem mean_nil (ds : List ℝ) (e : ℝ) : mean [] ds e = e := by simp [mean]

theorem mean_cons (f : ℝ) (fs : List ℝ) (d : ℝ) (ds : List ℝ) (e : ℝ) : mean (f :: fs) (d :: ds) e = f * d + (1 - f) * mean fs ds e := by simp [mean]

theorem mean_le {d e : ℝ} : ∀ (fs ds : List ℝ), (∀ f ∈ fs, 0 ≤ f ∧ f ≤ 1) → (∀ x ∈ ds, x ≤ d) → ds.length = fs.length →
    mean fs ds e ≤ (1 - (fs.map (fun f => 1 - f)).prod) * d + (fs.map (fun f => 1 - f)).prod * e
  | [], ds, _, _, _ => by simp [mean_nil]
  | f :: fs, [], _, _, h => by simp at h
  | f :: fs, x :: ds, h1, h2, h => by
    have ih := mean_le (d := d) (e := e) fs ds (fun f hf => h1 f (List.mem_cons_of_mem _ hf)) (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) (by simpa using h)
    obtain ⟨f0, f1⟩ := h1 f List.mem_cons_self
    have hx := h2 x List.mem_cons_self
    rw [mean_cons, List.map_cons, List.prod_cons]
    have a := mul_le_mul_of_nonneg_left hx f0
    have b := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 - f by linarith)
    calc f * x + (1 - f) * mean fs ds e ≤ f * d + (1 - f) * ((1 - (fs.map (fun f => 1 - f)).prod) * d + (fs.map (fun f => 1 - f)).prod * e) := add_le_add a b
      _ = _ := by ring

/-- the coin of a unit with the losses `fs` (in units of `10^-4`): index `i < 6`: step `i` is lost; index `6`: all steps are cut -/
noncomputable def coin (fs : List ℕ) (i : ℕ) : ℝ := (if i = 6 then (Pic.full fs : ℝ) else ((Pic.probs fs).getD i 0 : ℕ)) / 10000 ^ fs.length

theorem coin_six (fs : List ℕ) : coin fs ((6 : Fin 7) : ℕ) = (Pic.full fs : ℝ) / 10000 ^ fs.length := by
  rw [show ((6 : Fin 7) : ℕ) = 6 from rfl, coin, if_pos rfl]

theorem length_probs : ∀ fs : List ℕ, (Pic.probs fs).length = fs.length
  | [] => rfl
  | f :: fs => by simp [Pic.probs, length_probs fs]

theorem mean_range : ∀ (fs : List ℕ), (∀ f ∈ fs, f ≤ 10000) → ∀ (d : ℕ → ℝ) (e : ℝ), mean (fs.map (fun f : ℕ => (f : ℝ) / 10000)) ((List.range fs.length).map d) e =
    ∑ i ∈ range fs.length, (((Pic.probs fs).getD i 0 : ℕ) : ℝ) / 10000 ^ fs.length * d i + (Pic.full fs : ℝ) / 10000 ^ fs.length * e
  | [], _, d, e => by simp [mean_nil, Pic.full]
  | f :: fs, h, d, e => by
    have ih := mean_range fs (fun f hf => h f (List.mem_cons_of_mem _ hf)) (fun i => d (i + 1)) e
    have hf : f ≤ 10000 := h f List.mem_cons_self
    have g : ∀ i, (Pic.probs (f :: fs)).getD (i + 1) 0 = (10000 - f) * (Pic.probs fs).getD i 0 := fun i => by
      change ((Pic.probs fs).map (fun p => (10000 - f) * p)).getD i 0 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
      cases (Pic.probs fs)[i]? <;> simp
    have g0 : (Pic.probs (f :: fs)).getD 0 0 = f * 10000 ^ fs.length := rfl
    have gf : Pic.full (f :: fs) = (10000 - f) * Pic.full fs := by simp [Pic.full]
    have r : (List.range (f :: fs).length).map d = d 0 :: (List.range fs.length).map (fun i => d (i + 1)) := by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    have z : (10000 : ℝ) ^ fs.length ≠ 0 := by positivity
    rw [r, List.map_cons, mean_cons, ih, List.length_cons, Finset.sum_range_succ', g0, gf]
    simp only [g]
    have s : ∑ i ∈ range fs.length, (((10000 - f) * (Pic.probs fs).getD i 0 : ℕ) : ℝ) / 10000 ^ (fs.length + 1) * d (i + 1) =
        (1 - (f : ℝ) / 10000) * ∑ i ∈ range fs.length, (((Pic.probs fs).getD i 0 : ℕ) : ℝ) / 10000 ^ fs.length * d (i + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast [Nat.cast_sub hf, pow_succ]
      field_simp
    rw [s]
    push_cast [Nat.cast_sub hf, pow_succ]
    field_simp
    ring

theorem mean_coin {fs : List ℕ} (h : ∀ f ∈ fs, f ≤ 10000) (l : fs.length ≤ 6) (d : ℕ → ℝ) :
    mean (fs.map (fun f : ℕ => (f : ℝ) / 10000)) ((List.range fs.length).map d) (d 6) = ∑ i : Fin 7, coin fs i * d i := by
  rw [mean_range fs h, Fin.sum_univ_eq_sum_range (fun i => coin fs i * d i) 7, Finset.sum_range_succ]
  congr 1
  · refine (Finset.sum_subset (Finset.range_mono l) fun i hi hn => ?_).trans (Finset.sum_congr rfl fun i hi => ?_)
    · rw [List.getD_eq_default _ _ (by rw [length_probs]; simpa using hn)]; simp
    · rw [coin, if_neg (by have := Finset.mem_range.1 hi; omega)]

namespace Ensemble

variable (m : Ensemble)

/-- `D(U, M) ≤ d` -/
def Osc (u : m.St) (d : ℝ) : Prop := ∀ x ∈ m.R u, ∀ y ∈ m.R u, |x - y| ≤ d

/-- the steps `ws` are tried one after the other from the state `u`, with the numbers `fs`; `ls`: the states after the loss of the first, second, ... step, `v`: the state when all are cut -/
def Run : m.St → List m.Step → List ℝ → List m.St → m.St → Prop
  | u, [], [], ls, v => ls = [] ∧ v = u
  | u, w :: ws, f :: fs, ls, v => m.Tries u w f ∧ ∃ ls', ls = m.lose u w :: ls' ∧ Run (m.cut u w) ws fs ls' v
  | _, _, _, _, _ => False

/-- **The coins of `C` in the state `s` are coins of the comparison:** a bound `d i` for `D` after every result `i` gives the bound `∑ p i * d i` before.  `z s` is a SET of states of the model: the rule need not know which cell
was lost (at the beginning of a try all losses lead to the same new start). -/
def RealAt {S ι : Type*} [Fintype ι] (C : Coins S ι) (z : S → Set m.St) (s : S) : Prop :=
  ∀ d : ι → ℝ, (∀ i, 0 < C.p s i → ∀ u ∈ z (C.next s i), m.Osc u (d i)) → ∀ u ∈ z s, m.Osc u (∑ i, C.p s i * d i)

variable {m}

theorem Osc.mono {u : m.St} {d e : ℝ} (h : m.Osc u d) (l : d ≤ e) : m.Osc u e := fun x hx y hy => (h x hx y hy).trans l

/-- Lemma 5.1 -/
theorem Osc.step {u : m.St} {w : m.Step} {f d e : ℝ} (t : m.Tries u w f) (h1 : m.Osc (m.lose u w) d) (h2 : m.Osc (m.cut u w) e) : m.Osc u (f * d + (1 - f) * e) := by
  obtain ⟨f0, f1⟩ := m.unit u w f t
  intro x hx y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := m.split u w f t x hx
  obtain ⟨a', ha', b', hb', rfl⟩ := m.split u w f t y hy
  have p := abs_le.1 (h1 b hb b' hb')
  have q := abs_le.1 (h2 a ha a' ha')
  have f2 : 0 ≤ 1 - f := by linarith
  have p1 := mul_le_mul_of_nonneg_left p.1 f0
  have p2 := mul_le_mul_of_nonneg_left p.2 f0
  have q1 := mul_le_mul_of_nonneg_left q.1 f2
  have q2 := mul_le_mul_of_nonneg_left q.2 f2
  rw [abs_le]
  constructor <;> nlinarith

theorem Run.osc : ∀ (fs : List ℝ) (ws : List m.Step) (u : m.St) (ls : List m.St) (v : m.St), m.Run u ws fs ls v → ∀ (ds : List ℝ) (e : ℝ), List.Forall₂ m.Osc ls ds → m.Osc v e → m.Osc u (mean fs ds e)
  | [], [], u, ls, v, h, ds, e, _, hv => by
    simp only [Run] at h
    rw [mean_nil, ← h.2]; exact hv
  | [], w :: ws, u, ls, v, h, _, _, _, _ => by simp [Run] at h
  | f :: fs, [], u, ls, v, h, _, _, _, _ => by simp [Run] at h
  | f :: fs, w :: ws, u, ls, v, h, ds, e, hl, hv => by
    simp only [Run] at h
    obtain ⟨t, ls', rfl, r⟩ := h
    cases hl with
    | cons h1 h2 => rw [mean_cons]; exact Osc.step t h1 (Run.osc fs ws _ _ _ r _ e h2 hv)

theorem Run.length : ∀ (fs : List ℝ) (ws : List m.Step) (u : m.St) (ls : List m.St) (v : m.St), m.Run u ws fs ls v → ls.length = fs.length ∧ ∀ f ∈ fs, 0 ≤ f ∧ f ≤ 1
  | [], [], u, ls, v, h => by
    simp only [Run] at h
    simp [h.1]
  | [], w :: ws, u, ls, v, h => by simp [Run] at h
  | f :: fs, [], u, ls, v, h => by simp [Run] at h
  | f :: fs, w :: ws, u, ls, v, h => by
    simp only [Run] at h
    obtain ⟨t, ls', rfl, r⟩ := h
    obtain ⟨a, b⟩ := Run.length fs ws _ _ _ r
    refine ⟨by simp [a], fun g hg => ?_⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact m.unit _ _ _ t
    · exact b g hg

section

variable {S ι : Type*} [Fintype ι]

theorem RealAt.transport {C D : Coins S ι} {z : S → Set m.St} {s : S} (hp : C.p s = D.p s) (hn : C.next s = D.next s) (h : m.RealAt D z s) : m.RealAt C z s := by
  unfold RealAt at h ⊢
  rw [hp, hn]
  exact h

/-- a move without coins: no cell is lost, no step is cut -/
theorem real_same {C : Coins S ι} {z : S → Set m.St} {s : S} (h : ∀ i, z s ⊆ z (C.next s i)) : m.RealAt C z s := by
  intro d hd u hu x hx y hy
  calc |x - y| = ∑ i, C.p s i * |x - y| := by rw [← Finset.sum_mul, C.p_sum, one_mul]
    _ ≤ ∑ i, C.p s i * d i := Finset.sum_le_sum fun i _ => by
      rcases (C.p_nonneg s i).eq_or_lt with e | e
      · rw [← e, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hd i e u (h i hu) x hx y hy) e.le

/-- **a unit**: `C.p s` is `coin fs`, result `i` contains the state after the loss of step `i`, result `6` the state in which all steps are cut -/
theorem real_unit {C : Coins S (Fin 7)} {z : S → Set m.St} {s : S} {fs : List ℕ} (h : ∀ f ∈ fs, f ≤ 10000) (l : fs.length ≤ 6) (pos : ∀ p ∈ Pic.probs fs, 0 < p) (pos' : 0 < Pic.full fs) (hp : ∀ i : Fin 7, C.p s i = coin fs i)
    (run : ∀ u ∈ z s, ∃ ws ls v, m.Run u ws (fs.map (fun f : ℕ => (f : ℝ) / 10000)) ls v ∧ (∀ (i : Fin 7) (hi : (i : ℕ) < ls.length), ls[(i : ℕ)] ∈ z (C.next s i)) ∧ v ∈ z (C.next s 6)) : m.RealAt C z s := by
  intro d hd u hu
  obtain ⟨ws, ls, v, r, h1, h2⟩ := run u hu
  have len : ls.length = fs.length := by simpa using (Run.length _ _ _ _ _ r).1
  have Z : (0 : ℝ) < 10000 ^ fs.length := by positivity
  let d' : ℕ → ℝ := fun i => if hi : i < 7 then d ⟨i, hi⟩ else 0
  have dd : ∀ i : Fin 7, d' i = d i := fun i => by simp [d']
  have key := Run.osc _ _ _ _ _ r ((List.range fs.length).map d') (d' 6) (by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [len], fun i a b => ?_⟩
    have i6 : i < fs.length := by omega
    have i7 : i < 7 := by omega
    have e : ((List.range fs.length).map d').get ⟨i, b⟩ = d ⟨i, i7⟩ := by simp [d', i7]
    rw [e]
    refine hd ⟨i, i7⟩ ?_ _ (h1 ⟨i, i7⟩ a)
    have q := pos _ (List.getElem_mem (by rw [length_probs]; exact i6) : (Pic.probs fs)[i]'(by rw [length_probs]; exact i6) ∈ _)
    rw [hp, coin, if_neg (by change i ≠ 6; omega), List.getD_eq_getElem _ _ (by rw [length_probs]; exact i6)]
    exact div_pos (by exact_mod_cast q) Z) (by
    rw [show d' 6 = d 6 from dd 6]
    refine hd 6 ?_ v h2
    rw [hp, coin_six]
    exact div_pos (by exact_mod_cast pos') Z)
  rw [mean_coin h l d'] at key
  rwa [Finset.sum_congr rfl (fun i _ => by rw [hp i, ← dd i] : ∀ i ∈ Finset.univ, C.p s i * d i = coin fs i * d' i)]

/-- **the beginning of a try**: all steps are cut with the probability `q = ∏ (1 - f)`; every loss leads to every other result (the new start lies above the dead nodes of all of them) -/
theorem real_start {C : Coins S ι} {z : S → Set m.St} {s : S} {win : ι} {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (hp : C.p s win = q)
    (run : ∀ u ∈ z s, ∃ ws fs ls v, m.Run u ws fs ls v ∧ (fs.map (fun f => 1 - f)).prod = q ∧ (∀ i, i ≠ win → ∀ l ∈ ls, l ∈ z (C.next s i)) ∧ v ∈ z (C.next s win)) : m.RealAt C z s := by
  classical
  intro d hd u hu
  obtain ⟨ws, fs, ls, v, r, e, h1, h2⟩ := run u hu
  obtain ⟨len, f01⟩ := Run.length _ _ _ _ _ r
  have q1 : 0 < 1 - q := by linarith
  have sm : ∑ i ∈ Finset.univ.erase win, C.p s i = 1 - q := by
    have := Finset.add_sum_erase Finset.univ (C.p s) (Finset.mem_univ win)
    rw [C.p_sum, hp] at this; linarith
  have sd := Finset.add_sum_erase Finset.univ (fun i => C.p s i * d i) (Finset.mem_univ win)
  obtain ⟨D, hD⟩ : ∃ D, D = (∑ i ∈ Finset.univ.erase win, C.p s i * d i) / (1 - q) := ⟨_, rfl⟩
  have D1 : (1 - q) * D = ∑ i ∈ Finset.univ.erase win, C.p s i * d i := by rw [hD]; field_simp
  have all : ∀ l ∈ ls, m.Osc l D := fun l hl x hx y hy => by
    have : (1 - q) * |x - y| ≤ (1 - q) * D := by
      rw [D1, ← sm, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rcases (C.p_nonneg s i).eq_or_lt with e | e
      · rw [← e, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hd i e l (h1 i (Finset.ne_of_mem_erase hi) l hl) x hx y hy) e.le
    exact le_of_mul_le_mul_left this q1
  have key := Run.osc _ _ _ _ _ r (List.replicate ls.length D) (d win) (by
    rw [List.forall₂_iff_get]
    exact ⟨by simp, fun i a b => by simpa using all _ (List.get_mem ls ⟨i, a⟩)⟩) (hd win (by rw [hp]; exact hq) v h2)
  refine key.mono ((mean_le (d := D) fs _ f01 (fun x hx => (List.eq_of_mem_replicate hx).le) (by simp [len])).trans (le_of_eq ?_))
  rw [e, D1, ← sd, hp]; ring

theorem _root_.KagomeFront.Coins.pr_true (C : Coins S ι) : ∀ (N : ℕ) (s : S) (Q : (ℕ → S) → Prop), (∀ f, C.Path N s f → Q f) → C.pr N s Q = 1
  | 0, s, Q, h => by
    have := h (fun _ => s) ⟨rfl, fun k hk => absurd hk (by omega)⟩
    simp [Coins.pr, this]
  | N + 1, s, Q, h => by
    simp only [Coins.pr]
    rw [Finset.sum_congr rfl (fun i _ => by rw [Coins.pr_true C N _ _ (fun f hf => h _ (C.path_cons hf)), mul_one]), C.p_sum]

/-- **Formula (P) of the text**, for units: `D ≤ h · P(no circuit)`.  `Low`: the walk has left the region in which the coins are real; what it does later is of no use. -/
theorem osc_le_pr {C : Coins S ι} {z : S → Set m.St} {Done Low : S → Prop} {h : ℝ} (h0 : 0 ≤ h) (top : ∀ s, ∀ u ∈ z s, m.Osc u h) (done : ∀ s, Done s → ∀ u ∈ z s, m.Osc u 0)
    (real : ∀ s, ¬ Done s → ¬ Low s → m.RealAt C z s) :
    ∀ (N : ℕ) (s : S), ∀ u ∈ z s, m.Osc u (h * C.pr N s (fun f => ∀ j, j ≤ N → Done (f j) → ∃ i, i ≤ j ∧ Low (f i))) := by
  intro N
  induction N with
  | zero =>
    intro s u hu
    by_cases d : Done s
    · exact (done s d u hu).mono (mul_nonneg h0 (C.pr_nonneg _ _ _))
    · rw [C.pr_true 0 s _ (fun f hf j hj dj => absurd (by rwa [show j = 0 by omega, hf.1] at dj) d), mul_one]
      exact top s u hu
  | succ N ih =>
    intro s u hu
    by_cases d : Done s
    · exact (done s d u hu).mono (mul_nonneg h0 (C.pr_nonneg _ _ _))
    by_cases lo : Low s
    · rw [C.pr_true _ s _ (fun f hf j _ _ => ⟨0, Nat.zero_le _, by rw [hf.1]; exact lo⟩), mul_one]
      exact top s u hu
    · refine (real s d lo (fun i => h * C.pr N (C.next s i) (fun f => ∀ j, j ≤ N → Done (f j) → ∃ i, i ≤ j ∧ Low (f i))) (fun i _ u hu => ih _ u hu) u hu).mono ?_
      simp only [Coins.pr]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (C.pr_mono N (C.next s i) (fun f => ∀ j, j ≤ N → Done (f j) → ∃ i, i ≤ j ∧ Low (f i))
        (fun f => ∀ j, j ≤ N + 1 → Done (cons s f j) → ∃ i, i ≤ j ∧ Low (cons s f i)) (fun f _ q j hj dj => by
          rcases j with _ | j
          · exact absurd dj d
          · obtain ⟨i, i1, i2⟩ := q j (by omega) dj
            exact ⟨i + 1, by omega, i2⟩)) h0) (C.p_nonneg s i)
      linarith

end

end Ensemble

end KagomeFront
