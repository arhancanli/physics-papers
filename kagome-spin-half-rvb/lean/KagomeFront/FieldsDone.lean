/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Fields
import KagomeFront.Invariant

/-! # The fields `low`, `last`, `clear0`, `reach` for `I = InvW x n`, and the invariant at the start of a try

* `row_ge`: in phase 0 all directions are `≥ 0`, so no node of chain and plan lies below the row of `A`.  PAPER: let `p_k` be the FIRST node below this row.  Seen from every earlier node `p_i` it lies lower, so the lifted angle of `p_k - p_i` stays in one lower half turn;
  for `i = 0` (the first node is the leftmost one) this is the half turn `-5..-1` (in units of 30 degrees), and for `i = k - 1` it is twice the direction `D (k-1) ≥ 0`.
* `clear0_I` (l. 564, TC 9): `safe` and `cost_ge` give `6` columns as soon as `J ≥ 2 η`; the rows are those from `A` upwards, where `K'` is not farther right than `A`.
* `reach_I` (l. 572, 576): every node of the plan is below row 0 (cost), the end is behind `K'` (law), so there is a first node on `K'`; before the last corner no node is nearer to the line than the chain (nine rows), on the last ray `KLine.ten`.
* `last_I65`: `last_geo` with `cut_I`.
* `inv_first`: `InvW` for the first ray: recorded points below the row of `A` and right of `K'`.
* `RestW`, `leftW_of_rest`: what is left of `LeftW`: `keep`, `six`, `quiet`, `turn`, `begins`, `sees` for this `I`. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

theorem Walk.row_ge {n : ℕ} (w : Walk n) (left : ∀ i, i ≤ n → advance 0 (w.p 0) ≤ advance 0 (w.p i)) (D0 : w.D 0 = 0) (pos : ∀ i, i < n → 0 ≤ w.D i) : ∀ k, k ≤ n → (w.p 0).2 ≤ (w.p k).2 := by
  classical
  by_contra c
  have ex : ∃ k, k ≤ n ∧ (w.p k).2 < (w.p 0).2 := by
    by_contra h
    exact c fun k hk => by by_contra q; exact h ⟨k, hk, by omega⟩
  obtain ⟨k, ⟨kn, kl⟩, mn⟩ : ∃ k, (k ≤ n ∧ (w.p k).2 < (w.p 0).2) ∧ ∀ i, i < k → ¬ (i ≤ n ∧ (w.p i).2 < (w.p 0).2) := ⟨Nat.find ex, Nat.find_spec ex, fun i hi => Nat.find_min ex hi⟩
  have bef : ∀ i, i < k → (w.p 0).2 ≤ (w.p i).2 := fun i hi => by
    by_contra q; exact mn i hi ⟨by omega, by omega⟩
  have k1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with e | e
    · rw [e] at kl; omega
    · exact e
  obtain ⟨Θ, Li⟩ := w.exists_lift
  have bs := base_sheet w Li 0 left k k1 kn
  obtain ⟨h1, h2, -, h4⟩ := Li
  have low : ∀ i, i < k → 7 ≤ Θ i k % 12 := fun i hi => by
    have a := h2 i k hi kn
    have b := bef i hi
    have c := cls_cases ((w.p k).1 - (w.p i).1) ((w.p k).2 - (w.p i).2) (by omega)
    unfold dc at a
    omega
  have key : ∀ i, i < k → -5 ≤ Θ i k ∧ Θ i k ≤ -1 := by
    intro i
    induction i with
    | zero => intro hi; have a := low 0 hi; rw [D0] at bs; omega
    | succ i ih => intro hi; have a := ih (by omega); have b := h4 i k hi kn; have c := low (i + 1) hi; omega
  have e := key (k - 1) (by omega)
  have f := h1 (k - 1) (by omega)
  rw [Nat.sub_add_cancel k1] at f
  have g := pos (k - 1) (by omega)
  omega

theorem adv0_fst (v : ℤ × ℤ) : advance 0 v = v.1 := by simp [advance, adv]

/-- a path that begins with `m` edges of direction 0 -/
theorem Walk.flat {n : ℕ} (w : Walk n) (a : ℕ) : ∀ m, a + m ≤ n → (∀ i, a ≤ i → i < a + m → w.D i = 0) → w.p (a + m) = ((w.p a).1 + (m : ℤ), (w.p a).2)
  | 0, _, _ => by simp
  | m + 1, h, d => by
    rw [← Nat.add_assoc, w.step (a + m) (by omega), d (a + m) (by omega) (by omega), w.flat a m (by omega) fun i h1 h2 => d i h1 (by omega), uZero]
    refine Prod.ext ?_ ?_
    · change (w.p a).1 + (m : ℤ) + 1 = (w.p a).1 + ((m + 1 : ℕ) : ℤ); push_cast; ring
    · change (w.p a).2 + 0 = (w.p a).2; ring

section
variable {ℓ : Gen.Line} {c : Params} {lam : ℕ} {x : ℕ → ℤ} {w : ℤ} {I : Inv}

/-- phase 0: the base path has direction 0, and all directions are `≥ 0` -/
theorem zero_dirs (s : WalkF ℓ c lam x w I) (ns : ¬ s.start) (p0 : s.ph = 0) : (∀ i, i < s.B.a → s.B.Γ.D i = 0) ∧ ∀ i, i < s.B.n → 0 ≤ s.B.Γ.D i := by
  have H := sameI s (by omega)
  obtain ⟨T, Ba, -, -, -⟩ := s.mark.low.legal.2 (fun h => ns (H.start.1 h)) (by rw [H.ph]; omega)
  rw [H.B] at T Ba
  rw [H.ph] at Ba
  have g0 : s.B.g = 0 := by rw [s.dir_eq, if_pos (by omega), p0]; rfl
  have b := Ba.1 p0
  refine ⟨b, fun i hi => ?_⟩
  rcases Nat.lt_or_ge i s.B.a with h | h
  · rw [b i h]
  rcases Nat.lt_or_ge i s.B.o with h' | h'
  · have := T i h h'; omega
  · have q : ∀ m j, j + 1 + m = s.B.n → s.B.o ≤ j → 0 ≤ s.B.Γ.D j := by
      intro m
      induction m with
      | zero => intro j e _; rw [s.B.last j (by omega), g0]
      | succ m ih => intro j e hj; have a := ih (j + 1) (by omega) (by omega); rcases s.B.right j hj (by omega) with r | r <;> omega
    exact q (s.B.n - 1 - i) i (by omega) h'

end

section
variable {ℓ : Gen.Line} {J : ℝ} {J₀ : ℕ} {δ c₂ ps pc n : ℝ} {lam : ℕ} {x : ℕ → ℤ} {w : ℤ} {I : Inv}

/-- **the field `clear0`** -/
theorem clear0_I (e1 : (1 : ℝ) ≤ ℓ.eta) (hJ : 2 * (ℓ.eta : ℝ) ≤ J) (k : KLine x w) (s : WalkF ℓ (cstL ℓ J J₀ δ c₂ lam ps pc n) lam x w (InvW x n)) (p0 : s.ph = 0) (ns : ¬ s.start) (ty : s.Typical) : Clear0 x s.B.Γ.p s.B.o s.B.n := by
  intro i i1 i2 j ej
  obtain ⟨b0, dp⟩ := zero_dirs s ns p0
  have inv : InvW x n s.ph s.mark.past s.B s.mark.lost := s.legal.2.2.1 ns (by omega)
  have Fi := (s.legal.1.2.2.1 ns (by omega)).1
  obtain ⟨a, a1, foot⟩ := Fi.foot
  have pa : s.B.Γ.p s.B.a = kn x a := by rw [← Fi.last, inv.mem0 (by omega)]; exact foot
  have g0 : s.B.g = 0 := by rw [s.dir_eq, if_pos (by omega), p0]; rfl
  have al := s.B.a_le; have ol := s.B.o_lt; have ap := s.B.a_pos
  have r := s.B.Γ.row_ge (fun i hi => by have := s.B.base i hi; rwa [g0] at this) (b0 0 s.B.a_pos) dp i i2
  have fl := s.B.Γ.flat 0 s.B.a (by omega) fun i _ h => b0 i (by omega)
  rw [Nat.zero_add, pa] at fl
  have r0 : -(a : ℤ) = (s.B.Γ.p 0).2 := congrArg Prod.snd fl
  have xj : x j ≤ x a := by
    have q := (k.lip j (a - j)).1
    rwa [Nat.add_sub_cancel' (by omega : j ≤ a)] at q
  have dd : (ruleOf (Coins.still (WalkF ℓ (cstL ℓ J J₀ δ c₂ lam ps pc n) lam x w (InvW x n)))).dir s = 0 := by
    unfold Rule.dir
    change (if s.ph ≤ 5 then (s.ph : ℤ) else 5) = 0
    rw [if_pos (by omega), p0]; rfl
  have sf := ty.1.1
  unfold Rule.depth at sf
  rw [dd] at sf
  change s.V - (ℓ.eta : ℝ) * ((s.B.rr : ℤ) : ℝ) + J + (J + 16 * (ℓ.eta : ℝ)) + (J₀ : ℝ) < (ℓ.eta : ℝ) * (((advance 0 (s.B.Γ.p s.B.n) : ℤ) : ℝ) - ((s.B.rr : ℤ) : ℝ) - ((advance 0 (s.B.Γ.p s.B.a) : ℤ) : ℝ)) at sf
  rw [adv0_fst, adv0_fst, pa] at sf
  change _ < (ℓ.eta : ℝ) * (((s.B.Γ.p s.B.n).1 : ℝ) - ((s.B.rr : ℤ) : ℝ) - ((x a : ℤ) : ℝ)) at sf
  have co : (ℓ.eta : ℝ) * ((s.B.n : ℝ) - s.B.o) ≤ s.V + 14 * (ℓ.eta : ℝ) := s.cost_ge ns (by omega)
  have lp := (s.B.Γ.lip 0 i (s.B.n - i) (by omega)).2
  rw [Nat.add_sub_cancel' i2, adv0_fst, adv0_fst] at lp
  have lp' : (s.B.Γ.p s.B.n).1 ≤ (s.B.Γ.p i).1 + ((s.B.n : ℤ) - s.B.o) := by omega
  have lr : ((s.B.Γ.p s.B.n).1 : ℝ) ≤ ((s.B.Γ.p i).1 : ℝ) + ((s.B.n : ℝ) - s.B.o) := by exact_mod_cast lp'
  have m := mul_le_mul_of_nonneg_left lr (show (0 : ℝ) ≤ ℓ.eta by linarith)
  have j0 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have key : (ℓ.eta : ℝ) * 6 < (ℓ.eta : ℝ) * (((s.B.Γ.p i).1 : ℝ) - ((x a : ℤ) : ℝ)) := by
    rw [mul_add] at m; rw [mul_sub] at sf ⊢; rw [mul_sub] at sf; linarith
  have q := lt_of_mul_lt_mul_left key (show (0 : ℝ) ≤ ℓ.eta by linarith)
  have q' : (6 : ℤ) < (s.B.Γ.p i).1 - x a := by exact_mod_cast q
  omega

/-- **the field `reach`** (for every invariant) -/
theorem reach_I (e1 : (1 : ℝ) ≤ ℓ.eta) (hn : farL lam ≤ n) (k : KLine x w) (s : WalkF ℓ (cstL ℓ J J₀ δ c₂ lam ps pc n) lam x w I) (p6 : s.ph = 6) (ns : ¬ s.start) (far : n / 1048576 ≤ av 5 (s.B.Γ.p s.B.o)) (hX : s.V - (ℓ.eta : ℝ) * ((s.B.rr : ℤ) : ℝ) ≤ (ℓ.eta : ℝ) * n / 2097152) :
    ∃ b, Crosses x s.B.Γ.p s.B.o s.B.n b := by
  classical
  obtain ⟨lk, r9, T, T9, eT, xT⟩ := s.legal.1.2.2.2.2.2.1 ns p6
  have ol := s.B.o_lt; have al := s.B.a_le
  have g5 : s.B.g = 5 := by rw [s.dir_eq, if_neg (by omega)]
  have co : (ℓ.eta : ℝ) * ((s.B.n : ℝ) - s.B.o) ≤ s.V + 14 * (ℓ.eta : ℝ) := s.cost_ge ns (by omega)
  have tp := s.B.le_top al le_rfl
  have rd : s.B.rr = advance s.B.g (s.B.Γ.p s.B.n) - s.B.top := rfl
  rw [g5, advFive] at tp rd
  rw [eT] at rd
  unfold av at far; rw [advFive] at far
  have nn : 73 * 1048576 ≤ n := by
    change 1048576 * ((lam : ℝ) + 73) ≤ n at hn
    have : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
    linarith
  have e0 : (0 : ℝ) < ℓ.eta := by linarith
  have cost : (s.B.n : ℝ) - s.B.o ≤ ((s.B.rr : ℤ) : ℝ) + n / 2097152 + 14 := by
    refine le_of_mul_le_mul_left ?_ e0
    calc (ℓ.eta : ℝ) * ((s.B.n : ℝ) - s.B.o) ≤ s.V + 14 * (ℓ.eta : ℝ) := co
      _ ≤ (ℓ.eta : ℝ) * ((s.B.rr : ℤ) : ℝ) + (ℓ.eta : ℝ) * n / 2097152 + 14 * (ℓ.eta : ℝ) := by linarith
      _ = (ℓ.eta : ℝ) * (((s.B.rr : ℤ) : ℝ) + n / 2097152 + 14) := by ring
  have rows : ∀ i, s.B.o ≤ i → i ≤ s.B.n → (s.B.Γ.p i).2 ≤ -1 := fun i i1 i2 => by
    have lp := (s.B.Γ.lip 5 i (s.B.n - i) (by omega)).2
    rw [Nat.add_sub_cancel' i2, advFive, advFive, eT] at lp
    have a : (T : ℤ) + (s.B.Γ.p i).2 ≤ (s.B.n : ℤ) - s.B.o := by omega
    have a' : (T : ℝ) + ((s.B.Γ.p i).2 : ℝ) ≤ (s.B.n : ℝ) - s.B.o := by exact_mod_cast a
    have b : ((s.B.rr : ℤ) : ℝ) = (T : ℝ) - ((s.B.top : ℤ) : ℝ) := by rw [rd]; push_cast; ring
    have d : ((-(s.B.Γ.p s.B.o).2 : ℤ) : ℝ) ≤ ((s.B.top : ℤ) : ℝ) := by exact_mod_cast tp
    have f : ((s.B.Γ.p i).2 : ℝ) < 0 := by
      have g1 : n / 1048576 = 2 * (n / 2097152) := by ring
      have g2 : 36 ≤ n / 2097152 := by rw [le_div_iff₀ (by norm_num)]; linarith
      linarith
    have f' : (s.B.Γ.p i).2 < 0 := by exact_mod_cast f
    omega
  have last : ¬ LeftK x (s.B.Γ.p s.B.n) := fun l => by
    have a := l T eT
    have b := (k.lip (T - 9) 9).2
    rw [Nat.sub_add_cancel T9] at b
    push_cast at b; omega
  have ex : ∃ m, s.B.o ≤ m ∧ ¬ LeftK x (s.B.Γ.p m) := ⟨s.B.n, ol.le, last⟩
  obtain ⟨m, ⟨m1, m2⟩, mn⟩ : ∃ m, (s.B.o ≤ m ∧ ¬ LeftK x (s.B.Γ.p m)) ∧ ∀ i, i < m → ¬ (s.B.o ≤ i ∧ ¬ LeftK x (s.B.Γ.p i)) := ⟨Nat.find ex, Nat.find_spec ex, fun i hi => Nat.find_min ex hi⟩
  have left : ∀ i, s.B.o ≤ i → i < m → LeftK x (s.B.Γ.p i) := fun i i1 i2 => by by_contra q; exact mn i i2 ⟨i1, q⟩
  have mo : s.B.o < m := by
    rcases Nat.lt_or_ge s.B.o m with q | q
    · exact q
    · obtain rfl : m = s.B.o := by omega
      exact absurd (lk s.B.o al le_rfl).1 m2
  have ml : m ≤ s.B.n := by by_contra q; exact mn s.B.n (by omega) ⟨ol.le, last⟩
  have st := s.B.Γ.step (m - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at st
  have lm := left (m - 1) (by omega) (by omega)
  have r1 := rows (m - 1) (by omega) (by omega)
  have r2 := rows m (by omega) ml
  obtain ⟨b, hb⟩ := (k.left_step ⟨_, st⟩ lm (by omega) (by omega)).resolve_left m2
  have b2 : (s.B.Γ.p m).2 = -(b : ℤ) := by rw [hb]; rfl
  refine ⟨b, by omega, ?_, m, mo, ml, hb, left⟩
  rw [eT]
  obtain ⟨z, -, -, zr, -, zc⟩ := s.B.corner
  by_cases hi : s.B.top < -(s.B.Γ.p m).2
  · have zm := zc (m - 1) (by omega) (by omega) (by rw [Nat.sub_add_cancel (by omega : 1 ≤ m), g5, advFive]; exact hi)
    have ra := s.B.Γ.ray_adv (g := 5) (m - 1) (s.B.n - (m - 1)) (by omega) fun i i1 i2 => by rw [zr i (by omega) (by omega), g5]
    rw [Nat.add_sub_cancel' (by omega : m - 1 ≤ s.B.n), advFive, advFive, eT] at ra
    have a4 : ∀ v : ℤ × ℤ, advance (5 - 1) v = -v.1 - v.2 := fun v => by simp [advance, adv]
    rw [a4, a4, eT] at ra
    have lp := (s.B.Γ.lip 5 (m - 1) 1 (by omega)).2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m), advFive, advFive] at lp
    have t := KLine.ten k T9 (m := s.B.n - (m - 1)) xT (by
      have e : ((s.B.Γ.p s.B.n).1 - ((s.B.n - (m - 1) : ℕ) : ℤ), -(T : ℤ) + ((s.B.n - (m - 1) : ℕ) : ℤ)) = s.B.Γ.p (m - 1) := Prod.ext (by dsimp only; omega) (by dsimp only; omega)
      rw [e]; exact lm)
    push_cast at lp; omega
  · omega

/-- **the field `last`** -/
theorem last_I65 (Fl : ℓ.Full) (Up : ℓ.Upper) (Ab : ℓ.Above) (e1 : (1 : ℝ) ≤ ℓ.eta) (e6 : (ℓ.eta : ℝ) ≤ 1000000) (j0 : 0 ≤ J) (hn : farL lam ≤ n) (k : KLine x w) (wl : w + 6 ≤ lam) :
    LastGeo (radF (cstL ℓ J J₀ δ c₂ lam ps pc n)) (kSteps x (rowsF (cstL ℓ J J₀ δ c₂ lam ps pc n))) (cstL ℓ J J₀ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) n) x (w + 6) (InvW x n) := by
  obtain ⟨-, -, -, -, a5, a6, a7, -⟩ := consts e1 e6 hn k.w0 wl
  exact last_geo (η := ℓ.eta) (room_cst e1 j0 hn) (fareG Fl Up Ab) rfl le_rfl k le_rfl a5 a6 a7 _ fun A B t L h c => cut_I A B t L h c

end

theorem adv_le_two (v : ℤ × ℤ) (h1 : -2 ≤ v.1 ∧ v.1 ≤ 2) (h2 : -2 ≤ v.2 ∧ v.2 ≤ 2) (h3 : -2 ≤ v.1 + v.2 ∧ v.1 + v.2 ≤ 2) (j : ℤ) : advance j v ≤ 2 := by
  unfold advance adv; split_ifs <;> omega

/-- **the invariant at the beginning of a try** (I7, I11; part of `begins`): the first ray is straight, every recorded point that is not far lies right of `K'` and below the row of `A` -/
theorem inv_first {x : ℕ → ℤ} {w : ℤ} (k : KLine x w) {n : ℝ} {A : Past} {B : Board} {L : Set (ℤ × ℤ)} {a : ℕ} (g0 : B.g = 0) (D0 : ∀ i, B.Γ.D i = 0) (pa : B.Γ.p B.a = kn x a) (line : n ≤ av 0 (B.Γ.p B.n)) (e0 : A.e = 0)
    (hL : ∀ y ∈ L, PtFar n y ∨ PtRight x y ∧ y.2 ≤ -3 * (a : ℤ) - 1) : InvW x n 0 A B L := by
  have al := B.a_le; have ol := B.o_lt
  refine ⟨by unfold Board.Low; rw [D0, g0]; norm_num, fun _ => e0, ?_, fun q => absurd q (by norm_num), ?_, fun q => absurd q (by norm_num), fun q => absurd q (by norm_num), fun q => absurd q (by norm_num), fun q => absurd q (by norm_num),
    fun q => absurd q (by norm_num), fun q => absurd q (by norm_num)⟩
  · rintro - v (⟨m, m1, m2, rfl⟩ | ⟨m, -, -, ne, -⟩)
    · intro j e
      have f := B.Γ.flat B.a (m - B.a) (by omega) fun i _ _ => D0 i
      rw [Nat.add_sub_cancel' m1.le, pa] at f
      rw [f] at e ⊢
      obtain rfl : a = j := by have e : -(a : ℤ) = -(j : ℤ) := e; omega
      change x a < x a + ((m - B.a : ℕ) : ℤ); omega
    · exact absurd ((D0 _).trans (D0 _).symm) ne
  · rintro - y hy
    rcases hL y hy with q | ⟨q, r⟩
    · exact Or.inl q
    by_cases fa : PtFar n y
    · exact Or.inl fa
    refine Or.inr ⟨q, Or.inr ⟨by omega, ((y.1 + y.2 % 3) / 3, y.2 / 3), ?_, fun j => ?_⟩⟩
    · refine right_bare D0 (by rw [pa]; change y.2 / 3 < -(a : ℤ); omega) ?_ ?_
      · have b := B.base B.a (by omega)
        rw [g0, adv0_fst, adv0_fst, pa] at b
        have b : (B.Γ.p 0).1 ≤ x a := b
        have t := q (-y.2).toNat (by omega)
        have l1 := (k.lip a ((-y.2).toNat / 3 - a)).1
        rw [Nat.add_sub_cancel' (by omega : a ≤ (-y.2).toNat / 3)] at l1
        have st := k.step ((-y.2).toNat / 3)
        unfold kf at t
        have : 3 * x a < y.1 := by
          rcases st with h | h <;> rw [h] at t
          · simp at t; omega
          · have : (0 : ℤ) ≤ ((((-y.2).toNat % 3 : ℕ) : ℤ)) := by positivity
            ring_nf at t; omega
        change (B.Γ.p 0).1 ≤ (y.1 + y.2 % 3) / 3; omega
      · have t : av 0 y ≤ 3 * n := by by_contra h; exact fa ⟨0, by linarith⟩
        unfold av at t line; rw [adv0_fst] at t line
        have t' : y.1 ≤ 3 * (B.Γ.p B.n).1 := by
          have : (y.1 : ℝ) ≤ 3 * ((B.Γ.p B.n).1 : ℝ) := by linarith
          exact_mod_cast this
        change (y.1 + y.2 % 3) / 3 ≤ (B.Γ.p B.n).1; omega
    · exact adv_le_two _ (show -2 ≤ y.1 - 3 * ((y.1 + y.2 % 3) / 3) ∧ y.1 - 3 * ((y.1 + y.2 % 3) / 3) ≤ 2 by omega) (show -2 ≤ y.2 - 3 * (y.2 / 3) ∧ y.2 - 3 * (y.2 / 3) ≤ 2 by omega)
        (show -2 ≤ y.1 - 3 * ((y.1 + y.2 % 3) / 3) + (y.2 - 3 * (y.2 / 3)) ∧ y.1 - 3 * ((y.1 + y.2 % 3) / 3) + (y.2 - 3 * (y.2 / 3)) ≤ 2 by omega) j

/-- **what is left for one line at one place**: six fields, all for `I = InvW x n` -/
structure RestAt (ℓ : Gen.Line) (c : Params) (lam : ℕ) (x : ℕ → ℤ) (w : ℤ) (f₁ : ℝ) : Prop where
  keep : KeepU c (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) c.n) x (w + 6) (InvW x c.n) QLow
  six : ∀ (s : WalkF ℓ c lam x w (InvW x c.n)) (l : List ℕ) (T N : ℕ), s.ph ≤ 5 → ¬ s.start → s.B.Sound l T N → ∀ t : Fin 7 → WalkF ℓ c lam x w (InvW x c.n), (∀ i : Fin 7, ((i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → TrT ℓ QLow s l N i (t i)) → ¬ s.Low →
    (s.ph = 0 → Clear0 x s.B.Γ.p s.B.o s.B.n) → UnitW (regP (radF c) x s) (kSteps x (rowsF c)) f₁ (fitW (radF c) (kSteps x (rowsF c)) s) s.mark.past s.B ((Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).map fun f : ℕ => (f : ℝ) / 10000) fun i => (t i).B
  quiet : ∀ (s : WalkF ℓ c lam x w (InvW x c.n)) (l : List ℕ) (T N : ℕ), s.ph ≤ 5 → ¬ s.start → s.B.Sound l T N → ∀ t : Fin 7 → WalkF ℓ c lam x w (InvW x c.n), (∀ i : Fin 7, ((i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → TrT ℓ QLow s l N i (t i)) → ¬ s.Low →
    (s.ph = 0 → Clear0 x s.B.Γ.p s.B.o s.B.n) → ∀ u ∈ fitW (radF c) (kSteps x (rowsF c)) s, KeepsQuiet (quietN (radF c) x s.ph) (kSteps x (rowsF c)) s.B (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length u
  turn : TurnGeo (radF c) (kSteps x (rowsF c)) c (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) c.n) x (w + 6) (InvW x c.n)
  begins : ∀ m : Model, Cored (kSteps x (rowsF c)) f₁ m → BeginR c (14 * (ℓ.eta : ℝ)) (wideL lam) (lawL ℓ c lam x w (InvW x c.n)) m.ens (fitW (radF c) (kSteps x (rowsF c)))
  sees : SeesEndW ℓ QLow c (14 * (ℓ.eta : ℝ)) (wideL lam) x (w + 6) (InvW x c.n) (radF c) (kSteps x (rowsF c)) f₁

def RestW (ℓ : Gen.Line) : Prop := ∀ f₁ : ℝ, 0 < f₁ → f₁ < 1 → (∀ k, seven k ≤ f₁) → ∀ w : ℤ, ∃ J' : ℝ, ∀ (J : ℝ) (J₀ : ℕ) (δ c₂ : ℝ), J' ≤ J → 0 < δ → 0 < c₂ → ∃ lam₁ : ℕ, ∀ lam, lam₁ ≤ lam → 12 ≤ lam →
  ∃ N₁ : ℝ, ∀ n, N₁ ≤ n → ∀ x, KLine x w → RestAt ℓ (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) (pcF f₁) n) lam x w f₁

/-- **`LeftW` from the six fields that are left** (`low`, `clear0`, `last`, `reach` are proved) -/
theorem leftW_of_rest {ℓ : Gen.Line} (Fl : ℓ.Full) (Up : ℓ.Upper) (Ab : ℓ.Above) (e6 : ℓ.eta ≤ 1000000) (H : RestW ℓ) : LeftW ℓ := by
  intro f₁ f0 f1 f7 w
  have e1 : (1 : ℝ) ≤ ℓ.eta := by exact_mod_cast Fl.pos
  have e6' : (ℓ.eta : ℝ) ≤ 1000000 := by exact_mod_cast e6
  obtain ⟨J', H⟩ := H f₁ f0 f1 f7 w
  refine ⟨max J' (2 * (ℓ.eta : ℝ)), fun J J₀ δ c₂ hJ d1 d2 => ?_⟩
  obtain ⟨lam₁, H⟩ := H J J₀ δ c₂ ((le_max_left _ _).trans hJ) d1 d2
  have hJ' : 2 * (ℓ.eta : ℝ) ≤ J := (le_max_right _ _).trans hJ
  refine ⟨max lam₁ (w + 6).toNat, fun lam hl l12 => ?_⟩
  obtain ⟨N₁, H⟩ := H lam ((le_max_left _ _).trans hl) l12
  have wl : w + 6 ≤ lam := by have := (le_max_right lam₁ (w + 6).toNat).trans hl; omega
  refine ⟨max N₁ (farL lam), fun n hn x k => ⟨InvW x n, ?_⟩⟩
  have R := H n ((le_max_left _ _).trans hn) x k
  have hn' : farL lam ≤ n := (le_max_right _ _).trans hn
  exact ⟨low_I, fun s p0 ns _ ty => clear0_I e1 hJ' k s p0 ns ty, R.keep, R.six, R.quiet, R.turn, last_I65 Fl Up Ab e1 e6' (by linarith) hn' k wl, R.begins, fun s p6 ns _ far hX => reach_I e1 hn' k s p6 ns far hX, R.sees⟩

end KagomeFront

#print axioms KagomeFront.Walk.row_ge
#print axioms KagomeFront.clear0_I
#print axioms KagomeFront.reach_I
#print axioms KagomeFront.last_I65
#print axioms KagomeFront.inv_first
#print axioms KagomeFront.leftW_of_rest
