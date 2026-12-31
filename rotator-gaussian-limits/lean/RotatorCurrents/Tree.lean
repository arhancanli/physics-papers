/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Walk
import RotatorCurrents.Pairings
import Mathlib.GroupTheory.Perm.Fin

/-! # The defect of Wick's rule on a finite graph

`0 ≤ ∑_σ ∏_i G(x_i, y_σ(i)) - <∏ p_{x_i} p*_{y_i}> ≤ ∑_σ ∑_{i<j} P(w_i and w_j meet) ∏_l G(x_l, y_σ(l))`, where `w_i` are independent walks,
`w_i` with the law of the walk from `x_i` to `y_σ(i)` in a single current. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped Classical Nat

namespace RotatorCurrents

noncomputable section

variable {V E₀ : Type*} [Fintype V] [Fintype E₀] {src tgt : E₀ → V} {b : E₀ → ℝ}

/-- `P^{xy}(the walk visits exactly the vertices of A)`. -/
def rangeLaw (src tgt : E₀ → V) (b : E₀ → ℝ) (x y : V) (A : Finset V) : ℝ := prob src tgt b ∅ (pt x - pt y) fun _ pos π => walkRange pos π x = A

/-- `P^{xy} × P^{zt} (the two walks have a common vertex)`. -/
def meet (src tgt : E₀ → V) (b : E₀ → ℝ) (x y z t : V) : ℝ :=
  ∑ A : Finset V, ∑ B : Finset V, if Disjoint A B then 0 else rangeLaw src tgt b x y A * rangeLaw src tgt b z t B

/-- `B` is the set `A`. -/
def Is (A B : Finset V) : Prop := B = A

lemma mem_walkRange {E : Type*} [Fintype E] {pos : Half E → V} {π : Half E → Half E} {x v : V} : v ∈ walkRange pos π x ↔ Meets pos π x v := by
  simp only [walkRange, strands, mem_image, mem_filter, mem_univ, true_and, Meets]
  exact ⟨fun ⟨g, ⟨h, h1, h2, h3⟩, hg⟩ => ⟨h, g, h1, h2, hg, h3⟩, fun ⟨h, g, h1, h2, hg, h3⟩ => ⟨g, ⟨h, h1, h2, h3⟩, hg⟩⟩

lemma rangeLaw_nonneg (hb : ∀ e, 0 ≤ b e) (x y : V) (A : Finset V) : 0 ≤ rangeLaw src tgt b x y A := (prob_mem hb _ _ _).1

/-- The probabilities of all ranges add up to one (when `G(x,y) ≠ 0`). -/
lemma rangeLaw_sum (hb : ∀ e, 0 ≤ b e) (x y : V) : Zc src tgt b (pt x - pt y) * ∑ A, rangeLaw src tgt b x y A = Zc src tgt b (pt x - pt y) := by
  rw [mul_sum]
  simp only [rangeLaw, Zc_mul_prob hb]
  rw [← (total_sum (b := b) (univ : Finset (Finset V)) fun A _ => summable_total fun n f => ratio_abs f ∅ (pt x - pt y) _).2]
  refine tsum_congr fun n => sum_congr rfl fun f _ => ?_
  beta_reduce
  congr 1
  have h1 : (cfg (posOf src tgt f) ∅ (pt x - pt y)).card
      = ∑ A, ((cfg (posOf src tgt f) ∅ (pt x - pt y)).filter fun c => Is A (walkRange (posOf src tgt f) c.2 x)).card := by
    convert card_eq_sum_card_fiberwise (s := cfg (posOf src tgt f) ∅ (pt x - pt y)) (f := fun c => walkRange (posOf src tgt f) c.2 x) (t := univ)
      (fun _ _ => mem_coe.2 (mem_univ _)) using 1
    exact sum_congr rfl fun A _ => congrArg card (filter_congr fun _ _ => Iff.rfl)
  unfold Is at h1
  rw [← sum_div, ← Nat.cast_sum, ← h1, card_cfg, Nat.cast_mul, mul_div_cancel_right₀ _ (by exact_mod_cast (choicesOff_pos _ _ _).ne')]

/-- `G(x,y) P^{xy}(range = A)` as a sum over walks. -/
lemma rangeLaw_walks (hb : ∀ e, 0 ≤ b e) {x y : V} (hxy : x ≠ y) (A : Finset V) :
    total b (fun _ g => (if Is A (verts (posOf src tgt g)) then ((walks (posOf src tgt g) ∅ x y).card : ℝ) else 0) * ZK src tgt b (time (posOf src tgt g) ∅) 0)
      = Zc src tgt b 0 * (corr src tgt b (pt x - pt y) * rangeLaw src tgt b x y A) := by
  rw [← walk_law hb (by simp) hxy (by simp) (Is A), corr, ← mul_assoc, mul_div_cancel₀ _ (Zc_zero_pos hb).ne']; rfl

/-! ## One step -/

lemma ZK_nonneg (hb : ∀ e, 0 ≤ b e) (K : V → ℕ) (s : V → ℤ) : 0 ≤ ZK src tgt b K s :=
  total_nonneg hb fun _ _ => mul_nonneg (Nat.cast_nonneg _) (loc_nonneg _ _)

lemma ZK_time (hb : ∀ e, 0 ≤ b e) (K T : V → ℕ) (s : V → ℤ) : ZK src tgt b (K + T) s * ∏ v, ((T v)! : ℝ) ≤ Zc src tgt b s := by
  rw [mul_comm, ZK, ← total_smul]
  refine total_mono' hb (((fine_bd (b := b) (C := 1) fun n f => orient_bd (src := src) (tgt := tgt) f s (loc_nonneg _ (K + T)) (loc_le_one _ _)).mul_left
    (∏ v, ((T v)! : ℝ))).congr fun n => by rw [mul_sum]; exact sum_congr rfl fun f _ => by ring) (summable_total fun _ f => orient_le f s) fun n f => ?_
  have := mul_le_mul_of_nonneg_left (loc_time (half (posOf src tgt f)) K T) (Nat.cast_nonneg (α := ℝ) (orient (posOf src tgt f) s).card)
  calc _ = ((orient (posOf src tgt f) s).card : ℝ) * (loc (half (posOf src tgt f)) (K + T) * ∏ v, ((T v)! : ℝ)) := by ring
    _ ≤ _ := this
    _ = _ := mul_one _

/-- The sums over walks converge. -/
lemma walk_fine (hb : ∀ e, 0 ≤ b e) {U : Set V} {x y : V} (hxy : x ≠ y) (K : V → ℕ) (s : V → ℤ) (Q : Finset V → Prop) :
    Fine b fun _ g => (if Q (verts (posOf src tgt g)) then ((walks (posOf src tgt g) U x y).card : ℝ) else 0) * ZK src tgt b (K + time (posOf src tgt g) U) s := by
  refine fine_bd (C := Zc src tgt b s) fun n g => ?_
  have z := ZK_nonneg (src := src) (tgt := tgt) hb (K + time (posOf src tgt g) U) s
  have o := orient_le (src := src) (tgt := tgt) g (pt x - pt y)
  rw [Nat.abs_cast] at o
  have w := walks_le (pos := posOf src tgt g) (U := U) hxy
  have T0 : 0 ≤ ∏ v, ((time (posOf src tgt g) U v)! : ℝ) := prod_nonneg fun _ _ => by positivity
  have w' : (if Q (verts (posOf src tgt g)) then ((walks (posOf src tgt g) U x y).card : ℝ) else 0) ≤ (walks (posOf src tgt g) U x y).card := by split_ifs <;> simp
  have w0 : (0 : ℝ) ≤ if Q (verts (posOf src tgt g)) then ((walks (posOf src tgt g) U x y).card : ℝ) else 0 := by split_ifs <;> positivity
  rw [abs_of_nonneg (mul_nonneg w0 z)]
  calc _ ≤ ((orient (posOf src tgt g) (pt x - pt y)).card * ∏ v, ((time (posOf src tgt g) U v)! : ℝ)) * ZK src tgt b (K + time (posOf src tgt g) U) s :=
        mul_le_mul_of_nonneg_right (w'.trans w) z
    _ = (ZK src tgt b (K + time (posOf src tgt g) U) s * ∏ v, ((time (posOf src tgt g) U v)! : ℝ)) * (orient (posOf src tgt g) (pt x - pt y)).card := by ring
    _ ≤ Zc src tgt b s * 2 ^ n := mul_le_mul (ZK_time hb K _ s) o (Nat.cast_nonneg _) (Zc_nonneg hb s)

lemma ends_unique {E : Type*} [Fintype E] {pos : Half E → V} {s : V → ℤ} {x y y' : V} (sx : s x = 1) {c : (E → Bool) × (Half E → Half E)}
    (hc : c ∈ cfg pos ∅ s) (h : EndsAt pos c.2 x y) (h' : EndsAt pos c.2 x y') : y = y' := by
  obtain ⟨hπ, hs⟩ := mem_cfg.1 hc
  obtain ⟨k, -, -, -, q⟩ := free_one hπ (v := x) (by simp) (Or.inl (by rw [hs, sx]))
  obtain ⟨h1, g1, p1, p2, p3, p4, p5, p6⟩ := h
  obtain ⟨h2, g2, r1, r2, r3, r4, r5, r6⟩ := h'
  obtain rfl := q h1 p1 p2
  obtain rfl := q h2 r1 r2
  rw [← p3, ← r3, Conn.end_unique hπ.invol p2 p4 r4 p6 r6 p5 r5]

/-- Weight of an event beside given walks with the local time `K`. -/
def event (src tgt : E₀ → V) (K : V → ℕ) (s : V → ℤ) (P : ∀ n, (Half (Fin n) → V) → (Half (Fin n) → Half (Fin n)) → Prop) : ∀ n, (Fin n → E₀) → ℝ := fun n f =>
  (((cfg (posOf src tgt f) ∅ s).filter fun c => P n (posOf src tgt f) c.2).card : ℝ) / choicesOff (posOf src tgt f) ∅ s * loc (half (posOf src tgt f)) K

lemma event_fine (b : E₀ → ℝ) (K : V → ℕ) (s : V → ℤ) (P : ∀ n, (Half (Fin n) → V) → (Half (Fin n) → Half (Fin n)) → Prop) : Fine b (event src tgt K s P) :=
  fine_bd (C := 1) fun n f => by
    unfold event
    rw [abs_mul, abs_of_nonneg (loc_nonneg _ K), one_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (loc_le_one _ K)).trans (ratio_abs f ∅ s _)

/-- The currents with divergence `s` contain those whose strand from `x` ends at one of the different points `y_j` and has a given range. -/
lemma ZK_ge (hb : ∀ e, 0 ≤ b e) {k : ℕ} {s : V → ℤ} {x : V} {y : Fin k → V} (hy : Function.Injective y) (sx : s x = 1) (sy : ∀ j, s (y j) = -1)
    (hs : ∀ v, (s v).natAbs ≤ 1) (K : V → ℕ) :
    ∑ j, ∑ A : Finset V, total b (fun _ g => (if Is A (verts (posOf src tgt g)) then ((walks (posOf src tgt g) ∅ x (y j)).card : ℝ) else 0)
      * ZK src tgt b (K + time (posOf src tgt g) ∅) (s - pt x + pt (y j))) ≤ ZK src tgt b K s := by
  let F : Fin k → Finset V → ∀ n, (Fin n → E₀) → ℝ := fun j A => event src tgt K s fun _ pos π => EndsWith pos π x (y j) (Is A)
  have h1 : ∀ j A, total b (fun _ g => (if Is A (verts (posOf src tgt g)) then ((walks (posOf src tgt g) ∅ x (y j)).card : ℝ) else 0)
      * ZK src tgt b (K + time (posOf src tgt g) ∅) (s - pt x + pt (y j))) = total b (F j A) := fun j A => by
    exact (walk_split (src := src) (tgt := tgt) (b := b) (U := ∅) (by simp) sx (Or.inr (sy j)) (fun v _ => hs v) (K := K) (fun _ h => absurd h (by simp)) (Is A)).symm
  rw [sum_congr rfl fun j _ => sum_congr rfl fun A _ => h1 j A]
  have fin1 : ∀ j A, Fine b (F j A) := fun j A => event_fine b K s _
  have h2 : ∀ j, Fine b (fun n f => ∑ A, F j A n f) ∧ total b (fun n f => ∑ A, F j A n f) = ∑ A, total b (F j A) := fun j =>
    total_sum (b := b) univ fun A _ => fin1 j A
  have h3 := total_sum (b := b) (univ : Finset (Fin k)) (F := fun j n f => ∑ A, F j A n f) fun j _ => (h2 j).1
  rw [← sum_congr rfl fun j _ => (h2 j).2, ← h3.2]
  refine total_mono' hb h3.1 (fine_bd (C := 1) fun n f => orient_bd f s (loc_nonneg _ K) (loc_le_one _ K)) fun n f => ?_
  simp only [F, event, ← sum_mul, ← sum_div]
  refine mul_le_mul_of_nonneg_right ?_ (loc_nonneg _ K)
  rw [div_le_iff₀ (by exact_mod_cast choicesOff_pos _ _ _)]
  have h4 : ∑ j, ∑ A : Finset V, ((cfg (posOf src tgt f) ∅ s).filter fun c => EndsWith (posOf src tgt f) c.2 x (y j) (Is A)).card
      ≤ (cfg (posOf src tgt f) ∅ s).card := by
    simp only [card_filter]
    rw [sum_congr rfl fun j _ => sum_comm, sum_comm, card_eq_sum_ones]
    refine sum_le_sum fun c hc => ?_
    have h5 : ∀ j, ∑ A : Finset V, (if EndsWith (posOf src tgt f) c.2 x (y j) (Is A) then 1 else 0)
        = if EndsAt (posOf src tgt f) c.2 x (y j) then 1 else 0 := fun j => by
      by_cases q : EndsAt (posOf src tgt f) c.2 x (y j) <;> simp [EndsWith, q, Is]
    rw [sum_congr rfl fun j _ => h5 j, ← card_filter]
    exact card_le_one.2 fun i hi j hj => hy (ends_unique sx hc (mem_filter.1 hi).2 (mem_filter.1 hj).2)
  rw [card_cfg] at h4
  exact_mod_cast h4

/-! ## Walks that are pairwise disjoint -/

/-- Sum over all pairings `σ` and all pairwise disjoint sets `A_i`, disjoint from `B`, of `∏ w(x_i, y_σ(i), A_i)`. -/
def apart (w : V → V → Finset V → ℝ) {k : ℕ} (x y : Fin k → V) (B : Finset V) : ℝ :=
  ∑ σ : Equiv.Perm (Fin k), ∑ A : Fin k → Finset V, if (∀ i, Disjoint B (A i)) ∧ ∀ i j, i ≠ j → Disjoint (A i) (A j) then ∏ i, w (x i) (y (σ i)) (A i) else 0

/-- The other end points when `y_j` is taken away. -/
def others {k : ℕ} (y : Fin (k + 1) → V) (j : Fin (k + 1)) : Fin k → V := fun i => y (Equiv.swap 0 j i.succ)

lemma sum_perm_succ {k : ℕ} {M : Type*} [AddCommMonoid M] (F : Equiv.Perm (Fin (k + 1)) → M) :
    ∑ σ, F σ = ∑ j, ∑ σ : Equiv.Perm (Fin k), F (Equiv.Perm.decomposeFin.symm (j, σ)) := by
  rw [← Fintype.sum_prod_type' fun j σ => F (Equiv.Perm.decomposeFin.symm (j, σ))]
  exact (Equiv.sum_comp Equiv.Perm.decomposeFin.symm F).symm

lemma apart_succ (w : V → V → Finset V → ℝ) {k : ℕ} (x y : Fin (k + 1) → V) (B : Finset V) :
    apart w x y B = ∑ j, ∑ A : Finset V, if Disjoint B A then w (x 0) (y j) A * apart w (fun i => x i.succ) (others y j) (B ∪ A) else 0 := by
  unfold apart
  rw [sum_perm_succ]
  refine sum_congr rfl fun j _ => ?_
  have h1 : ∀ σ : Equiv.Perm (Fin k), ∑ A : Fin (k + 1) → Finset V, (if (∀ i, Disjoint B (A i)) ∧ ∀ i j, i ≠ j → Disjoint (A i) (A j)
        then ∏ i, w (x i) (y (Equiv.Perm.decomposeFin.symm (j, σ) i)) (A i) else 0)
      = ∑ A₀ : Finset V, ∑ A : Fin k → Finset V, if Disjoint B A₀ then w (x 0) (y j) A₀ * (if (∀ i, Disjoint (B ∪ A₀) (A i)) ∧ ∀ i j, i ≠ j → Disjoint (A i) (A j)
        then ∏ i, w (x i.succ) (others y j (σ i)) (A i) else 0) else 0 := fun σ => by
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (k + 1) => Finset V)]
    refine sum_congr rfl fun A _ => ?_
    obtain ⟨A₀, A⟩ := A
    have c : ((∀ i, Disjoint B (Fin.consEquiv (fun _ : Fin (k + 1) => Finset V) (A₀, A) i)) ∧ ∀ i j, i ≠ j →
        Disjoint (Fin.consEquiv (fun _ : Fin (k + 1) => Finset V) (A₀, A) i) (Fin.consEquiv (fun _ : Fin (k + 1) => Finset V) (A₀, A) j))
        ↔ Disjoint B A₀ ∧ (∀ i, Disjoint (B ∪ A₀) (A i)) ∧ ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
      have e0 : Fin.consEquiv (fun _ : Fin (k + 1) => Finset V) (A₀, A) 0 = A₀ := rfl
      have e1 : ∀ i : Fin k, Fin.consEquiv (fun _ : Fin (k + 1) => Finset V) (A₀, A) i.succ = A i := fun _ => rfl
      simp only [Fin.forall_fin_succ, e0, e1, disjoint_union_left]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨-, h3⟩, h4⟩
        exact ⟨h1, fun i => ⟨h2 i, h3 i (Fin.succ_ne_zero i).symm⟩, fun i j hij => (h4 i).2 j fun H => hij (Fin.succ_injective _ H)⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, fun i => (h2 i).1⟩, ⟨fun H => absurd rfl H, fun i _ => (h2 i).2⟩, fun i => ⟨fun _ => (h2 i).2.symm, fun j hij => h3 i j fun H => hij (by rw [H])⟩⟩
    have pr : ∏ i, w (x i) (y (Equiv.Perm.decomposeFin.symm (j, σ) i)) (Fin.consEquiv (fun _ : Fin (k + 1) => Finset V) (A₀, A) i)
        = w (x 0) (y j) A₀ * ∏ i, w (x i.succ) (others y j (σ i)) (A i) := by
      rw [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      rw [Equiv.Perm.decomposeFin_symm_apply_succ]; rfl
    rw [pr]
    by_cases h1 : Disjoint B A₀
    · by_cases h2 : (∀ i, Disjoint (B ∪ A₀) (A i)) ∧ ∀ i j, i ≠ j → Disjoint (A i) (A j)
      · rw [ite_eq_left (c.2 ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]
      · rw [ite_eq_right fun H => h2 (c.1 H).2, ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right fun H => h1 (c.1 H).1, ite_eq_right h1]
  rw [sum_congr rfl fun σ _ => h1 σ, sum_comm]
  refine sum_congr rfl fun A₀ _ => ?_
  by_cases h : Disjoint B A₀
  · simp only [h, ite_true, mul_sum]
  · simp [h]

lemma apart_nonneg {w : V → V → Finset V → ℝ} (hw : ∀ x y A, 0 ≤ w x y A) {k : ℕ} (x y : Fin k → V) (B : Finset V) : 0 ≤ apart w x y B :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> [exact prod_nonneg fun _ _ => hw _ _ _; exact le_rfl]

/-! ## Charges of different points -/

lemma points_charge {k : ℕ} {x : Fin k → V} (hx : Function.Injective x) (v : V) : (∑ i, pt (x i)) v = if v ∈ Set.range x then (1 : ℤ) else 0 := by
  have : ∑ i, pt (x i) = ∑ y ∈ univ.image x, pt y := (sum_image fun _ _ _ _ h => hx h).symm
  rw [this, set_charge]; simp

lemma others_injective {k : ℕ} {y : Fin (k + 1) → V} (hy : Function.Injective y) (j : Fin (k + 1)) : Function.Injective (others y j) :=
  fun _ _ h => Fin.succ_injective _ ((Equiv.swap 0 j).injective (hy h))

lemma others_sum {k : ℕ} (x y : Fin (k + 1) → V) (j : Fin (k + 1)) :
    ∑ i, pt (x i) - ∑ i, pt (y i) - pt (x 0) + pt (y j) = ∑ i : Fin k, pt (x i.succ) - ∑ i, pt (others y j i) := by
  have h1 : ∑ i, pt (y i) = pt (y j) + ∑ i, pt (others y j i) := by
    rw [← Equiv.sum_comp (Equiv.swap 0 j) fun i => pt (y i), Fin.sum_univ_succ, Equiv.swap_apply_left]; rfl
  rw [h1, Fin.sum_univ_succ]; abel

lemma time_verts {n : ℕ} (g : Fin n → E₀) {v : V} (h : v ∉ verts (posOf src tgt g)) (U : Set V) : time (posOf src tgt g) U v = 0 := by
  have : deg (posOf src tgt g) v = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ hk => h (by rw [← hk]; exact mem_image_of_mem _ (mem_univ k)))
  unfold time half; rw [this]; simp

/-- One walk with the range `A`, beside given walks in the set `B`: the rest attracts it. -/
lemma one_step (hb : ∀ e, 0 ≤ b e) {x y : V} (hxy : x ≠ y) {A B : Finset V} (dis : Disjoint B A) {K : V → ℕ} (hK : ∀ v, v ∉ B → K v = 0) {S : ℝ} (S0 : 0 ≤ S)
    {s : V → ℤ} (H : ∀ L : V → ℕ, (∀ v, v ∉ B ∪ A → L v = 0) → S * ZK src tgt b L 0 ≤ ZK src tgt b L s) :
    corr src tgt b (pt x - pt y) * rangeLaw src tgt b x y A * S * ZK src tgt b K 0
      ≤ total b fun _ g => (if Is A (verts (posOf src tgt g)) then ((walks (posOf src tgt g) ∅ x y).card : ℝ) else 0) * ZK src tgt b (K + time (posOf src tgt g) ∅) s := by
  have z0 := Zc_zero_pos (src := src) (tgt := tgt) hb
  let W : ∀ n, (Fin n → E₀) → ℝ := fun _ g => (if Is A (verts (posOf src tgt g)) then ((walks (posOf src tgt g) ∅ x y).card : ℝ) else 0)
    * ZK src tgt b (time (posOf src tgt g) ∅) 0
  have tW : total b W = Zc src tgt b 0 * (corr src tgt b (pt x - pt y) * rangeLaw src tgt b x y A) := rangeLaw_walks hb hxy A
  have fW : Fine b W := by
    have := walk_fine (src := src) (tgt := tgt) hb (U := ∅) hxy 0 0 (Is A)
    simpa only [zero_add] using this
  have e1 : corr src tgt b (pt x - pt y) * rangeLaw src tgt b x y A * S * ZK src tgt b K 0 = total b fun n g => (S * ZK src tgt b K 0 / Zc src tgt b 0) * W n g := by
    rw [total_smul _ W, tW]; field_simp
  rw [e1]
  refine total_mono' hb ((fW.mul_left (S * ZK src tgt b K 0 / Zc src tgt b 0)).congr fun n => by rw [mul_sum]; exact sum_congr rfl fun f _ => by ring)
    (walk_fine hb (U := ∅) hxy K s (Is A)) fun n g => ?_
  simp only [W]
  by_cases hg : Is A (verts (posOf src tgt g))
  swap
  · simp [hg]
  simp only [hg, ite_true]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have tA : ∀ v, v ∉ A → time (posOf src tgt g) ∅ v = 0 := fun v hv => time_verts g (by rw [show verts (posOf src tgt g) = A from hg]; exact hv) ∅
  have d1 := disjoint_walks (src := src) (tgt := tgt) hb (K := K) (K' := time (posOf src tgt g) ∅) fun v => by
    by_cases hv : v ∈ B
    · exact Or.inr (tA v (disjoint_left.1 dis hv))
    · exact Or.inl (hK v hv)
  refine le_trans ?_ (H (K + time (posOf src tgt g) ∅) fun v hv => by
    rw [mem_union, not_or] at hv
    rw [Pi.add_apply, hK v hv.1, tA v hv.2])
  rw [div_mul_eq_mul_div, div_le_iff₀ z0, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (d1.trans (le_of_eq (mul_comm _ _))) S0

/-- `G(x,y) P^{xy}(range = A)`. -/
def gA (src tgt : E₀ → V) (b : E₀ → ℝ) (x y : V) (A : Finset V) : ℝ := corr src tgt b (pt x - pt y) * rangeLaw src tgt b x y A

lemma gA_nonneg (hb : ∀ e, 0 ≤ b e) (x y : V) (A : Finset V) : 0 ≤ gA src tgt b x y A := mul_nonneg (corr_nonneg hb _) (rangeLaw_nonneg hb _ _ _)

/-- **Lower bound by disjoint walks**, beside given walks with the local time `K` in the set `B`. -/
theorem disjoint_pairings (hb : ∀ e, 0 ≤ b e) : ∀ {k : ℕ} (x y : Fin k → V), Function.Injective x → Function.Injective y → (∀ i j, x i ≠ y j) →
    ∀ (B : Finset V) (K : V → ℕ), (∀ v, v ∉ B → K v = 0) →
    apart (gA src tgt b) x y B * ZK src tgt b K 0 ≤ ZK src tgt b K (∑ i, pt (x i) - ∑ i, pt (y i)) := by
  intro k
  induction k with
  | zero =>
    intro x y _ _ _ B K _
    have : apart (gA src tgt b) x y B = 1 := by unfold apart; simp
    rw [this]; simp
  | succ k ih =>
    intro x y hx hy hxy B K hK
    have val : ∀ v, (∑ i, pt (x i) - ∑ i, pt (y i)) v = (if v ∈ Set.range x then (1 : ℤ) else 0) - if v ∈ Set.range y then 1 else 0 := fun v => by
      rw [Pi.sub_apply, points_charge hx, points_charge hy]
    have sx : (∑ i, pt (x i) - ∑ i, pt (y i)) (x 0) = 1 := by
      have : x 0 ∉ Set.range y := fun ⟨j, hj⟩ => hxy 0 j hj.symm
      rw [val]; simp only [Set.mem_range_self, this, ite_true, ite_false]; norm_num
    have sy : ∀ j, (∑ i, pt (x i) - ∑ i, pt (y i)) (y j) = -1 := fun j => by
      have : y j ∉ Set.range x := fun ⟨i, hi⟩ => hxy i j hi
      rw [val]; simp only [Set.mem_range_self, this, ite_true, ite_false]; norm_num
    have s1 : ∀ v, ((∑ i, pt (x i) - ∑ i, pt (y i)) v).natAbs ≤ 1 := fun v => by rw [val]; split_ifs <;> simp
    refine le_trans ?_ (ZK_ge hb hy sx sy s1 K)
    rw [apart_succ, sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [sum_mul]
    refine sum_le_sum fun A _ => ?_
    by_cases dis : Disjoint B A
    swap
    · rw [ite_eq_right dis, zero_mul]
      exact total_nonneg hb fun n g => mul_nonneg (by split_ifs <;> positivity) (ZK_nonneg hb _ _)
    rw [ite_eq_left dis, others_sum]
    exact one_step hb (hxy 0 j) dis hK (apart_nonneg (gA_nonneg hb) _ _ _) fun L hL =>
      ih (fun i => x i.succ) (others y j) (fun _ _ h => Fin.succ_injective _ (hx h)) (others_injective hy j) (fun i i' => hxy _ _) (B ∪ A) L hL

/-! ## The union bound -/

section union
variable {α : Type*} [Fintype α] {k : ℕ}

/-- The law of two of several independent variables. -/
lemma two_of_many {p : Fin k → α → ℝ} (h1 : ∀ i, ∑ a, p i a = 1) {i j : Fin k} (hij : i ≠ j) (R : α → α → Prop) :
    ∑ A : Fin k → α, (if R (A i) (A j) then ∏ l, p l (A l) else 0) = ∑ a, ∑ a', if R a a' then p i a * p j a' else 0 := by
  have h2 : ∀ a a', p i a * p j a' = ∑ A : Fin k → α, if A i = a ∧ A j = a' then ∏ l, p l (A l) else 0 := fun a a' => by
    have e1 : ∀ A : Fin k → α, (if A i = a ∧ A j = a' then ∏ l, p l (A l) else 0)
        = ∏ l, p l (A l) * ((if l = i then if A l = a then 1 else 0 else 1) * if l = j then if A l = a' then 1 else 0 else 1) := fun A => by
      rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq' univ i, prod_ite_eq' univ j]
      by_cases c1 : A i = a <;> by_cases c2 : A j = a' <;> simp [c1, c2]
    rw [sum_congr rfl fun A _ => e1 A, ← Fintype.prod_sum fun l c => p l c * ((if l = i then if c = a then 1 else 0 else 1) * if l = j then if c = a' then 1 else 0 else 1)]
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase (univ.erase i) _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩), prod_eq_one fun l hl => ?_]
    · simp [hij, hij.symm]
    · obtain ⟨l1, l2⟩ : l ≠ j ∧ l ≠ i := by simpa using hl
      simp [l1, l2, h1]
  simp only [h2]
  have h3 : ∀ a a', (if R a a' then ∑ A : Fin k → α, (if A i = a ∧ A j = a' then ∏ l, p l (A l) else 0) else 0)
      = ∑ A : Fin k → α, if A i = a ∧ A j = a' then (if R (A i) (A j) then ∏ l, p l (A l) else 0) else 0 := fun a a' => by
    by_cases r : R a a'
    · simp only [r, ite_true]
      refine sum_congr rfl fun A _ => ?_
      by_cases c : A i = a ∧ A j = a'
      · simp only [c, and_self, ite_true, r]
      · simp only [c, ite_false]
    · simp only [r, ite_false]
      refine (sum_eq_zero fun A _ => ?_).symm
      by_cases c : A i = a ∧ A j = a'
      · simp only [c, and_self, ite_true, r, ite_false]
      · simp only [c, ite_false]
  simp only [h3]
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_eq_single (A i) (fun a _ ha => sum_eq_zero fun a' _ => ite_eq_right fun H => ha H.1.symm) (fun h => absurd (mem_univ _) h),
    sum_eq_single (A j) (fun a' _ ha => ite_eq_right fun H => ha H.2.symm) (fun h => absurd (mem_univ _) h)]
  simp

/-- The part where two of the variables are in the relation `R` is at most the sum over the pairs. -/
lemma union_bound {p : Fin k → α → ℝ} {c : Fin k → ℝ} (hp : ∀ i a, 0 ≤ p i a) (hc : ∀ i, 0 ≤ c i) (h1 : ∀ i, c i * ∑ a, p i a = c i) {R : α → α → Prop}
    (hR : ∀ a a', R a a' → R a' a) :
    ∏ i, c i - ∑ A : Fin k → α, (if ∀ i j, i ≠ j → ¬R (A i) (A j) then ∏ i, c i * p i (A i) else 0)
      ≤ (∑ i, ∑ j, if i < j then ∑ a, ∑ a', if R a a' then p i a * p j a' else 0 else 0) * ∏ i, c i := by
  by_cases z : ∃ i, c i = 0
  · obtain ⟨i, hi⟩ := z
    have h2 : ∏ i, c i = 0 := prod_eq_zero (mem_univ i) hi
    have h3 : ∀ A : Fin k → α, ∏ i, c i * p i (A i) = 0 := fun A => prod_eq_zero (mem_univ i) (by rw [hi, zero_mul])
    simp [h2, h3]
  push Not at z
  have q1 : ∀ i, ∑ a, p i a = 1 := fun i => mul_left_cancel₀ (z i) (by rw [h1, mul_one])
  have c0 : 0 ≤ ∏ i, c i := prod_nonneg fun i _ => hc i
  have all : ∑ A : Fin k → α, ∏ i, p i (A i) = 1 := by rw [← Fintype.prod_sum]; exact prod_eq_one fun i _ => q1 i
  have e1 : ∏ i, c i - ∑ A : Fin k → α, (if ∀ i j, i ≠ j → ¬R (A i) (A j) then ∏ i, c i * p i (A i) else 0)
      = (∏ i, c i) * ∑ A : Fin k → α, if ∀ i j, i ≠ j → ¬R (A i) (A j) then 0 else ∏ i, p i (A i) := by
    have : ∏ i, c i = (∏ i, c i) * ∑ A : Fin k → α, ∏ i, p i (A i) := by rw [all, mul_one]
    conv_lhs => rw [this]
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun A _ => ?_
    split_ifs <;> simp [prod_mul_distrib]
  rw [e1, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ c0
  have e2 : ∀ i j, (if i < j then ∑ a, ∑ a', if R a a' then p i a * p j a' else 0 else 0)
      = ∑ A : Fin k → α, if i < j then (if R (A i) (A j) then ∏ l, p l (A l) else 0) else 0 := fun i j => by
    by_cases h : i < j
    · simp only [h, ite_true]; exact (two_of_many q1 h.ne R).symm
    · simp [h]
  simp only [e2]
  rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
  refine sum_le_sum fun A _ => ?_
  have P0 : 0 ≤ ∏ l, p l (A l) := prod_nonneg fun l _ => hp l _
  have t0 : ∀ i j, 0 ≤ if i < j then (if R (A i) (A j) then ∏ l, p l (A l) else 0) else 0 := fun i j => by split_ifs <;> [exact P0; exact le_rfl; exact le_rfl]
  by_cases good : ∀ i j, i ≠ j → ¬R (A i) (A j)
  · rw [ite_eq_left good]; exact sum_nonneg fun i _ => sum_nonneg fun j _ => t0 i j
  rw [ite_eq_right good]
  push Not at good
  obtain ⟨i, j, hij, r⟩ := good
  obtain ⟨i, j, hij, r⟩ : ∃ i j, i < j ∧ R (A i) (A j) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, r⟩
    · exact ⟨j, i, h, hR _ _ r⟩
  calc _ = if i < j then (if R (A i) (A j) then ∏ l, p l (A l) else 0) else 0 := by simp only [hij, r, ite_true]
    _ ≤ ∑ j, if i < j then (if R (A i) (A j) then ∏ l, p l (A l) else 0) else 0 := single_le_sum (f := fun j => if i < j then (if R (A i) (A j) then ∏ l, p l (A l) else 0) else 0) (fun j _ => t0 i j) (mem_univ j)
    _ ≤ _ := single_le_sum (f := fun i => ∑ j, if i < j then (if R (A i) (A j) then ∏ l, p l (A l) else 0) else 0) (fun i _ => sum_nonneg fun j _ => t0 i j) (mem_univ i)

end union

/-! ## Wick's rule and its defect -/

/-- (3.5) for distinct points, with permutations. -/
theorem wick_upper (hb : ∀ e, 0 ≤ b e) : ∀ {k : ℕ} (x y : Fin k → V), Function.Injective x → Function.Injective y → (∀ i j, x i ≠ y j) →
    corr src tgt b (∑ i, pt (x i) - ∑ i, pt (y i)) ≤ ∑ σ : Equiv.Perm (Fin k), ∏ i, corr src tgt b (pt (x i) - pt (y (σ i))) := by
  intro k
  induction k with
  | zero => intro x y _ _ _; simp [corr_zero hb]
  | succ k ih =>
    intro x y hx hy hxy
    have val : ∀ v, (∑ i, pt (x i) - ∑ i, pt (y i)) v = (if v ∈ Set.range x then (1 : ℤ) else 0) - if v ∈ Set.range y then 1 else 0 := fun v => by
      rw [Pi.sub_apply, points_charge hx, points_charge hy]
    have sx : (∑ i, pt (x i) - ∑ i, pt (y i)) (x 0) = 1 := by
      have : x 0 ∉ Set.range y := fun ⟨j, hj⟩ => hxy 0 j hj.symm
      rw [val]; simp only [Set.mem_range_self, this, ite_true, ite_false]; norm_num
    have step := pairing_step (src := src) (tgt := tgt) hb sx fun v hv => by rw [val] at hv ⊢; split_ifs at hv ⊢ <;> omega
    have fY : (univ.filter fun v => (∑ i, pt (x i) - ∑ i, pt (y i)) v = -1) = univ.image y := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_image]
      rw [val]
      constructor
      · intro H; by_contra K
        have : v ∉ Set.range y := fun ⟨j, hj⟩ => K ⟨j, hj⟩
        simp only [this, ite_false] at H; split_ifs at H <;> omega
      · rintro ⟨j, rfl⟩
        have : y j ∉ Set.range x := fun ⟨i, hi⟩ => hxy i j hi
        simp only [Set.mem_range_self, this, ite_true, ite_false]; norm_num
    rw [fY, sum_image fun _ _ _ _ h => hy h] at step
    refine step.trans ?_
    rw [sum_perm_succ]
    refine sum_le_sum fun j _ => ?_
    rw [others_sum]
    refine (mul_le_mul_of_nonneg_left (ih (fun i => x i.succ) (others y j) (fun _ _ h => Fin.succ_injective _ (hx h)) (others_injective hy j) fun i i' => hxy _ _)
      (corr_nonneg hb _)).trans (le_of_eq ?_)
    rw [mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero]
    congr 1
    exact prod_congr rfl fun i _ => by rw [Equiv.Perm.decomposeFin_symm_apply_succ]; rfl

/-- **The defect of Wick's rule** on every finite graph with couplings `≥ 0`, for `2k` different points. -/
theorem wick_defect (hb : ∀ e, 0 ≤ b e) {k : ℕ} {x y : Fin k → V} (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) :
    0 ≤ ∑ σ : Equiv.Perm (Fin k), ∏ i, corr src tgt b (pt (x i) - pt (y (σ i))) - corr src tgt b (∑ i, pt (x i) - ∑ i, pt (y i)) ∧
    ∑ σ : Equiv.Perm (Fin k), ∏ i, corr src tgt b (pt (x i) - pt (y (σ i))) - corr src tgt b (∑ i, pt (x i) - ∑ i, pt (y i))
      ≤ ∑ σ : Equiv.Perm (Fin k), (∑ i, ∑ j, if i < j then meet src tgt b (x i) (y (σ i)) (x j) (y (σ j)) else 0) * ∏ i, corr src tgt b (pt (x i) - pt (y (σ i))) := by
  refine ⟨sub_nonneg.2 (wick_upper hb x y hx hy hxy), ?_⟩
  have z0 := Zc_zero_pos (src := src) (tgt := tgt) hb
  have low := disjoint_pairings (src := src) (tgt := tgt) hb x y hx hy hxy ∅ 0 fun _ _ => rfl
  rw [ZK_zero, ZK_zero, ← le_div_iff₀ z0] at low
  change _ ≤ corr src tgt b _ at low
  refine (sub_le_sub_left low _).trans ?_
  unfold apart
  rw [← sum_sub_distrib]
  refine sum_le_sum fun σ _ => ?_
  have := union_bound (p := fun i A => rangeLaw src tgt b (x i) (y (σ i)) A) (c := fun i => corr src tgt b (pt (x i) - pt (y (σ i))))
    (fun i A => rangeLaw_nonneg hb _ _ _) (fun i => corr_nonneg hb _) (fun i => by
      unfold corr; rw [div_mul_eq_mul_div, rangeLaw_sum hb]) (R := fun A B => ¬Disjoint A B) fun A B h h' => h h'.symm
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · congr 1
    refine sum_congr rfl fun A _ => ?_
    simp only [disjoint_empty_left, implies_true, true_and, not_not, gA]
  · congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · rw [ite_eq_left h, ite_eq_left h, meet]
      exact sum_congr rfl fun A _ => sum_congr rfl fun B _ => by by_cases h : Disjoint A B <;> simp [h]
    · rw [ite_eq_right h, ite_eq_right h]

/-- **Tree bound for four points**: `0 ≤ G(x,y) G(z,t) + G(x,t) G(z,y) - <p_x p_z p*_y p*_t> ≤ G(x,y) G(z,t) P(meet) + G(x,t) G(z,y) P(meet)`. -/
theorem tree_bound (hb : ∀ e, 0 ≤ b e) {x z y t : V} (hxz : x ≠ z) (hxy : x ≠ y) (hxt : x ≠ t) (hzy : z ≠ y) (hzt : z ≠ t) (hyt : y ≠ t) :
    0 ≤ corr src tgt b (pt x - pt y) * corr src tgt b (pt z - pt t) + corr src tgt b (pt x - pt t) * corr src tgt b (pt z - pt y)
        - corr src tgt b (pt x + pt z - pt y - pt t) ∧
    corr src tgt b (pt x - pt y) * corr src tgt b (pt z - pt t) + corr src tgt b (pt x - pt t) * corr src tgt b (pt z - pt y)
        - corr src tgt b (pt x + pt z - pt y - pt t)
      ≤ meet src tgt b x y z t * (corr src tgt b (pt x - pt y) * corr src tgt b (pt z - pt t))
        + meet src tgt b x t z y * (corr src tgt b (pt x - pt t) * corr src tgt b (pt z - pt y)) := by
  have h := wick_defect (src := src) (tgt := tgt) hb (k := 2) (x := ![x, z]) (y := ![y, t])
    (fun i j h => by fin_cases i <;> fin_cases j <;> simp_all) (fun i j h => by fin_cases i <;> fin_cases j <;> simp_all)
    fun i j => by fin_cases i <;> fin_cases j <;> simp_all
  have u : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have ne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [u] at h
  simp only [sum_pair ne, Fin.sum_univ_two, Fin.prod_univ_two, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right, Matrix.cons_val_zero,
    Matrix.cons_val_one, lt_self_iff_false, ite_false, zero_add, add_zero, Fin.zero_lt_one, ite_true, Fin.not_lt_zero] at h
  rw [show (pt x + pt z - pt y - pt t : V → ℤ) = pt x + pt z - (pt y + pt t) by abel]
  exact h

end

end RotatorCurrents
