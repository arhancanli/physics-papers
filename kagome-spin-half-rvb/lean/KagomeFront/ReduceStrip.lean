/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.ReduceChannel

/-! # Lemma 8.3 for a board (line A)

`channel`: if a node of the chain lies in the strip `7 ≤ s ≤ L`, `1 ≤ y ≤ 4` over a long ray of the plan, (8.1) holds for the plan up to the end of the ray behind it (or for the whole plan, if the long ray
is the last one).  The new plan starts at the node of the strip with the largest `s`, and among these with the smallest `y`. -/

namespace KagomeFront.Board

open Pic Cost

variable {B : Board}

/-- the strip of Lemma 8.3 -/
def InStrip (r : List ℕ) (L : ℕ) (q : ℤ × ℤ) : Prop := 1 ≤ cY r q ∧ cY r q ≤ 4 ∧ 7 ≤ cS r q ∧ cS r q ≤ L

theorem extreme {r : List ℕ} {L : ℕ} (h : ∃ i, B.a ≤ i ∧ i ≤ B.o ∧ InStrip r L (B.turned.p i)) : ∃ y, B.a ≤ y ∧ y ≤ B.o ∧ InStrip r L (B.turned.p y) ∧
    ∀ i, B.a ≤ i → i ≤ B.o → InStrip r L (B.turned.p i) → 5 * cS r (B.turned.p i) - cY r (B.turned.p i) ≤ 5 * cS r (B.turned.p y) - cY r (B.turned.p y) := by
  classical
  obtain ⟨j, h0, h1, h2⟩ := h
  obtain ⟨m, m1, m2⟩ := Finset.exists_max_image ((Finset.range (B.o + 1)).filter fun i => B.a ≤ i ∧ InStrip r L (B.turned.p i)) (fun i => 5 * cS r (B.turned.p i) - cY r (B.turned.p i))
    ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h0, h2⟩⟩
  rw [Finset.mem_filter, Finset.mem_range] at m1
  exact ⟨m, m1.2.1, by omega, m1.2.2, fun i i0 i1 i2 => m2 i (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), i0, i2⟩)⟩

theorem rest_tail {x : ℕ} {z : List ℕ} (hz : z ≠ []) (h : Rest (x :: z)) : Rest z := by
  obtain ⟨y, z', rfl⟩ := List.exists_cons_of_ne_nil hz
  exact h.2

theorem lengths_tail {x : ℕ} {z : List ℕ} (hz : z ≠ []) (h : Lengths (x :: z)) : Rest z := by
  obtain ⟨y, z', rfl⟩ := List.exists_cons_of_ne_nil hz
  exact h.2

theorem rest_drop {S : List ℕ} (hS : S ≠ []) : ∀ r : List ℕ, Rest (r ++ S) → Rest S
  | [], h => h
  | x :: r, h => rest_drop hS r (rest_tail (by simp [hS]) h)

theorem lengths_drop {r q : List ℕ} {L M : ℕ} (h : Lengths (r ++ L :: M :: q)) : Rest (M :: q) := by
  cases r with
  | nil => exact h.2
  | cons x r =>
    have := lengths_tail (by simp) h
    exact rest_drop (by simp) (r ++ [L]) (by simpa using this)

theorem rest_last {M : ℕ} {q : List ℕ} (h : Rest (M :: q)) : 2 ≤ M ∧ (q = [] → 7 ≤ M) := ⟨rest_ge h M (by simp), fun e => by subst e; exact h⟩

theorem lengths_two {l : List ℕ} (h : Lengths l) : ∀ x ∈ l.tail, 2 ≤ x := by
  cases l with
  | nil => simp
  | cons x z =>
    by_cases hz : z = []
    · subst hz; simp
    · exact rest_ge (lengths_tail hz h)

theorem dirs_length : ∀ (l : List ℕ) (d : ℤ), (dirs d l).length = l.sum
  | [], d => rfl
  | x :: l, d => by simp [dirs, dirs_length l (d - 1)]

theorem ku_add (P : ℤ × ℤ) (j k : ℕ) (e : ℤ) : P + ku j e + ku k e = P + ku (j + k) e := by
  apply Prod.ext
  · change P.1 + (j : ℤ) * ux e + (k : ℤ) * ux e = P.1 + ((j + k : ℕ) : ℤ) * ux e; push_cast; ring
  · change P.2 + (j : ℤ) * uy e + (k : ℤ) * uy e = P.2 + ((j + k : ℕ) : ℤ) * uy e; push_cast; ring

theorem signs (g e : ℤ) : (adv g (ux e) (uy e) = 0 ∨ adv g (ux e) (uy e) = 1 ∨ adv g (ux e) (uy e) = -1) ∧ (adv g (ux (e - 1)) (uy (e - 1)) = 0 ∨ adv g (ux (e - 1)) (uy (e - 1)) = 1 ∨ adv g (ux (e - 1)) (uy (e - 1)) = -1) ∧
    (adv g (ux e) (uy e) = -1 → adv g (ux (e - 1)) (uy (e - 1)) ≤ 0) ∧ (adv g (ux e) (uy e) = 1 → 0 ≤ adv g (ux (e - 1)) (uy (e - 1))) := by
  have h1 : 0 ≤ g % 6 := by omega
  have h1' : g % 6 < 6 := by omega
  have h2 : 0 ≤ e % 6 := by omega
  have h2' : e % 6 < 6 := by omega
  have a : ∀ x y, adv g x y = adv (g % 6) x y := fun x y => adv_mod (by omega)
  rw [a, a, ux_mod (d := e) (d' := e % 6) (by omega), uy_mod (d := e) (d' := e % 6) (by omega), ux_mod (d := e - 1) (d' := e % 6 - 1) (by omega), uy_mod (d := e - 1) (d' := e % 6 - 1) (by omega)]
  clear a
  generalize g % 6 = c at *
  generalize e % 6 = k at *
  interval_cases c <;> interval_cases k <;> decide

section
variable {u n : ℕ} {e : ℤ} {P : ℤ × ℤ}
theorem two_a {t : ℕ} (ht : t ≤ u) : node P (List.replicate u e ++ List.replicate n (e - 1)) t = P + ku t e := by
  rw [node_append_left _ _ _ _ (by simpa using ht), node_replicate _ _ _ _ ht]
theorem two_b {k : ℕ} (hk : k ≤ n) : node P (List.replicate u e ++ List.replicate n (e - 1)) (u + k) = P + ku u e + ku k (e - 1) := by
  have := node_rep_end (X := List.replicate u e) (g := e - 1) (P := P) hk
  rw [List.length_replicate, node_replicate _ _ _ _ le_rfl] at this; exact this
theorem two_len : (List.replicate u e ++ List.replicate n (e - 1)).length = u + n := by simp
theorem two_dir {t : ℕ} (ht : t < (List.replicate u e ++ List.replicate n (e - 1)).length) :
    (List.replicate u e ++ List.replicate n (e - 1)).getD t 0 = e ∨ (List.replicate u e ++ List.replicate n (e - 1)).getD t 0 = e - 1 := by
  rw [two_len] at ht
  rcases Nat.lt_or_ge t u with c | c
  · left; rw [getD_left _ _ (by simpa using c), getD_replicate' _ c]
  · right; exact getD_rep_end (by simpa using c) (by simpa using ht)
end

theorem newCost_A (la : Bool) (u b M : ℕ) : newCost 0 la 0 (if u = 0 then [b + M] else [u, b + M]) = newA la u b M := by
  unfold newA
  split_ifs with h
  · rw [new_cons, b0, run_false]; simp [firstCost, restCost]
  · rw [new_cons, b0, run_false, Nat.zero_sub, rest_one, b0, run_false]; simp [firstCost]

theorem newCost_B (v : ℕ) : newCost 0 true 0 [v] = X wA true 0 v := by rw [new_cons, b0, run_false]; simp [firstCost, restCost]

/-- all parts together: one plan for every lost step -/
theorem assemble {la : Bool} {K r R : List ℕ} {ds : List ℤ} {y T N c : ℕ} {d : ℤ} (pre : Pre r) (hy : B.a ≤ y) (hyo : y ≤ B.o) (hT : T = 0 ∨ T = 1) (hN : N ≤ 3) (hR : dirs d R = ds) (h1 : 1 ≤ R.headD 0) (h2 : ∀ q ∈ R.tail, 2 ≤ q)
    (fit : Fits la (dirs 0 K) (B.turned.p y) ds) (side : B.turned.D y < ds.getD 0 0 ∧ ds.getD 0 0 ≤ B.turned.D y + 3) (hd : ∀ t, t < ds.length → ds.getD t 0 = er r ∨ ds.getD t 0 = er r - 1)
    (hs : 7 ≤ cS r (B.turned.p y)) (hc : newCost 0 la 0 R = c) (cost : ¬ (unitK ⟨la, K, 0⟩ N = 3 ∧ N = 1) → c + allow ≤ oldCost ⟨la, K, 0⟩ T N)
    (one : T = 1 → N = 0 → K.headD 0 ≠ 1 ∨ Beg.lone ⟨la, K, 0⟩ = true) : SolvedR 0 ⟨la, K, 0⟩ B.back (B.o - B.a) T N := by
  have hd0 : ds.getD 0 0 = d := by rw [← hR]; exact (head_dirs h1 d).2
  rw [hd0] at side
  refine solved_const hT hN (c := c) (kd := 0) (P := B.turned.p y) (d := d) (R := R) (fun i hi => ?_) cost one
  have al := alive_far pre hd hs (c := if T = 1 then N else 3) (i := i) (by split_ifs <;> omega) hi (Beg.g ⟨la, K, 0⟩ - 1)
  refine ⟨by rw [hR]; exact fit, h1, h2, ?_, fun h => absurd rfl h, Or.inl ⟨rfl, B.o - y, by omega, ?_, ?_⟩, ?_⟩
  · rw [← hc]; rfl
  · rw [nd_turned B _ (by omega), show B.o - (B.o - y) = y by omega]
  · rw [out_turned B (by omega), show B.o - (B.o - y) = y by omega]; exact side
  · rw [hR]; exact ⟨al.1, fun _ => al.2⟩

/-- **Lemma 8.3 (channel), line A.** -/
theorem channel {r : List ℕ} {L : ℕ} {q : List ℕ} (pre : Pre r) (hL9 : 9 ≤ L) (hl : B.Rays (r ++ L :: q)) (tf : B.TipsFree) (hL : Lengths (r ++ L :: q)) (hao : B.a < B.o)
    (far : ∀ j, j < B.o - B.a → Far ⟨true, r ++ L :: q, 0⟩ B.back j) {r₀ T N : ℕ} (C : B.Cls r₀ T N)
    (cheap : ((oldCost ⟨true, r ++ L :: q, 0⟩ T N + 14 * 616177 : ℕ) : ℤ) ≤ 616177 * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)))
    (str : ∃ i, B.a ≤ i ∧ i ≤ B.o ∧ InStrip r L (B.turned.p i)) :
    ∃ k, 1 ≤ k ∧ k ≤ (r ++ L :: q).length ∧ (k = (r ++ L :: q).length ∨ 2 ≤ k ∨ 6 ≤ (r ++ L :: q).headD 0) ∧ SolvedR 0 ⟨decide (k = (r ++ L :: q).length), (r ++ L :: q).take k, 0⟩ B.back (B.o - B.a) T N := by
  have wide : 2 ≤ r.length + 1 ∨ 6 ≤ (r ++ L :: q).headD 0 := by
    cases r with
    | nil => right; simp only [List.nil_append, List.headD_cons]; omega
    | cons a r => left; simp only [List.length_cons]; omega
  have hT := C.type
  have hN := C.le
  have hn := hl.1
  have ho := B.o_lt
  have hrp := pre.pos
  -- the cost of the old plan bounds its length
  have cheap' : (B.n : ℤ) - B.o ≤ advance B.gt (B.turned.p B.n) - advance B.gt (B.turned.p B.a) := by
    have h1 := old_ge ⟨true, r ++ L :: q, 0⟩ (N := N) hT (lengths_two hL)
    have h2 := dirs_length (r ++ L :: q) 0
    rw [hn] at h2
    simp only at h1
    rw [← h2] at h1
    rw [turned_adv, turned_adv]
    push_cast at cheap
    omega
  have one0 : T = 1 → N = 0 → (r ++ L :: q).headD 0 ≠ 1 ∨ Beg.lone ⟨true, r ++ L :: q, 0⟩ = true := by
    intro t1 n0
    obtain ⟨hr₀, C⟩ : r₀ < B.o - B.a ∧ Class B.back r₀ T N := by
      rcases C with C | ⟨c1, -, -, c4⟩
      · exact C
      · omega
    have r0 : r₀ = 0 := by have := C.N; omega
    subst r0
    have a0 : B.back 0 = 1 := by
      have := C.T
      rw [t1] at this
      by_contra c
      rw [if_neg c] at this; omega
    exact ((far 0 hr₀).two (by rw [a0]; rfl)).1 rfl
  obtain ⟨y, hy, hyo, ⟨y1, y2, y3, y4⟩, max⟩ := extreme str
  have hs0 : cS r (B.turned.p B.o) ≤ 6 := by
    rw [B.turned_front]
    have := (pre.node 0 (by omega)).2
    rwa [node_zero] at this
  have hyo : y < B.o := by
    rcases Nat.lt_or_ge y B.o with c | c
    · exact c
    · rw [show y = B.o by omega] at y3; omega
  have cf := chain_far hl hL hao far
  have xs := cS_sum r (B.turned.p y)
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = cY r (B.turned.p y) := ⟨(cY r (B.turned.p y)).toNat, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = cS r (B.turned.p y) := ⟨(cS r (B.turned.p y)).toNat, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ, L = s + u := ⟨L - s, by omega⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, s = b + D := ⟨s - b, by omega⟩
  have hP : B.turned.p y + ku u (er r) + ku b (er r - 1) = orgR r + ku L (er r) := by
    have k1 := c_ku r (B.turned.p y) u b
    have k2 := coords (r := r) L
    apply point_eq (e := er r)
    · have : cX r (B.turned.p y + ku u (er r) + ku b (er r - 1)) = cX r (orgR r + ku L (er r)) := by rw [k1.1, k2.1]; omega
      unfold cX at this; omega
    · have : cY r (B.turned.p y + ku u (er r) + ku b (er r - 1)) = cY r (orgR r + ku L (er r)) := by rw [k1.2.2, k2.2.2]; omega
      unfold cY at this; omega
  cases q with
  | nil =>
    have hg : B.gt = er r := by have := gt_eq hl hL; rw [this]; unfold er; simp
    have hpn : B.turned.p B.n = orgR r + ku L (er r) := by
      rw [plan_end hl, lastNode_eq]
      have := dirs_form r L 0
      simp only [tl, if_true, List.replicate_zero, List.append_nil] at this
      rw [this, List.length_append, List.length_replicate, node_rep_end le_rfl, ← org_node]
    have hv : 8 ≤ u + b := by
      have h1 := cf.1 y hyo
      have h2 := (coords (r := r) L).1
      rw [hg, hpn] at h1
      unfold cX at h2 xs; omega
    have fit := fit_last (P := B.turned.p y) hrp (show 1 ≤ L by omega) (show 1 ≤ u + b by omega) (by push_cast; omega) (by omega)
    have nN : ∀ t, t ≤ u + b → node (B.turned.p y) (List.replicate (u + b) (er r)) t = B.turned.p y + ku t (er r) := fun t ht => node_replicate _ _ _ _ ht
    have cN : ∀ t : ℕ, cX r (B.turned.p y + ku t (er r)) = cX r (B.turned.p y) + t ∧ cS r (B.turned.p y + ku t (er r)) = cS r (B.turned.p y) + t ∧ cY r (B.turned.p y + ku t (er r)) = cY r (B.turned.p y) := by
      intro t
      have := c_ku r (B.turned.p y) t 0
      rw [ku_zero] at this
      refine ⟨by omega, this.2.1, by omega⟩
    have side := leaves hl hL hao far tf cheap' (la := true) (F := dirs 0 (r ++ [L])) (ds := List.replicate (u + b) (er r)) (List.prefix_refl _) (by simp) hy hyo fit
      (by have h2 := dirs_length (r ++ [L]) 0; rw [h2]; simp; omega) (by
        intro t t1 t2 i i1 i2 heq
        rw [List.length_replicate] at t2
        rw [nN t t2] at heq
        have k := cN t
        rw [← heq] at k
        rcases Nat.lt_or_ge i B.o with c | c
        · have h1 := cf.1 i c
          have h2 := (coords (r := r) L).1
          have h3 : cX r (B.turned.p i) + 8 ≤ L := by rw [hg, hpn] at h1; unfold cX at h2 ⊢; omega
          have := max i i1 i2 ⟨by omega, by omega, by omega, by omega⟩
          omega
        · rw [show i = B.o by omega] at k; omega) (by
        intro t ht
        rw [List.length_replicate] at ht
        refine ⟨y, by omega, ?_⟩
        rw [nN t ht, hg]
        have := (cN t).1
        unfold cX at this; omega) (fun h => by simp at h)
    refine ⟨r.length + 1, by omega, by simp, Or.inr wide, ?_⟩
    rw [show decide (r.length + 1 = (r ++ [L]).length) = true by simp, List.take_of_length_le (by simp)]
    refine assemble (d := er r) (R := [u + b]) (ds := List.replicate (u + b) (er r)) (c := X wA true 0 (u + b)) pre hy hyo.le hT hN (by simp [dirs]) (by simp; omega) (by simp) fit side.2
      (fun t ht => Or.inl (getD_replicate' _ (by simpa using ht))) y3 (newCost_B _) (fun _ => old_last hT hN (show L = u + b + D by omega) (by omega) (by omega)) one0
  | cons M q =>
    obtain ⟨M2, M7⟩ := rest_last (lengths_drop hL)
    obtain ⟨la, hla⟩ : ∃ la : Bool, la = decide (q = []) := ⟨_, rfl⟩
    have split : r ++ L :: M :: q = (r ++ [L, M]) ++ q := by simp
    have pf : dirs 0 (r ++ L :: M :: q) = dirs 0 (r ++ [L, M]) ++ dirs (0 - ((r ++ [L, M]).length : ℤ)) q := by rw [split, dirs_append]
    have hF : dirs 0 (r ++ [L, M]) <+: dirs 0 (r ++ L :: M :: q) := ⟨_, pf.symm⟩
    have hFl : (dirs 0 (r ++ [L, M])).length = (dirs 0 r).length + L + M := by rw [dirs_length, dirs_length]; simp; omega
    have hF0 : 0 < (dirs 0 (r ++ [L, M])).length := by omega
    have form : dirs 0 (r ++ [L, M]) = dirs 0 r ++ (List.replicate L (er r) ++ List.replicate M (er r - 1)) := by
      have := dirs_form r L M
      unfold tl at this
      rwa [if_neg (by omega)] at this
    have hlt : (dirs 0 r).length + L + M ≤ B.n - B.o ∧ (la = false → (dirs 0 r).length + L + M < B.n - B.o) := by
      have h1 : (dirs 0 (r ++ L :: M :: q)).length = (dirs 0 (r ++ [L, M])).length + q.sum := by rw [pf, List.length_append, dirs_length (l := q)]
      refine ⟨by omega, fun h => ?_⟩
      have hq : q ≠ [] := by rw [h] at hla; simpa using hla.symm
      obtain ⟨x, q', rfl⟩ := List.exists_cons_of_ne_nil hq
      have := (lengths_pos hL).2 x (by simp)
      simp only [List.sum_cons] at h1
      omega
    -- the nodes of the old plan on the next ray
    have eF : ∀ k, k ≤ M → B.turned.p (B.o + ((dirs 0 r).length + L + k)) = orgR r + ku L (er r) + ku k (er r - 1) := by
      intro k hk
      have : B.turned.p (B.o + ((dirs 0 r).length + L + k)) = node (0, 0) (dirs 0 (r ++ [L, M])) ((dirs 0 r).length + L + k) := (setting hl hF hF0).node_F _ (by omega)
      rw [form, node_c hk, ← org_node] at this
      exact this
    have eN : ∀ k, k ≤ M → B.turned.p y + ku u (er r) + ku (b + k) (er r - 1) = B.turned.p (B.o + ((dirs 0 r).length + L + k)) := by
      intro k hk
      rw [eF k hk, ← hP, ku_add]
    have fit := fit_first la hrp (show 1 ≤ L by omega) (show 1 ≤ M by omega) hP
    have cA : ∀ t : ℕ, cS r (B.turned.p y + ku t (er r)) = cS r (B.turned.p y) + t ∧ cY r (B.turned.p y + ku t (er r)) = cY r (B.turned.p y) := by
      intro t
      have := c_ku r (B.turned.p y) t 0
      rw [ku_zero] at this
      exact ⟨this.2.1, by omega⟩
    have cB := fun k : ℕ => c_ku r (B.turned.p y) u k
    obtain ⟨s1, s2, s3, s4⟩ := signs B.gt (er r)
    have aA : ∀ t : ℕ, advance B.gt (B.turned.p y + ku t (er r)) = advance B.gt (B.turned.p y) + t * adv B.gt (ux (er r)) (uy (er r)) := fun t => advance_ku _ _ _ _
    have aB : ∀ k : ℕ, advance B.gt (B.turned.p y + ku u (er r) + ku k (er r - 1)) = advance B.gt (B.turned.p y) + u * adv B.gt (ux (er r)) (uy (er r)) + k * adv B.gt (ux (er r - 1)) (uy (er r - 1)) :=
      fun k => by rw [advance_ku, advance_ku]
    have e0 := eN 0 (by omega)
    rw [Nat.add_zero, Nat.add_zero] at e0
    have a0 := aB b
    rw [e0] at a0
    generalize adv B.gt (ux (er r)) (uy (er r)) = α at *
    generalize adv B.gt (ux (er r - 1)) (uy (er r - 1)) = β at *
    have side := leaves hl hL hao far tf cheap' (la := la) (F := dirs 0 (r ++ [L, M])) (ds := List.replicate u (er r) ++ List.replicate (b + M) (er r - 1)) hF (by
        split_ifs with h
        · rw [h] at hla
          have : q = [] := by simpa using hla.symm
          rw [this]
        · have := hlt.2 (by simpa using h); omega) hy hyo fit (by rw [two_len]; omega) (by
        intro t t1 t2 i i1 i2 heq
        rw [two_len] at t2
        rcases Nat.lt_or_ge u t with c | c
        · obtain ⟨k, rfl⟩ : ∃ k, t = u + k := ⟨t - u, by omega⟩
          rw [two_b (by omega)] at heq
          rcases Nat.lt_or_ge k b with c' | c'
          · have k1 := cB k
            rw [← heq] at k1
            have := max i i1 i2 ⟨by omega, by omega, by omega, by omega⟩
            omega
          · obtain ⟨j, rfl⟩ : ∃ j, k = b + j := ⟨k - b, by omega⟩
            rw [eN j (by omega)] at heq
            have := B.turned.index_eq (by omega) (by omega) heq
            omega
        · rw [two_a c] at heq
          have k1 := cA t
          rw [← heq] at k1
          have := max i i1 i2 ⟨by omega, by omega, by omega, by omega⟩
          omega) (by
        intro t t2
        rw [two_len] at t2
        rcases Nat.lt_or_ge u t with c | c
        · obtain ⟨k, rfl⟩ : ∃ k, t = u + k := ⟨t - u, by omega⟩
          rw [two_b (by omega)]
          rcases Nat.lt_or_ge k b with c' | c'
          · rw [aB k]
            rcases s2 with h | h | h
            · exact ⟨B.o + ((dirs 0 r).length + L), by omega, le_of_eq (by rw [a0, h]; ring)⟩
            · refine ⟨y, by omega, ?_⟩
              rcases s1 with h' | h' | h' <;> rw [h, h'] <;> first | omega | (exfalso; have := s3 h'; omega)
            · refine ⟨B.o + ((dirs 0 r).length + L), by omega, ?_⟩
              rw [a0, h]; omega
          · obtain ⟨j, rfl⟩ : ∃ j, k = b + j := ⟨k - b, by omega⟩
            rw [eN j (by omega)]
            exact ⟨_, by omega, le_rfl⟩
        · rw [two_a c, aA t]
          rcases s1 with h | h | h
          · exact ⟨y, by omega, by rw [h]; omega⟩
          · exact ⟨y, by omega, by rw [h]; omega⟩
          · refine ⟨B.o + ((dirs 0 r).length + L), by omega, ?_⟩
            have := s3 h
            rw [a0, h]
            rcases s2 with h' | h' | h' <;> rw [h'] at this ⊢ <;> omega) (by
        intro lf t t2
        rw [two_len] at t2
        have hlt := hlt.2 lf
        have T1 : ∀ i, i < B.n → advance B.gt (B.turned.p i) < advance B.gt (B.turned.p B.n) := by
          intro i hi
          rw [turned_adv, turned_adv]; have := B.target i hi; omega
        have Ty := T1 y (by omega)
        have T0 := T1 (B.o + ((dirs 0 r).length + L)) (by omega)
        rcases Nat.lt_or_ge u t with c | c
        · obtain ⟨k, rfl⟩ : ∃ k, t = u + k := ⟨t - u, by omega⟩
          rw [two_b (by omega)]
          rcases Nat.lt_or_ge k b with c' | c'
          · rw [aB k]
            rw [a0] at T0
            rcases s2 with h | h | h
            · rw [h] at T0 ⊢; omega
            · rw [h] at T0 ⊢; omega
            · rcases s1 with h' | h' | h'
              · rw [h, h']; omega
              · have := s4 h'; omega
              · rw [h, h']; omega
          · obtain ⟨j, rfl⟩ : ∃ j, k = b + j := ⟨k - b, by omega⟩
            rw [eN j (by omega)]
            exact T1 _ (by omega)
        · rw [two_a c, aA t]
          rw [a0] at T0
          rcases s1 with h | h | h
          · rw [h]; omega
          · have := s4 h
            rw [h] at T0 ⊢
            rcases s2 with h' | h' | h' <;> rw [h'] at this T0 <;> omega
          · rw [h]; omega)
    refine ⟨r.length + 2, by omega, by simp, Or.inr (Or.inl (by omega)), ?_⟩
    have e1 : decide (r.length + 2 = (r ++ L :: M :: q).length) = la := by rw [hla]; cases q <;> simp
    have e2 : (r ++ L :: M :: q).take (r.length + 2) = r ++ [L, M] := by rw [split]; exact List.take_left' (by simp)
    rw [e1, e2]
    refine assemble (d := if u = 0 then er r - 1 else er r) (R := if u = 0 then [b + M] else [u, b + M]) (ds := List.replicate u (er r) ++ List.replicate (b + M) (er r - 1)) (c := newA la u b M) pre hy hyo.le hT hN ?_ ?_ ?_ fit side.2
      (fun t ht => two_dir ht) y3 (newCost_A la u b M) (fun hu' => old_first hT hN (show L = u + b + D by omega) (by omega) (by omega) M2 (fun h => M7 (by rw [h] at hla; simpa using hla.symm)) (by omega) (by omega) hu') ?_
    · split_ifs with h
      · subst h; simp [dirs]
      · simp [dirs]
    · split_ifs <;> simp <;> omega
    · intro q' hq'
      split_ifs at hq' <;> simp at hq'
      omega
    · intro t1 n0
      left
      cases r with
      | nil => simp; omega
      | cons x r =>
        rcases one0 t1 n0 with h | h
        · simpa using h
        · exfalso; unfold Beg.lone at h; simp at h

end KagomeFront.Board
