/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.Main
import KagomeFront.WholePlan

/-! # Lemma 8.2 for every line

`Board.Room`: what the geometry of Lemma R needs of a board, WITHOUT any number of a line: the bound of the cost enters only as "the plan is at least twelve edges shorter than the advance of the path" (`room`).
`Board.Good.room` (line A as it stands), `Board.GoodL.room` (every line).  `Pic.Gen.whole_w`: (8.1) for whole plans. -/

namespace KagomeFront

open Pic

/-- a board of (8.1); the cost of the plan enters by its length alone -/
structure Board.Room (B : Board) (l : List ℕ) (r T N : ℕ) : Prop where
  rays : B.Rays l
  tips : B.TipsFree
  lengths : Lengths l
  far : B.a + 34 ≤ B.o
  legal : ∀ j, j < 34 → Legal ⟨true, l, 0⟩ B.back j
  chain : ∀ j, j < B.o - B.a → Far ⟨true, l, 0⟩ B.back j
  cls : B.Cls r T N
  room : (l.sum : ℤ) + 12 ≤ advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)

/-- what is known of a board, its plan `l`, the class `(T, N)` of the present ray and the cost of the plan -/
structure Board.GoodL (ℓ : Gen.Line) (B : Board) (l : List ℕ) (r T N J₀ : ℕ) : Prop where
  rays : B.Rays l
  tips : B.TipsFree
  lengths : Lengths l
  far : B.a + 34 ≤ B.o
  legal : ∀ j, j < 34 → Legal ⟨true, l, 0⟩ B.back j
  chain : ∀ j, j < B.o - B.a → Far ⟨true, l, 0⟩ B.back j
  cls : B.Cls r T N
  cheap : ((Gen.oldCost ℓ ⟨true, l, 0⟩ T N + J₀ : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a))

theorem Board.GoodL.mono {ℓ : Gen.Line} {B : Board} {l : List ℕ} {r T N J J' : ℕ} (h : B.GoodL ℓ l r T N J') (hJ : J ≤ J') : B.GoodL ℓ l r T N J :=
  { h with cheap := le_trans (by exact_mod_cast Nat.add_le_add_left hJ _) h.cheap }

theorem Board.GoodL.room {ℓ : Gen.Line} (F : ℓ.Full) {B : Board} {l : List ℕ} {r T N J₀ : ℕ} (h : B.GoodL ℓ l r T N J₀) (hJ : 26 * ℓ.eta ≤ J₀) : B.Room l r T N := by
  have hR : ∀ x ∈ l.tail, 2 ≤ x := by
    intro x hx
    match l, h.lengths with
    | [_], _ => simp at hx
    | _ :: L' :: q, le => exact rest_ge le.2 x hx
  exact ⟨h.rays, h.tips, h.lengths, h.far, h.legal, h.chain, h.cls, Gen.slack F (k := 12) (Gen.old_ge F ⟨true, l, 0⟩ (N := N) h.cls.type hR) (h.mono hJ).cheap⟩

/-- line A as it stands: nothing of the files that use `Board.Good` has to be proved again -/
theorem Board.Good.room {B : Board} {l : List ℕ} {r T N J₀ : ℕ} (h : B.Good l r T N J₀) (hJ : 26 * 616177 ≤ J₀) : B.Room l r T N := by
  have hR : ∀ x ∈ l.tail, 2 ≤ x := by
    intro x hx
    match l, h.lengths with
    | [_], _ => simp at hx
    | _ :: L' :: q, le => exact rest_ge le.2 x hx
  have oc := Pic.old_ge ⟨true, l, 0⟩ (N := N) h.cls.type hR
  have c := (h.mono hJ).cheap
  refine ⟨h.rays, h.tips, h.lengths, h.far, h.legal, h.chain, h.cls, ?_⟩
  dsimp only at oc
  push_cast at c
  omega

namespace Board

/-- the hypotheses of Lemma R hold on every board of (8.1) -/
theorem Room.around {B : Board} {l : List ℕ} {r T N : ℕ} (h : B.Room l r T N) (h2 : 2 ≤ l.length) :
    ∃ s, (s = B.o - r ∧ r < B.o - B.a ∨ s = B.o - 4 ∧ r = B.o - B.a) ∧ B.turned.Around B.gt B.a s B.o (l.headD 0) := by
  obtain ⟨L, L', q, rfl⟩ : ∃ L L' q, l = L :: L' :: q := by
    match l, h2 with
    | L :: L' :: q, _ => exact ⟨L, L', q, rfl⟩
  have len : 1 ≤ L ∧ Rest (L' :: q) := h.lengths
  have hL := len.1
  have hR := rest_ge len.2
  have hL' : 2 ≤ L' := hR L' (by simp)
  have h34 := h.far
  have ao := B.a_le
  have on := B.o_lt
  have num := h.rays.1
  obtain ⟨s, rel, as, so, old⟩ : ∃ s, (s = B.o - r ∧ r < B.o - B.a ∨ s = B.o - 4 ∧ r = B.o - B.a) ∧ B.a < s ∧ s ≤ B.o ∧ ∀ j, s ≤ j → j < B.o → B.turned.D j = 0 := by
    have st : ∀ j, j < r → B.back j = 0 := by
      rcases h.cls with ⟨-, C⟩ | ⟨-, C, -⟩
      · exact C.straight
      · exact C
    have old : ∀ j, B.o - r ≤ j → B.a ≤ j → j < B.o → B.turned.D j = 0 := fun j j1 j0 j2 => by
      have := st (B.o - 1 - j) (by omega)
      rwa [B.back_turned (by omega), show B.o - (B.o - 1 - j + 1) = j by omega] at this
    rcases h.cls with ⟨hr, -⟩ | ⟨hr, -⟩
    · exact ⟨B.o - r, Or.inl ⟨rfl, hr⟩, by omega, by omega, fun j j1 j2 => old j j1 (by omega) j2⟩
    · exact ⟨B.o - 4, Or.inr ⟨rfl, hr⟩, by omega, by omega, fun j j1 j2 => old j (by omega) (by omega) j2⟩
  have lenl : (dirs 0 (L :: L' :: q)).length = L + (L' + (dirs (0 - 1 - 1) q).length) := by simp [dirs]
  have dir : ∀ t, t < B.n - B.o → B.turned.D (B.o + t) = (dirs 0 (L :: L' :: q)).getD t 0 := fun t ht => by
    have := h.rays.2 t ht
    change B.Γ.D (B.o + t) - B.Γ.D B.o = _
    omega
  have g0 : ∀ t, t < L → (dirs 0 (L :: L' :: q)).getD t 0 = 0 := fun t ht => by
    simp [dirs, List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate, ht]
  have g1 : (dirs 0 (L :: L' :: q)).getD L 0 = -1 := by
    simp [dirs, List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate, show 0 < L' by omega]
  have g2 : (dirs 0 (L :: L' :: q)).getD (L + 1) 0 = -1 := by
    simp [dirs, List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate, show 1 < L' by omega]
  have flat : ∀ j, s ≤ j → j < B.o + L → B.turned.D j = 0 := by
    intro j j1 j2
    by_cases hj : j < B.o
    · exact old j j1 hj
    · obtain ⟨t, rfl⟩ : ∃ t, j = B.o + t := ⟨j - B.o, by omega⟩
      rw [dir t (by omega), g0 t (by omega)]
  have ps : B.turned.p s = ((s : ℤ) - B.o, 0) := by
    have st := B.turned.straight (i := s) (q := B.o - s) (e := 0) (by omega) (fun j hj => flat _ (by omega) (by omega)) (B.o - s) le_rfl
    rw [show s + (B.o - s) = B.o by omega, B.turned_front, show ku (B.o - s) 0 = (((B.o - s : ℕ) : ℤ), 0) by unfold ku; norm_num [ux, uy]] at st
    have b1 := congrArg Prod.fst st
    have b2 := congrArg Prod.snd st
    simp only [Prod.fst_add, Prod.snd_add] at b1 b2
    exact pt.2 ⟨by omega, by omega⟩
  -- the older line at a corner of the chain ends neither on the plan nor on the chain in front of it
  have key : ∀ k, B.a < k → k ≤ B.o → B.turned.D (k - 1) ≠ B.turned.D k → ∀ j, k ≤ j → j ≤ B.n → B.turned.p j ≠ B.turned.p k + u (B.turned.D (k - 1)) := by
    intro k k1 k2 ne j j1 j2 c
    have li := (h.chain (B.o - k) (by omega)).line
    rw [B.nd_turned _ (by omega), B.back_turned (by omega), B.out_turned (by omega), show B.o - (B.o - k + 1) = k - 1 by omega, show B.o - (B.o - k) = k by omega] at li
    refine li ne ?_
    rw [← c]
    by_cases hj : j ≤ B.o
    · exact Or.inr (Or.inl ⟨B.o - j, by omega, by rw [B.nd_turned _ (by omega), show B.o - (B.o - j) = j by omega]⟩)
    · left
      obtain ⟨t, rfl⟩ : ∃ t, j = B.o + t := ⟨j - B.o, by omega⟩
      have ht : t ≤ (dirs 0 (L :: L' :: q)).length := by omega
      rw [plan_node h.rays ht]
      exact List.mem_filter.2 ⟨List.mem_append_left _ (nodes_prefix ⟨_, rfl⟩ (mem_nodes _ _ _ ht)), decide_eq_true (Or.inl rfl)⟩
  refine ⟨s, rel, ?_⟩
  show B.turned.Around B.gt B.a s B.o L
  refine
    { tail := { lt := by omega, low := ?_, high := ?_, right := ?_, last := ?_ }
      a_lt := by omega
      so := by omega
      front := B.turned_front
      flat := flat
      K1 := hL
      long := by omega
      turn1 := by rw [dir L (by omega), g1]
      two := by rw [show B.o + L + 1 = B.o + (L + 1) by omega, dir (L + 1) (by omega), g2]
      typ := ?_
      tips := turned_tips h.tips
      older := ?_
      olders := ?_
      away := ?_ }
  · intro i hi
    rw [turned_adv, turned_adv]; have := B.base i hi; omega
  · intro i hi
    rw [turned_adv, turned_adv]; have := B.target i hi; omega
  · intro k k1 k2
    by_cases hk : k + 1 < B.o + L
    · left; rw [flat _ (by omega) hk, flat _ k1 (by omega)]
    · have := B.right k (by omega) k2
      change B.Γ.D (k + 1) - B.Γ.D B.o = B.Γ.D k - B.Γ.D B.o ∨ B.Γ.D (k + 1) - B.Γ.D B.o = B.Γ.D k - B.Γ.D B.o - 1
      omega
  · intro k hk
    have := B.last k hk
    change B.Γ.D k - B.Γ.D B.o = B.g - B.Γ.D B.o
    omega
  · rcases rel with ⟨e, hr⟩ | ⟨e, hr⟩
    · rcases h.cls with ⟨-, C⟩ | ⟨hr', -⟩
      · subst e
        have back : B.back r = B.turned.D (B.o - r - 1) := by rw [B.back_turned (by omega)]; rfl
        have t := (h.chain r hr).turn
        have c := C.corner
        rw [B.out_turned (by omega), flat _ le_rfl (by omega), back] at t
        rw [back] at c
        omega
      · omega
    · rcases h.cls with ⟨hr', -⟩ | ⟨-, C, -⟩
      · omega
      · have := C (B.o - 1 - (s - 1)) (by omega)
        rw [B.back_turned (by omega), show B.o - (B.o - 1 - (s - 1) + 1) = s - 1 by omega] at this
        exact Or.inr (Or.inr (Or.inr ⟨this, by omega⟩))
  · intro hD j j1 j2
    have := key s (by omega) (by omega) (by rw [hD, flat _ le_rfl (by omega)]; norm_num) j j1 j2
    rw [ps, hD, show u (-2) = (0, -1) by decide] at this
    intro c
    exact this (by rw [c]; exact Prod.ext (by dsimp only [Prod.fst_add]; omega) (by simp))
  · intro k k1 k2 ne j j1 j2
    exact key k k1 (by omega) ne j (by omega) j2
  · intro i hi
    have c := h.room
    have su := dirs_length (L :: L' :: q) 0
    have lp := (B.Γ.lip B.g B.o (B.n - B.o) (by omega)).2
    rw [show B.o + (B.n - B.o) = B.n by omega] at lp
    have sl := B.slit i hi
    rw [turned_adv]
    omega

end Board

/-- **Lemma R for boards**: the rest of the old plan behind its `k`-th corner is usable -/
theorem rest_usable_room {B : Board} {l : List ℕ} {r T N : ℕ} (h : B.Room l r T N) {k : ℕ} (h1 : 1 ≤ k) (hkl : k < l.length) (hk : 2 ≤ k ∨ 6 ≤ l.headD 0)
    {i : ℕ} (hi : i < 6) (e : ℤ) :
    ∀ q ∈ (nodes (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k))).tail ++ tips (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k) ++ [e]),
      ¬ DeadW B.back (B.o - B.a) r (l.headD 0) i q := by
  intro q hq ⟨d1, d2, d3, d4⟩
  obtain ⟨s, rel, A⟩ := h.around (by omega)
  have hso := A.so
  have has := A.a_lt
  have h34 := h.far
  have hK1 := A.K1
  obtain ⟨t, ht, c, hc, hq'⟩ := rest_mem hq
  have app : dirs 0 l = dirs 0 (l.take k) ++ dirs (-k) (l.drop k) := by
    have := dirs_append (l.take k) (l.drop k) 0
    rwa [List.take_append_drop, List.length_take, min_eq_left (by omega), zero_sub] at this
  have hX : l.headD 0 ≤ (dirs 0 (l.take k)).length := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    cases l with
    | nil => simp
    | cons L l' => simp [dirs]
  have dz := dirs_le (l.drop k) (-k) t ht
  have num := h.rays.1
  rw [app, List.length_append] at num
  have hp : B.turned.p (B.o + ((dirs 0 (l.take k)).length + t)) = node (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k)) t := by
    rw [Board.plan_node h.rays (by rw [app, List.length_append]; omega), app, node_append_right, lastNode_eq]
  have hD : B.turned.D (B.o + ((dirs 0 (l.take k)).length + t)) = (dirs (-k) (l.drop k)).getD t 0 := by
    have := h.rays.2 ((dirs 0 (l.take k)).length + t) (by omega)
    rw [app, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left] at this
    change B.Γ.D _ - B.Γ.D B.o = _
    omega
  rw [← hp, ← hD] at hq'
  rw [← hD] at dz
  obtain ⟨E1, E2, E3, E4, E5, E6, E7⟩ := dead_near hi d1
  rcases A.rest_point (h := B.o + ((dirs 0 (l.take k)).length + t)) (by omega) (by omega) (by omega) hc hi (by omega) hq' d1 with b | ⟨b1, b2⟩ | ⟨b1, b2, k', k1, k2, k3, k4, k5, k6⟩
  · rcases rel with ⟨e, hr⟩ | ⟨e, hr⟩
    · subst e
      have back : B.back r = B.turned.D (B.o - r - 1) := by rw [B.back_turned (by omega)]; rfl
      rw [show (B.o : ℤ) - ((B.o - r : ℕ) : ℤ) = r by omega, ← back] at b; exact d2 b
    · exfalso
      unfold Behind at b
      split_ifs at b <;> dsimp only at b <;> omega
  · refine d3 ⟨b1, fun x x1 x2 => ?_⟩
    have x3 : x ≤ 2 := by split_ifs at x2 <;> omega
    have x4 : ((i / 3 : ℕ) : ℤ) + x ≤ (l.headD 0 : ℕ) + 1 := by split_ifs at x2 <;> omega
    obtain ⟨m, m1, m2, m3⟩ := b2 ((i / 3 : ℕ) + x) (by omega) x4 (by omega) (by omega)
    rcases m3 with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c0, c1, c2, c3⟩
    · exact (B.cut_a m1 (by omega) c1 c2).1
    · exact (B.cut_a m1 (by omega) c1 c2).2
    · exact B.cut_b c0 (by omega) c2 c1 c3
  · have eE : i / 3 = 1 := by omega
    refine d4 ⟨b1, by omega, ?_⟩
    rw [eE]
    exact (B.cut_a (m := k') (by omega) (by omega) k4 k5).1

/-- the base path stays more than twelve steps behind every node of the old plan (hypothesis (G3)) -/
theorem Board.Room.base_far {B : Board} {l : List ℕ} {r T N : ℕ} (h : B.Room l r T N) {i j : ℕ} (hi : i ≤ B.a) (h1 : B.o ≤ j) (h2 : j ≤ B.n) :
    advance B.g (B.Γ.p i) + 12 ≤ advance B.g (B.Γ.p j) := by
  have su := dirs_length l 0
  have num := h.rays.1
  have c := h.room
  have on := B.o_lt
  have lp := (B.Γ.lip B.g j (B.n - j) (by omega)).2
  rw [show j + (B.n - j) = B.n by omega] at lp
  have sl := B.slit i hi
  omega

namespace Pic.Gen

variable {ℓ : Line} {r S : List ℕ}

theorem rest_split (last : Bool) {S : List ℕ} (hS : S ≠ []) : ∀ r : List ℕ, restCost ℓ last 0 (r ++ S) = restCost ℓ false 0 r + restCost ℓ last 0 S
  | [] => by simp [restCost]
  | x :: r => by
    rw [List.cons_append, rest_cons (by simp [hS]), Nat.zero_sub, rest_split last hS r]
    by_cases hr : r = []
    · subst hr; rw [rest_one]; simp [restCost]
    · rw [rest_cons hr, Nat.zero_sub, Nat.add_assoc]

theorem new_split (kd : ℕ) (last : Bool) {R S : List ℕ} (hR : R ≠ []) (hS : S ≠ []) : newCost ℓ kd last 0 (R ++ S) = newCost ℓ kd false 0 R + restCost ℓ last 0 S := by
  cases R with
  | nil => exact absurd rfl hR
  | cons L Ls =>
    have h : (Ls ++ S).isEmpty = false := by simp [hS]
    simp only [List.cons_append, newCost, h, Bool.and_false, Bool.false_and, Nat.zero_sub, rest_split last hS Ls, Nat.add_assoc]

theorem old_split (hr : r ≠ []) (hS : S ≠ []) (last : Bool) (T N : ℕ) : oldCost ℓ ⟨last, r ++ S, 0⟩ T N = oldCost ℓ ⟨false, r, 0⟩ T N + restCost ℓ last 0 S := by
  have h1 := lone_app hr hS last
  have h2 := lone_false r 0
  cases r with
  | nil => exact absurd rfl hr
  | cons L Ls =>
    unfold oldCost
    rw [h1, h2]
    simp only [List.cons_append, rest_split last hS Ls, Nat.add_assoc]

end Pic.Gen

open Cost

/-- a new plan of cost `x` for the whole of the old plan `l` after the loss of step `i` -/
def Board.PlanWG (ℓ : Gen.Line) (B : Board) (l : List ℕ) (r T N i x : ℕ) : Prop :=
  (∃ m kd P d R, m ≤ B.o - B.a ∧ Gen.Plan ℓ ⟨true, l, 0⟩ B.back m T N i x kd P d R) ∨
  ∃ k m y kd P d R, 1 ≤ k ∧ k < l.length ∧ (2 ≤ k ∨ 6 ≤ l.headD 0) ∧ m ≤ B.o - B.a ∧ Gen.Plan ℓ ⟨false, l.take k, 0⟩ B.back m T N i y kd P d R ∧ x = y + Gen.restCost ℓ true 0 (l.drop k) ∧
    ∀ q ∈ (nodes (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k))).tail ++ tips (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k) ++ [-(l.length : ℤ)]),
      ¬ DeadW B.back (B.o - B.a) r (l.headD 0) i q

/-- (8.1) for the whole plan `l`, with new plans in the sense of `PlanW` -/
def Board.SolvedWG (ℓ : Gen.Line) (C : ℕ) (B : Board) (l : List ℕ) (r T N : ℕ) : Prop :=
  let b : Beg := ⟨true, l, 0⟩
  let K := unitK b N
  let ps := probs (Gen.losses ℓ K)
  (K = 3 ∧ N = 1) ∨ ∃ cs : List ℕ, cs.length = ps.length ∧ (∀ i, i < ps.length → B.PlanWG ℓ l r T N i (cs.getD i 0)) ∧ (∀ i, i < ps.length → cs.getD i 0 ≤ Gen.oldCost ℓ b T N + C) ∧
    (List.zipWith (fun p c => p * (c + ℓ.allow)) ps cs).sum + full (Gen.losses ℓ K) * (1000 * edgesK K) ≤
      Gen.oldCost ℓ b T N * ps.sum + full (Gen.losses ℓ K) * H ℓ.w K T N (if b.lone then 4 else b.l.headD 0 - 1)

/-- **(8.1) for whole plans** (Lemma 8.2 with the repaired statement about the rest) -/
theorem Pic.Gen.whole_w {ℓ : Gen.Line} (F : ℓ.Full) (hb : Gen.BeginningsK ℓ) : ∃ J₀ C : ℕ, ∀ (B : Board) (l : List ℕ) (r T N : ℕ), B.GoodL ℓ l r T N J₀ → B.SolvedWG ℓ C l r T N := by
  obtain ⟨J₁, hb⟩ := hb
  refine ⟨max J₁ (26 * ℓ.eta), J₁, fun B l r T N h => ?_⟩
  have g := h.mono (le_max_left J₁ (26 * ℓ.eta))
  obtain ⟨k, k1, k2, k3, m, hm, s⟩ := hb B l g.rays g.tips g.lengths g.far g.legal g.chain r T N g.cls g.cheap
  by_cases hk : k = l.length
  · subst hk
    rw [List.take_length, decide_eq_true rfl] at s
    unfold Gen.SolvedR at s
    unfold Board.SolvedWG
    rcases s with s | ⟨cs, c1, c2, c4, c3⟩
    · exact Or.inl s
    · exact Or.inr ⟨cs, c1, fun i hi => by obtain ⟨kd, P, d, R, p⟩ := c2 i hi; exact Or.inl ⟨m, kd, P, d, R, hm, p⟩, c4, c3⟩
  · have kl : k < l.length := by omega
    have ht : l.take k ≠ [] := by rw [← List.length_pos_iff, List.length_take]; omega
    have hd : l.drop k ≠ [] := by rw [← List.length_pos_iff, List.length_drop]; omega
    have us : ∀ i, i < 6 → _ := fun i hi => rest_usable_room (h.room F (le_max_right J₁ (26 * ℓ.eta))) k1 kl (by omega) hi (-(l.length : ℤ))
    rw [decide_eq_false hk] at s
    have e1 := unit_app ht hd true N
    have e2 := lone_app ht hd true
    have e3 := Gen.old_split (ℓ := ℓ) ht hd true T N
    have e4 : (l.take k ++ l.drop k).headD 0 = (l.take k).headD 0 := head_app ht
    rw [List.take_append_drop] at e1 e2 e3 e4
    unfold Gen.SolvedR at s
    unfold Board.SolvedWG
    simp only at s ⊢
    rw [e1, e2, e3, e4]
    rw [lone_false] at s
    rcases s with s | ⟨cs, c1, c2, c4, c3⟩
    · exact Or.inl s
    · right
      generalize hps : probs (Gen.losses ℓ (unitK ⟨false, l.take k, 0⟩ N)) = ps at c1 c2 c3 c4 ⊢
      have l6 : ps.length ≤ 6 := hps ▸ Gen.probs_len (ℓ := ℓ) _
      have gf : ∀ i, i < ps.length → (cs.map (· + Gen.restCost ℓ true 0 (l.drop k))).getD i 0 = cs.getD i 0 + Gen.restCost ℓ true 0 (l.drop k) := by
        intro i hi
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
      refine ⟨cs.map (· + Gen.restCost ℓ true 0 (l.drop k)), by simpa using c1, fun i hi => ?_, fun i hi => by rw [gf i hi]; have := c4 i hi; omega, ?_⟩
      · obtain ⟨kd, P, d, R, p⟩ := c2 i hi
        exact Or.inr ⟨k, m, cs.getD i 0, kd, P, d, R, k1, kl, by omega, hm, p, gf i hi, us i (by omega)⟩
      · have z := zip_le ℓ.allow (Gen.restCost ℓ true 0 (l.drop k)) ps (cs.map (· + Gen.restCost ℓ true 0 (l.drop k))) cs (by simpa using c1) c1 (fun i hi => le_of_eq (gf i hi))
        rw [Nat.add_mul]
        omega

end KagomeFront
