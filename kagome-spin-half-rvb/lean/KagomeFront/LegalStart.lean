/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LegalFirst
import KagomeFront.Use
import KagomeFront.Base

/-! # From a virtual plan of a picture to a legal plan

`Setting.first_done`: a whole virtual plan `P`, `dirs d (q₀ :: r)` that fits (`Fits`), starts at a node of the chain or straight on at a tip, avoids the dead nodes and is too short for the base path gives a legal
plan (`Full`, `Clean`) of cost at most `c + E` (`Done1`), or the one form that is left (`Stuck`): at a right corner `y` of the chain it runs along the overshoot and turns at the tip.
Lemma 7.3 (A) is in it: `dirs_drop` cuts inside a ray, `Cost.Rel.cut` gives the cost. -/

namespace KagomeFront

open Cost

theorem dirs_sum : ∀ (l : List ℕ) (d : ℤ), (dirs d l).length = l.sum
  | [], _ => rfl
  | q :: l, d => by
    change (List.replicate q d ++ dirs (d - 1) l).length = _
    rw [List.length_append, List.length_replicate, dirs_sum l, List.sum_cons]

/-- the directions of a list of rays from its edge number `s` on: a part of a ray and the later rays -/
theorem dirs_drop : ∀ (l : List ℕ) (d : ℤ) (s : ℕ), s < l.sum →
    ∃ pre q l' b, l = pre ++ q :: l' ∧ 1 ≤ b ∧ b ≤ q ∧ pre.sum + q = s + b ∧ ∀ t, (dirs d l).getD (s + t) 0 = (dirs (d - (pre.length : ℕ)) (b :: l')).getD t 0
  | [], d, s, h => by simp at h
  | q :: l, d, s, h => by
    rw [List.sum_cons] at h
    rcases Nat.lt_or_ge s q with c | c
    · refine ⟨[], q, l, q - s, rfl, by omega, by omega, by rw [List.sum_nil]; omega, fun t => ?_⟩
      rw [List.length_nil, Nat.cast_zero, sub_zero]
      change (List.replicate q d ++ dirs (d - 1) l).getD (s + t) 0 = (List.replicate (q - s) d ++ dirs (d - 1) l).getD t 0
      rcases Nat.lt_or_ge t (q - s) with c' | c'
      · rw [getD_left _ _ (by rw [List.length_replicate]; omega), getD_left _ _ (by rw [List.length_replicate]; omega), getD_replicate' _ (by omega), getD_replicate' _ (by omega)]
      · have e1 := getD_right (List.replicate q d) (dirs (d - 1) l) (t - (q - s))
        have e2 := getD_right (List.replicate (q - s) d) (dirs (d - 1) l) (t - (q - s))
        rw [List.length_replicate, show q + (t - (q - s)) = s + t by omega] at e1
        rw [List.length_replicate, show q - s + (t - (q - s)) = t by omega] at e2
        rw [e1, e2]
    · obtain ⟨pre, q', l', b, h1, h2, h3, h4, h5⟩ := dirs_drop l (d - 1) (s - q) (by omega)
      refine ⟨q :: pre, q', l', b, by rw [h1]; rfl, h2, h3, by rw [List.sum_cons]; omega, fun t => ?_⟩
      have e := getD_right (List.replicate q d) (dirs (d - 1) l) (s - q + t)
      rw [List.length_replicate, show q + (s - q + t) = s + t by omega] at e
      change (List.replicate q d ++ dirs (d - 1) l).getD (s + t) 0 = _
      rw [e, h5, List.length_cons, show d - 1 - ((pre.length : ℕ) : ℤ) = d - ((pre.length + 1 : ℕ) : ℤ) by push_cast; ring]

theorem reach_is_dead {n o : ℕ} {P : Walk n} {Dead : ℤ × ℤ → Prop} {q : ℤ × ℤ} (h : Reach P o Dead q) : Dead q := by cases h <;> assumption

theorem Cost.Rel.run {w : List ℕ} {h E c : ℕ} (G : Loop w h E) {b : ℕ} {t : List ℕ} (H : Rel w c 0 0 (b :: t)) (hb : 2 ≤ b) {z : Fin 6} (hz : 2 ≤ z.val) : plan w z (b - 1) t ≤ c + E := by
  obtain ⟨x, Λ, r, s, h0, h1, h2, h3, ⟨rfl, e⟩ | ⟨b', b1, b2, b3, e⟩ | ⟨K, k2, k3, e⟩⟩ := H
  · obtain ⟨e1, rfl⟩ := List.cons.inj e
    have := tip_cost G (s := 0) (b := b - 1) h0 h3 hz (by omega) (by omega)
    rwa [addTo_zero] at this
  · obtain ⟨e1, rfl⟩ := List.cons.inj e
    exact tip_cost G h0 h3 hz (by omega) (by omega)
  · have := (List.cons.inj e).1; omega

/-- a legal plan of cost at most `c`; like `Done`, but the run straight on at a tip may have one edge -/
def Done1 {n : ℕ} (P : Walk n) (g : ℤ) (a o : ℕ) (Dead : ℤ × ℤ → Prop) (σ : ℕ) (wt : List ℕ) (c : ℕ) : Prop :=
  ∃ m', ∃ w' : Walk m', ∃ y', Full P g a o Dead σ w' y' ∧ Clean P a o w' y' ∧
    ((P.D (y' - 1) < w'.D y' ∧ ∃ b t, Strokes w' y' (w'.D y') (b :: t) ∧ (∀ q ∈ t, 2 ≤ q) ∧ plan wt 0 b t ≤ c) ∨
      (P.D (y' - 1) = w'.D y' ∧ ∃ q t, Strokes w' y' (w'.D y') ((q + 1) :: t) ∧ 1 ≤ q ∧ (∀ p ∈ t, 2 ≤ p) ∧ ∀ z : Fin 6, 2 ≤ z.val → plan wt z q t ≤ c))

/-- **the one form that is left**: at a right corner of the chain the plan runs along the overshoot, which is cut, and turns at the tip ((C) with `x = -1`, a whole ray before the tip) -/
def Stuck {n : ℕ} (P : Walk n) (g : ℤ) (a o : ℕ) (Dead : ℤ × ℤ → Prop) (σ : ℕ) (wt : List ℕ) (c : ℕ) : Prop :=
  ∃ m', ∃ w' : Walk m', ∃ y', Full P g a o Dead σ w' y' ∧ Clean P a o w' y' ∧ P.D (y' - 1) = w'.D y' ∧ ∃ t, Strokes w' y' (w'.D y') (1 :: t) ∧ Rel wt c 0 0 (1 :: t)

theorem Done.one {n a o σ c : ℕ} {g : ℤ} {P : Walk n} {Dead : ℤ × ℤ → Prop} {wt : List ℕ} (h : Done P g a o Dead σ wt c) : Done1 P g a o Dead σ wt c := by
  obtain ⟨m, w, y, F, C, h | ⟨e, q, t, A, q2, r⟩⟩ := h
  · exact ⟨m, w, y, F, C, Or.inl h⟩
  · exact ⟨m, w, y, F, C, Or.inr ⟨e, q, t, A, by omega, r⟩⟩

/-- a plan that was cut inside a ray (contact (A)) -/
theorem Full.from_cut {n a o σ m y h E c b : ℕ} {g : ℤ} {P : Walk n} {w : Walk m} {Dead : ℤ × ℤ → Prop} {wt l' : List ℕ} (L : Lost P g a o Dead) (G : Loop wt h E)
    (F : Full P g a o Dead (σ + 1) w y) (A : Strokes w y (w.D y) (b :: l')) (R : Rel wt c 0 0 (b :: l')) : Done1 P g a o Dead (σ + 1) wt (c + E) ∨ Stuck P g a o Dead (σ + 1) wt c := by
  have C := L.toChain; have S := F.toSt
  have ay := S.a_lt; have yo := S.y_le; have lf := S.left
  rcases lt_or_ge (P.D (y - 1)) (w.D y) with h1 | h1
  · exact Or.inl (Full.loop L G _ le_rfl F h1 A R).one
  · have tn := C.turns (y - 1) (by omega) (by omega)
    rw [show y - 1 + 1 = y by omega] at tn
    have e : P.D (y - 1) = w.D y := by omega
    have b1 := A.pos b List.mem_cons_self
    rcases F.step L A R.big (Or.inl rfl) with cl | tu
    · rcases Nat.lt_or_ge b 2 with b2 | b2
      · obtain rfl : b = 1 := by omega
        exact Or.inr ⟨m, w, y, F, cl, e, l', A, R⟩
      · exact Or.inl ⟨m, w, y, F, cl, Or.inr ⟨e, b - 1, l', by rw [Nat.sub_add_cancel b1]; exact A, by omega, R.big, fun z hz => R.run G b2 hz⟩⟩
    · exact Or.inl (Full.after L G R A.pos (Or.inl ⟨rfl, rfl⟩) tu (fun _ F' lf' A' R' => Full.loop L G _ le_rfl F' lf' A' R')).one

/-- The front one edge farther: a plan that avoids all dead nodes, the next node of the path among them, is legal there too. -/
theorem Full.front {n a o σ m y : ℕ} {g : ℤ} {P : Walk n} {w : Walk m} {Dead : ℤ × ℤ → Prop} (F : Full P g a o Dead σ w y) (e1 : Dead (P.p (o + 1))) (ne : ¬ P.D o < P.D (o + 1))
    (al : ∀ j, y < j → j ≤ m → ¬ Dead (w.p j)) : Full P g a (o + 1) Dead σ w y :=
  { toSt := { F.toSt with
      y_le := by have := F.y_le; omega
      off := fun i j h1 h2 h3 h => by
        rcases Nat.lt_or_ge o i with h' | h'
        · obtain rfl : i = o + 1 := by omega
          exact al j h2 h3 (h ▸ e1)
        · exact F.off i j h' h2 h3 h }
    alive := fun j j1 j2 h => al j j1 j2 (reach_is_dead h)
    rim := fun h => by have := F.y_le; omega
    stub := fun k k1 k2 k3 => by
      rcases Nat.lt_or_ge k o with h | h
      · exact F.stub k k1 h k3
      · obtain rfl : k = o := by omega
        exact absurd k3 ne
    own := F.own }

/-- The front one edge back. -/
theorem Lost.back {n a o : ℕ} {g : ℤ} {P : Walk n} {Dead : ℤ × ℤ → Prop} (L : Lost P g a (o + 1) Dead) (ao : a < o) (h1 : Dead (P.p o + u (P.D o))) (h2 : Dead (P.p o + u (P.D o + 1))) :
    Lost P g a o Dead :=
  { a_pos := L.a_pos, a_lt := ao, o_lt := by have := L.o_lt; omega
    base := L.base, target := L.target, slit := L.slit, far := fun i hi => L.far i (by omega), deep := L.deep, lastP := L.lastP, turns := fun k k1 k2 => L.turns k k1 (by omega)
    ends_ := fun k k1 k2 k3 i hi => L.ends_ k k1 (by omega) k3 i (by omega), ends_ne := fun k k' k1 k2 k3 => L.ends_ne k k' k1 k2 (by omega), two := fun k k1 k2 => L.two k k1 (by omega)
    low := L.low, high := L.high, one := h1, left_ := h2 }

namespace Setting

variable {n₁ a o σ : ℕ} {g : ℤ} {F : List ℤ} {Dead : ℤ × ℤ → Prop}

/-- **A plan that is short does not meet the base path.** -/
theorem clear_of_short (S : Setting n₁ a o g F) (slit : ∀ i, i ≤ a → advance g (S.Γ.p i) ≤ advance g (S.Γ.p a)) {P : ℤ × ℤ} {N : List ℤ} (arr : advance g (node P N N.length) = advance g (S.Γ.p n₁))
    (short : (N.length : ℤ) + advance g (S.Γ.p a) < advance g (S.Γ.p n₁)) : S.Clear P N := by
  have key : ∀ t, t ≤ N.length → advance g (S.Γ.p a) < advance g (node P N t) := fun t ht => by
    have h := edges_needed g P N t (N.length - t) (by omega)
    rw [show t + (N.length - t) = N.length by omega, arr] at h
    omega
  refine fun t ht => ⟨fun i hi e => ?_, (slit 0 (Nat.zero_le _)).trans (key t ht).le⟩
  have h1 := key t ht
  have h2 := slit i hi.le
  rw [e] at h2; omega

/-- the start: at a node of the chain (`ex = 0`), or straight on at a tip (`ex = 1`); then the next node is not the tip of a younger corner -/
def Begins (S : Setting n₁ a o g F) (Dead : ℤ × ℤ → Prop) (P : ℤ × ℤ) (d : ℤ) (ex : ℕ) : Prop :=
  (ex = 0 ∧ ∃ i, a ≤ i ∧ i ≤ o ∧ S.Γ.p i = P) ∨
  (ex = 1 ∧ ¬ Dead P ∧ ∃ k, a ≤ k ∧ k + 1 ≤ o ∧ S.Γ.D (k + 1) = S.Γ.D k - 1 ∧ d = S.Γ.D k ∧ P = S.Γ.fin k ∧
    ∀ k', k < k' → k' + 1 ≤ o → S.Γ.D (k' + 1) = S.Γ.D k' - 1 → P + u d ≠ S.Γ.fin k')

/-- the dead nodes near the front: a plan may start at the front itself only at a right corner, with the usable nodes on the left; otherwise the front is dead and the plan starts elsewhere -/
def Rim (S : Setting n₁ a o g F) (Dead : ℤ × ℤ → Prop) (P : ℤ × ℤ) : Prop :=
  (S.Γ.D o = S.Γ.D (o - 1) - 1 ∧ ∀ e, Dead (S.Γ.p o + u e) → (∃ i, i ≤ o ∧ S.Γ.p i = S.Γ.p o + u e) ∨ ∃ e', u e' = u e ∧ -2 ≤ e' - S.Γ.D (o - 1) ∧ e' ≤ S.Γ.D (o - 1)) ∨
  (Dead (S.Γ.p o) ∧ S.Γ.p o ≠ P)

/-- **From the picture to a legal plan** (Lemmas 7.2 to 7.4 together).  The plan starts at the front `o` of the picture or before it; the front of the board is `o + κ`, `κ = 1` after the loss of the second
edge of a unit: then the first edge and its tip are dead, and `Full.front` moves the front.  The plan may be a piece of a cheap one (`Rel`): nothing is paid for the cut before its first node. -/
theorem first_rel (S : Setting n₁ a o g F) {κ : ℕ} (hκ : κ ≤ 1) (L : Lost S.Γ g a o Dead) (L₁ : Lost S.Γ g a (o + κ) Dead) (tip1 : κ = 1 → Dead (S.Γ.fin o)) (all : o + F.length = n₁)
    (free : ∀ k, a ≤ k → k + 1 ≤ o → S.Γ.D (k + 1) ≠ S.Γ.D k → ∀ i, i ≤ n₁ → S.Γ.p i ≠ S.Γ.fin k)
    {P : ℤ × ℤ} {d : ℤ} {q₀ ex : ℕ} {r : List ℕ} (h : Fits true F P (dirs d (q₀ :: r))) (h0 : 1 ≤ q₀) (hr : ∀ q ∈ r, 2 ≤ q) (st : S.Begins Dead P d ex) (rim : S.Rim Dead P)
    (short : ((q₀ + r.sum : ℕ) : ℤ) + 1 + advance g (S.Γ.p a) + (σ + 1 : ℕ) < advance g (S.Γ.p n₁)) (alive : ∀ t, 1 ≤ t → t ≤ q₀ + r.sum → ¬ Dead (node P (dirs d (q₀ :: r)) t))
    {wt : List ℕ} {η E c : ℕ} (G : Loop wt η E) (c0 : ex = 0 → Rel wt c 0 0 (q₀ :: r)) (c1 : ex = 1 → ∀ z : Fin 6, 2 ≤ z.val → plan wt z q₀ r ≤ c) :
    Done1 S.Γ g a (o + κ) Dead (σ + 1) wt (c + E) ∨ Stuck S.Γ g a (o + κ) Dead (σ + 1) wt c := by
  have hF := S.posF; have ao := L.a_lt; have on := L.o_lt; have on₁ := L₁.o_lt
  have len : (dirs d (q₀ :: r)).length = q₀ + r.sum := by rw [dirs_sum, List.sum_cons]
  have hd : (dirs d (q₀ :: r)).getD 0 0 = d := (head_dirs (l := q₀ :: r) h0 d).2
  have hgF : F.getD (F.length - 1) 0 = g := by
    rw [← S.known (F.length - 1) (by omega), show o + (F.length - 1) = n₁ - 1 by omega]; exact L.lastP
  have eT : node (0, 0) F F.length = S.Γ.p n₁ := by rw [← S.node_F _ le_rfl, all]
  obtain ⟨T1, T2⟩ := h.target rfl
  rw [hgF, eT] at T1
  rw [hgF] at T2
  -- the first node `Q` on the chain and the directions `ds`
  obtain ⟨Q, sts, al, tip⟩ : ∃ Q, S.Starts P d (dirs d (q₀ :: r)) Q (dirs d ((q₀ + ex) :: r)) ∧ (∀ t, 1 ≤ t → t ≤ (dirs d ((q₀ + ex) :: r)).length → ¬ Dead (node Q (dirs d ((q₀ + ex) :: r)) t)) ∧
      (ex = 0 ∧ Q = P ∨ ex = 1 ∧ ¬ Dead P ∧ node Q (dirs d ((q₀ + ex) :: r)) 1 = P ∧ node Q (dirs d ((q₀ + ex) :: r)) 2 = P + u d ∧ ∃ k, a ≤ k ∧ k + 1 ≤ o ∧ S.Γ.D (k + 1) = S.Γ.D k - 1 ∧ d = S.Γ.D k ∧
        P = S.Γ.fin k ∧ Q = S.Γ.p (k + 1) ∧ ∀ k', k < k' → k' + 1 ≤ o → S.Γ.D (k' + 1) = S.Γ.D k' - 1 → P + u d ≠ S.Γ.fin k') := by
    rcases st with ⟨rfl, i, i1, i2, i3⟩ | ⟨rfl, dP, k, k1, k2, k3, k4, k5, k6⟩
    · exact ⟨P, Or.inl ⟨rfl, rfl, i, i1, i2, i3⟩, fun t t1 t2 => alive t t1 (by rw [← len]; exact t2), Or.inl ⟨rfl, rfl⟩⟩
    · have eP : S.Γ.p (k + 1) + u d = P := by rw [k5, k4]; rfl
      have ec : dirs d ((q₀ + 1) :: r) = d :: dirs d (q₀ :: r) := rfl
      have n2 : node P (dirs d (q₀ :: r)) 1 = P + u d := by rw [node_succ _ _ 0 (by omega), node_zero, hd]
      have ns : ∀ t, node (S.Γ.p (k + 1)) (dirs d ((q₀ + 1) :: r)) (t + 1) = node P (dirs d (q₀ :: r)) t := fun t => by rw [ec, ← eP]; rfl
      refine ⟨S.Γ.p (k + 1), Or.inr ⟨eP.symm, ec, ⟨k + 1, by omega, k2, rfl⟩, fun i hi e => free k k1 k2 (by omega) i hi (e.trans k5)⟩, fun t t1 t2 => ?_,
        Or.inr ⟨rfl, dP, by rw [ns 0, node_zero], by rw [ns 1, n2], k, k1, k2, k3, k4, k5, rfl, k6⟩⟩
      obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [ec, List.length_cons, len] at t2
      rw [ns t]
      rcases Nat.eq_zero_or_pos t with h' | h'
      · rw [h', node_zero]; exact dP
      · exact alive t h' (by omega)
  have ex1 : ex ≤ 1 := by rcases tip with t | t <;> omega
  have lds : (dirs d ((q₀ + ex) :: r)).length = q₀ + ex + r.sum := by rw [dirs_sum, List.sum_cons]
  obtain ⟨E1, E2, E3⟩ := S.ds_end (by omega) sts
  have arr : advance g (node Q (dirs d ((q₀ + ex) :: r)) (dirs d ((q₀ + ex) :: r)).length) = advance g (S.Γ.p n₁) := by rw [E1, T1]
  have Qon : ∃ i, a ≤ i ∧ i ≤ o ∧ S.Γ.p i = Q := by
    rcases sts with ⟨q1, -, i, i1, i2, i3⟩ | ⟨-, -, h', -⟩
    · exact ⟨i, i1, i2, i3.trans q1.symm⟩
    · exact h'
  have oe : ∀ t, t < (dirs d ((q₀ + ex) :: r)).length → advance g (node Q (dirs d ((q₀ + ex) :: r)) t) < advance g (node Q (dirs d ((q₀ + ex) :: r)) (dirs d ((q₀ + ex) :: r)).length) := fun t ht => by
    rw [arr]
    rcases E3 t ht.le with ⟨t', -, e, e'⟩ | ⟨e, -, -⟩
    · rw [e, ← T1]; exact T2 t' (e' ht)
    · obtain ⟨i, -, i2, i3⟩ := Qon
      rw [e, ← i3]; have := L.far i i2; omega
  have N := S.newPlan h hd sts (S.clear_of_short L.slit T1 (by rw [len]; push_cast at short ⊢; omega))
  obtain ⟨s, A, h1, h2, h3, h4, f, fv, hR, wp, wD⟩ := S.ends N all hgF (E2.trans (h.same.trans hgF)) (arr.trans (by rw [eT])) oe (fun i hi => by have := L.far i hi; omega)
  have L' : Lost f.v g a o Dead := by rw [fv]; exact L
  have h1' := h1
  rw [lds] at h1'
  have ay : a < A + 1 := by
    by_contra hh
    have e : A + 1 = a := by omega
    have k := edges_needed g Q (dirs d ((q₀ + ex) :: r)) s ((dirs d ((q₀ + ex) :: r)).length - s) (by omega)
    rw [show s + ((dirs d ((q₀ + ex) :: r)).length - s) = (dirs d ((q₀ + ex) :: r)).length by omega, arr, ← h4, e, lds] at k
    omega
  have nodeal : ∀ j, A + 1 < j → j ≤ A + 1 + ((dirs d ((q₀ + ex) :: r)).length - s) → ¬ Dead (f.w.p j) := fun j j1 j2 => by
    have e := wp (j - (A + 1))
    rw [show A + 1 + (j - (A + 1)) = j by omega] at e
    rw [e]; exact al _ (by omega) (by omega)
  have ali : ∀ j, A + 1 < j → j ≤ A + 1 + ((dirs d ((q₀ + ex) :: r)).length - s) → ¬ Reach f.v o Dead (f.w.p j) := fun j j1 j2 hr => nodeal j j1 j2 (reach_is_dead hr)
  have lw := f.lt_w
  have left := f.goes_left L' ali
  have Fu := f.first_full (σ := σ + 1) hR L' ay (by rw [fv, lds]; omega) ali (fun yo e de => by
      rw [fv] at de ⊢
      have yD : f.w.D (A + 1) = f.w.D o := congrArg f.w.D yo
      have yp : S.Γ.p (A + 1) = S.Γ.p o := congrArg S.Γ.p yo
      have yd : S.Γ.D (A + 1) = S.Γ.D o := congrArg S.Γ.D yo
      have left' : S.Γ.D o < f.w.D o := by rw [← yD, ← yd, ← fv]; exact left
      rcases rim with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · rcases r2 e de with h' | ⟨e', e1, e2, e3⟩
        · exact Or.inl h'
        · refine Or.inr ⟨e', e1, e2, by omega, ?_⟩
          have ne : f.w.D o ≠ S.Γ.D (o - 1) := fun h' => by
            have st := f.w.step (A + 1) lw
            rw [f.same_p (A + 1) le_rfl, fv, yp, yD, h', show S.Γ.D (o - 1) = S.Γ.D o + 1 by omega] at st
            refine nodeal (A + 1 + 1) (by omega) (by omega) ?_
            rw [st]; exact L.left_
          omega
      · exfalso
        rw [yo] at h4
        rcases Nat.eq_zero_or_pos s with hs | hs
        · rw [hs, node_zero] at h4
          rcases tip with ⟨-, q⟩ | ⟨-, dP, -, -, k, k1, k2, k3, k4, k5, k6, -⟩
          · exact r2 (h4.trans q)
          · have ko := S.Γ.index_eq (by omega) (by omega) (h4.trans k6)
            refine dP ?_
            rw [k5]; unfold Walk.fin
            have ek : k + 1 = o := by omega
            have eo : S.Γ.p (k + 1) = S.Γ.p o := congrArg S.Γ.p ek
            have ed : S.Γ.D (k + 1) = S.Γ.D o := congrArg S.Γ.D ek
            rw [eo, show S.Γ.D k = S.Γ.D o + 1 by omega]; exact L.left_
        · exact al s hs (by omega) (by rw [← h4]; exact r1))
    (fun k k1 k2 k3 i i1 i2 => by rw [fv] at k3 ⊢; exact free k k1 k2 (by omega) i i2)
  rw [fv] at Fu
  replace Fu : Full S.Γ g a (o + κ) Dead (σ + 1) f.w (A + 1) := by
    rcases (show κ = 0 ∨ κ = 1 by omega) with rfl | rfl
    · exact Fu
    · refine Fu.front ?_ ?_ nodeal
      · rw [S.Γ.step o on]; exact L.one
      · rcases S.rightF o le_rfl on₁ with h' | h' <;> omega
  -- the rays behind the last node on the chain
  obtain ⟨pre, q, l', b, e1, b1, b2, b3, e5⟩ := dirs_drop ((q₀ + ex) :: r) d s (by rw [← dirs_sum]; exact h1)
  have es : q₀ + ex + r.sum = pre.sum + (q + l'.sum) := by have := congrArg List.sum e1; rwa [List.sum_cons, List.sum_append, List.sum_cons] at this
  have big : ∀ x ∈ l', 2 ≤ x := by
    cases pre with
    | nil => obtain ⟨-, rfl⟩ := List.cons.inj e1; exact hr
    | cons p pre => obtain ⟨-, rfl⟩ := List.cons.inj e1; exact fun x hx => hr x (by simp [hx])
  have St : Strokes f.w (A + 1) (d - (pre.length : ℕ)) (b :: l') := Strokes.of_dirs (fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact b1
      · have := big x hx; omega) (by rw [List.sum_cons, lds]; omega) (fun t _ => (wD t).trans (e5 t))
  have Dy : f.w.D (A + 1) = d - (pre.length : ℕ) := St.2.1 _ le_rfl (by omega)
  have St' : Strokes f.w (A + 1) (f.w.D (A + 1)) (b :: l') := by rw [Dy]; exact St
  have pre0 : pre.sum = 0 → pre = [] := fun h' => by
    cases pre with
    | nil => rfl
    | cons p pre =>
      exfalso
      have : p = q₀ + ex := (List.cons.inj e1).1.symm
      rw [List.sum_cons] at h'; omega
  rcases Nat.eq_zero_or_pos s with hs | hs
  · obtain rfl := pre0 (by omega)
    obtain ⟨rfl, rfl⟩ := List.cons.inj e1
    obtain rfl : b = q₀ + ex := by rw [List.sum_nil] at b3; omega
    rcases tip with ⟨rfl, -⟩ | ⟨rfl, -, -, n2, k, k1, k2, k3, k4, k5, k6, k7⟩
    · exact Fu.from_cut L₁ G St' (c0 rfl)
    · rw [hs, node_zero] at h4
      have kA := S.Γ.index_eq (by omega) (by omega) (h4.trans k6)
      have DA : S.Γ.D (A + 1 - 1) = f.w.D (A + 1) := by rw [Dy, Nat.add_sub_cancel, show A = k by omega, k4]; simp
      rcases Fu.legal L₁ G St' (x₀ := 2) (Rel.start 1 (c1 rfl 2 (by decide)) h0 (fun h' => absurd h' (by decide)) hr) (Or.inr ⟨rfl, DA, fun k' a1 a2 a3 => by
        have e2 : node Q (dirs d ((q₀ + 1) :: r)) (s + 2) = P + u d := by rw [hs]; exact n2
        rw [(wp 2).trans e2]
        rcases Nat.lt_or_ge k' o with ko | ko
        · exact k7 k' (by omega) ko a3
        · have h' := al 2 (by omega) (by rw [lds]; omega)
          rw [n2] at h'
          rw [show k' = o by omega]
          exact fun h => h' (by rw [h]; exact tip1 (by omega))⟩) with cl | dn
      · exact Or.inl ⟨_, f.w, A + 1, Fu, cl, Or.inr ⟨DA, q₀, r, St', h0, hr, fun z hz => (c1 rfl z hz).trans (Nat.le_add_right _ _)⟩⟩
      · exact Or.inl dn.one
  · have s1 : ex = 1 → s ≠ 1 := fun hx hs1 => by
      rcases tip with ⟨h', -⟩ | ⟨-, -, n1, -, k, k1, k2, k3, -, k5, -⟩
      · omega
      · rw [hs1, n1, k5] at h4; exact free k k1 k2 (by omega) (A + 1) (by omega) h4
    have cut : pre = [] → b + 1 + ex ≤ q := fun h' => by
      rw [h', List.sum_nil] at b3
      by_cases hx : ex = 1
      · have := s1 hx; omega
      · omega
    refine Fu.from_cut L₁ G St' ?_
    rcases tip with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Rel.cut G (c0 rfl) e1 b1 cut b2
    · exact Rel.cut G (Rel.start (x := 2) 1 (c1 rfl 2 (by decide)) h0 (fun h' => absurd h' (by decide)) hr) e1 b1 cut b2

/-- the same for a plan whose cost is known -/
theorem first_done (S : Setting n₁ a o g F) {κ : ℕ} (hκ : κ ≤ 1) (L : Lost S.Γ g a o Dead) (L₁ : Lost S.Γ g a (o + κ) Dead) (tip1 : κ = 1 → Dead (S.Γ.fin o)) (all : o + F.length = n₁)
    (free : ∀ k, a ≤ k → k + 1 ≤ o → S.Γ.D (k + 1) ≠ S.Γ.D k → ∀ i, i ≤ n₁ → S.Γ.p i ≠ S.Γ.fin k)
    {P : ℤ × ℤ} {d : ℤ} {q₀ ex : ℕ} {r : List ℕ} (h : Fits true F P (dirs d (q₀ :: r))) (h0 : 1 ≤ q₀) (hr : ∀ q ∈ r, 2 ≤ q) (st : S.Begins Dead P d ex) (rim : S.Rim Dead P)
    (short : ((q₀ + r.sum : ℕ) : ℤ) + 1 + advance g (S.Γ.p a) + (σ + 1 : ℕ) < advance g (S.Γ.p n₁)) (alive : ∀ t, 1 ≤ t → t ≤ q₀ + r.sum → ¬ Dead (node P (dirs d (q₀ :: r)) t))
    {wt : List ℕ} {η E c : ℕ} (G : Loop wt η E) (c0 : ex = 0 → plan wt 0 q₀ r ≤ c) (c1 : ex = 1 → ∀ z : Fin 6, 2 ≤ z.val → plan wt z q₀ r ≤ c) :
    Done1 S.Γ g a (o + κ) Dead (σ + 1) wt (c + E) ∨ Stuck S.Γ g a (o + κ) Dead (σ + 1) wt c :=
  S.first_rel hκ L L₁ tip1 all free h h0 hr st rim short alive G (fun e => Rel.start 0 (c0 e) h0 (by simp) hr) c1

end Setting

end KagomeFront
