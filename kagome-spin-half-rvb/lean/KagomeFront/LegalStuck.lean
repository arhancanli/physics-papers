/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LegalStart

/-! # The last form of plan

`Full.along`: at a right corner `y` of the chain a legal plan runs one edge along the overshoot and turns at the tip.  Then the plan from the next node `y + 1` of the chain, one edge to the node `y + 2` of
the plan and on along it, is a plan of the same kind that starts to the left: its rays are `1, q - 1, ...` instead of `1, q, ...`.  It is not more expensive (`Rel.less`: a ray between corners is not
cheaper with one more edge, `Mono`), so the procedure of Lemma 7.4 (`Full.loop`) applies.  `Setting.done`: Lemmas 7.2 to 7.4 without an exception. -/

namespace KagomeFront

open Cost

namespace Cost

/-- a ray from a corner costs not less with one more edge -/
def Mono (w : List ℕ) : Prop := ∀ (l : Bool) (K : ℕ), 2 ≤ K → X w l 1 K ≤ X w l 1 (K + 1)

theorem mono_of {w : List ℕ} {h : ℕ} (P : Period w h) (B : ∀ (l : Bool), ∀ K < 8, 2 ≤ K → X w l 1 K ≤ X w l 1 (K + 1)) : Mono w := fun l =>
  down (P := fun K => 2 ≤ K → X w l 1 K ≤ X w l 1 (K + 1)) (fun K hK => B l K hK)
    (fun K hK ih _ => by have := ih (by omega); rw [show K + 2 + 1 = K + 1 + 2 by omega, per P l 1 hK, per P l 1 (by omega)]; omega)

theorem monoA : Mono wA := mono_of (h := 1232354) (by decide +kernel) (by decide +kernel)
theorem monoB : Mono wB := mono_of (h := 305338) (by decide +kernel) (by decide +kernel)
theorem monoC : Mono wC := mono_of (h := 237762) (by decide +kernel) (by decide +kernel)

theorem Mono.plan {w : List ℕ} (M : Mono w) (x : Fin 6) (Λ : ℕ) {K : ℕ} (hK : 2 ≤ K) (t : List ℕ) : plan w x Λ (K :: t) ≤ plan w x Λ ((K + 1) :: t) := by
  have := M t.isEmpty K hK
  change X w false x Λ + (X w t.isEmpty 1 K + rest w t) ≤ X w false x Λ + (X w t.isEmpty 1 (K + 1) + rest w t)
  omega

/-- the plan with a shorter second ray -/
theorem Rel.less {w : List ℕ} {c K : ℕ} {t : List ℕ} (M : Mono w) (H : Rel w c 0 0 (1 :: (K + 1) :: t)) (hK : 2 ≤ K) : Rel w c 0 0 (1 :: K :: t) := by
  obtain ⟨x, Λ, r, s, h0, h1, h2, h3, ⟨rfl, e⟩ | ⟨b, b1, b2, b3, e⟩ | ⟨K', k2, k3, e⟩⟩ := H
  · obtain ⟨e1, rfl⟩ := List.cons.inj e
    refine ⟨0, Λ, K :: t, 0, (M.plan 0 Λ hK t).trans h0, h1, h2, fun q hq => ?_, Or.inl ⟨rfl, by rw [← e1]⟩⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hK
    · exact h3 q (List.mem_cons_of_mem _ hq)
  · obtain ⟨rfl, e2⟩ := List.cons.inj e
    cases r with
    | nil => simp [addTo] at e2
    | cons q₀ t' =>
      obtain ⟨e3, rfl⟩ := List.cons.inj (show (K + 1) :: t = (q₀ + s) :: t' from e2)
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · obtain rfl : q₀ = K + 1 := by omega
        refine ⟨x, Λ, K :: t, 0, (M.plan x Λ hK t).trans h0, h1, h2, fun q hq => ?_, Or.inr (Or.inl ⟨1, le_rfl, b2, ?_, rfl⟩)⟩
        · rcases List.mem_cons.1 hq with rfl | hq
          · exact hK
          · exact h3 q (List.mem_cons_of_mem _ hq)
        · rcases b3 with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact absurd h (by simp)
      · refine ⟨x, Λ, q₀ :: t, s - 1, h0, h1, h2, h3, Or.inr (Or.inl ⟨1, le_rfl, by omega, ?_, ?_⟩)⟩
        · rcases b3 with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact absurd h (by simp)
        · change 1 :: K :: t = 1 :: (q₀ + (s - 1)) :: t
          rw [show q₀ + (s - 1) = K by omega]
  · obtain ⟨-, e2⟩ := List.cons.inj e
    obtain ⟨e3, rfl⟩ := List.cons.inj e2
    exact ⟨x, Λ, r, s, h0, h1, h2, h3, Or.inr (Or.inr ⟨K, hK, by omega, rfl⟩)⟩

end Cost

variable {n a o σ m y : ℕ} {P : Walk n} {g : ℤ} {w : Walk m} {Dead : ℤ × ℤ → Prop}

/-- **Along the overshoot**: the plan from the next node of the chain. -/
theorem Full.along (L : Lost P g a o Dead) (F : Full P g a o Dead σ w y) (cl : Clean P a o w y) {c : ℤ} (hc : P.D (y - 1) = c) (hw : w.D y = c) {q : ℕ} {t : List ℕ}
    (A : Strokes w y c (1 :: q :: t)) : 3 ≤ q ∧ ∃ w' : Walk m, Full P g a o Dead σ w' (y + 1) ∧ P.D y < w'.D (y + 1) ∧ Strokes w' (y + 1) (w'.D (y + 1)) (1 :: (q - 1) :: t) := by
  have C := L.toChain; have S := F.toSt
  have on := C.o_lt; have ay := S.a_lt; have yo := S.y_le; have ym := S.lt
  have goal := S.goal
  -- the corner of the chain
  have cy : P.D y = c - 1 := by
    have h := C.turns (y - 1) (by omega) (by omega)
    have := S.left
    rw [show y - 1 + 1 = y by omega] at h; omega
  have co : P.D (y - 1 + 1) = P.D (y - 1) - 1 := by rw [show y - 1 + 1 = y by omega, cy, hc]
  -- no node of the chain, and no dead node next to the front, on the plan
  have off : ∀ i, i ≤ o + 1 → ∀ j, y < j → j ≤ m → P.p i ≠ w.p j := fun i hi j j1 j2 h => by
    rcases Nat.lt_or_ge o i with h' | h'
    · obtain rfl : i = o + 1 := by omega
      have e := P.step o on
      rw [h] at e
      have d : Dead (w.p j) := by rw [e]; exact L.one
      exact F.alive j j1 j2 (by rw [e] at d ⊢; exact Reach.first _ d)
    · exact S.off i j h' j1 j2 h
  have offl : ∀ j, y < j → j ≤ m → P.p o + u (P.D o + 1) ≠ w.p j := fun j j1 j2 h => F.alive j j1 j2 (by rw [← h]; exact Reach.first _ L.left_)
  obtain ⟨-, -, q1, A1, A2⟩ := A
  have m2 : y + 1 + q ≤ m := by have := A2.sum; omega
  have w1 : w.p (y + 1) = P.p y + u c := by rw [w.step y ym, S.same_p y le_rfl, hw]
  have w2 : w.p (y + 2) = w.p (y + 1) + u (c - 1) := by rw [w.step (y + 1) (by omega), A1 (y + 1) le_rfl (by omega)]
  have p1 : P.p (y + 1) = P.p y + u (c - 1) := by rw [P.step y (by omega), cy]
  have w2' : w.p (y + 2) = P.p (y + 1) + u c := by rw [w2, w1, p1]; exact add_right_comm _ _ _
  have yo1 : y + 1 ≤ o := by
    by_contra h
    obtain rfl : y = o := by omega
    exact offl (y + 1) (by omega) (by omega) (by rw [w1, cy, sub_add_cancel])
  -- it goes straight on behind the corner
  have cy1 : P.D (y + 1) = c - 1 := by
    have h := C.turns y (by omega) (by omega)
    have h2 := L.two (y - 1) (by omega) (by omega) co
    rw [show y - 1 + 2 = y + 1 by omega, show y - 1 + 1 = y by omega] at h2
    have p2 := P.step (y + 1) (by omega)
    rcases h with h | h | h | h
    · omega
    · exact absurd h h2
    · exact absurd (by rw [p2, h, cy, w2', sub_add_cancel]) (off (y + 2) (by omega) (y + 2) (by omega) (by omega))
    · refine absurd ?_ (off (y + 2) (by omega) (y + 1) (by omega) (by omega))
      have v := (u_mid (P.p y) (c - 1)).1
      rw [show c - 1 + 2 = c + 1 by ring, sub_add_cancel] at v
      rw [p2, h, cy, w1, p1, show c - 1 + 2 = c + 1 by ring]; exact v
  have yo2 : y + 2 ≤ o := by
    by_contra h
    obtain rfl : o = y + 1 := by omega
    exact offl (y + 2) (by omega) (by omega) (by rw [w2', cy1, sub_add_cancel])
  have p2 : P.p (y + 2) = P.p (y + 1) + u (c - 1) := by rw [P.step (y + 1) (by omega), cy1]
  -- the target line is far
  have fa : ∀ i j, i ≤ o → j ≤ m → ∀ s : ℕ, w.p j = P.p i + u c → s ≤ 7 → j + s ≤ m := fun i j hi hj s h hs => by
    have f1 := C.far i hi
    have f2 := advance_u g c (P.p i)
    have f3 := adv_le_one g c
    have f4 := (w.lip g j (m - j) (by omega)).2
    rw [show j + (m - j) = m by omega, goal, h, f2] at f4
    omega
  have m7 := fa (y + 1) (y + 2) yo1 (by omega) 7 w2' le_rfl
  have q3 : 3 ≤ q := by
    by_contra h
    have nx : w.D (y + 1 + q) = c - 2 := by
      cases t with
      | nil => have : y + 1 + q = m := A2; exfalso; omega
      | cons q' t => have h1 := A2.1; rw [A2.2.1 _ le_rfl (by omega)]; ring
    rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl
    · refine off (y + 2) (by omega) (y + 3) (by omega) (by omega) ?_
      have v := (u_mid (P.p (y + 1)) (c - 2)).2
      rw [show c - 2 + 2 = c by ring, show c - 2 + 1 = c - 1 by ring] at v
      rw [w.step (y + 2) (by omega), show y + 2 = y + 1 + 1 by omega, nx, show y + 1 + 1 = y + 2 by omega, w2', p2]; exact v.symm
    · have w3 : w.p (y + 3) = P.p (y + 2) + u c := by
        rw [w.step (y + 2) (by omega), A1 (y + 2) (by omega) (by omega), w2', p2]; exact add_right_comm _ _ _
      have w4 : w.p (y + 4) = P.p (y + 2) + u (c - 1) := by
        have v := (u_mid (P.p (y + 2)) (c - 2)).2
        rw [show c - 2 + 2 = c by ring, show c - 2 + 1 = c - 1 by ring] at v
        rw [w.step (y + 3) (by omega), show y + 3 = y + 1 + 2 by omega, nx, show y + 1 + 2 = y + 3 by omega, w3]; exact v
      have h := C.turns (y + 1) (by omega) (by omega)
      have p3 := P.step (y + 2) (by omega)
      rw [show y + 1 + 1 = y + 2 by omega, cy1] at h
      rcases h with h | h | h | h
      · exact off (y + 3) (by omega) (y + 4) (by omega) (by omega) (by rw [p3, h, w4])
      · refine (cl (y + 4)).1 ⟨by omega, by omega, y + 1, by omega, by omega, by rw [show y + 1 + 1 = y + 2 by omega, h, cy1], ?_, fun h => by omega⟩
        rw [w4]; unfold Walk.fin; rw [cy1]
      · exact off (y + 3) (by omega) (y + 3) (by omega) (by omega) (by rw [p3, h, sub_add_cancel, w3])
      · refine off (y + 3) (by omega) (y + 2) (by omega) (by omega) ?_
        have v := (u_mid (P.p (y + 1)) (c - 1)).1
        rw [show c - 1 + 2 = c + 1 by ring, sub_add_cancel] at v
        rw [p3, h, w2', p2, show c - 1 + 2 = c + 1 by ring]; exact v
  refine ⟨q3, ?_⟩
  -- the new plan: only the node `y + 1` is another one
  let w' : Walk m :=
    { p := fun i => if i = y + 1 then P.p (y + 1) else w.p i
      D := fun i => if i = y then c - 1 else if i = y + 1 then c else w.D i
      step := fun i hi => by
        rcases Nat.lt_trichotomy i y with h | rfl | h
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact w.step i hi
        · rw [if_pos rfl, if_neg (by omega), if_pos rfl, S.same_p i le_rfl]; exact p1
        · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h'
          · rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl]; exact w2'
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact w.step i hi
      simple := fun i j hij hj => by
        by_cases h1 : i = y + 1
        · rw [if_pos h1, if_neg (by omega)]; exact S.off (y + 1) j yo1 (by omega) hj
        · rw [if_neg h1]
          by_cases h2 : j = y + 1
          · rw [if_pos h2, S.same_p i (by omega)]; exact P.simple i (y + 1) (by omega) (by omega)
          · rw [if_neg h2]; exact w.simple i j hij hj
      turn := fun i hi => by
        have t0 := w.turn i hi
        have t1 := A1 (y + 1 + 1) (by omega) (by omega)
        by_cases h1 : i + 1 = y
        · have e : w.D i = c := by rw [S.same_D i (by omega), ← hc]; congr 1; omega
          rw [if_pos h1, if_neg (by omega), if_neg (by omega), e]; omega
        · by_cases h2 : i = y
          · rw [if_neg h1, if_pos (by omega), if_pos h2]; omega
          · by_cases h3 : i = y + 1
            · rw [if_neg h1, if_neg (by omega), if_neg h2, if_pos h3, h3, t1]; omega
            · rw [if_neg h1, if_neg (by omega), if_neg h2, if_neg h3]; exact t0 }
  have ep : ∀ i, i ≠ y + 1 → w'.p i = w.p i := fun i h => if_neg h
  have ep1 : w'.p (y + 1) = P.p (y + 1) := if_pos rfl
  have eD : ∀ i, i ≠ y → i ≠ y + 1 → w'.D i = w.D i := fun i h h' => (if_neg h).trans (if_neg h')
  have eD0 : w'.D y = c - 1 := if_pos rfl
  have eD1 : w'.D (y + 1) = c := (if_neg (by omega)).trans (if_pos rfl)
  have St' : St P g a o σ w' (y + 1) :=
    { a_lt := by omega
      y_le := yo1
      lt := by omega
      same_p := fun i hi => by
        by_cases h : i = y + 1
        · rw [h, ep1]
        · rw [ep i h]; exact S.same_p i (by omega)
      same_D := fun i hi => by
        by_cases h : i = y
        · rw [h, eD0, cy]
        · rw [eD i h (by omega)]; exact S.same_D i (by omega)
      left := by rw [eD1, cy1]; omega
      off := fun i j h1 h2 h3 => by rw [ep j (by omega)]; exact S.off i j h1 (by omega) h3
      right := fun k k1 k2 => by
        by_cases h : k = y + 1
        · right; rw [h, eD1, eD _ (by omega) (by omega)]; exact A1 _ (by omega) (by omega)
        · rw [eD k (by omega) h, eD (k + 1) (by omega) (by omega)]; exact S.right k (by omega) k2
      last := fun k hk => by rw [eD k (by omega) (by omega)]; exact S.last k hk
      high := fun i hi => by
        rw [ep m (by omega)]
        by_cases h : i = y + 1
        · rw [h, ep1, goal]; have := C.far (y + 1) yo1; omega
        · rw [ep i h]; exact S.high i hi
      goal := by rw [ep m (by omega)]; exact goal
      short := by have := S.short; push_cast; omega
      side := by rw [ep m (by omega)]; exact S.side }
  refine ⟨w', { toSt := St', alive := fun j j1 j2 => ?_, rim := fun h => by omega, stub := fun k k1 k2 k3 j j1 j2 => ?_, own := fun _ h => ?_ }, by rw [eD1, cy]; omega, ?_⟩
  · rw [ep j (by omega)]; exact F.alive j (by omega) j2
  · rw [ep j (by omega)]; exact F.stub k k1 k2 k3 j (by omega) j2
  · exfalso; rw [Nat.add_sub_cancel, cy1, cy] at h; omega
  · rw [eD1]
    refine ⟨le_rfl, fun r r1 r2 => by rw [show r = y + 1 by omega]; exact eD1, by omega, fun r r1 r2 => ?_, ?_⟩
    · rw [eD r (by omega) (by omega)]; exact A1 r (by omega) (by omega)
    · rw [show y + 1 + 1 + (q - 1) = y + 1 + q by omega]
      exact A2.move rfl (fun κ hκ => eD _ (by omega) (by omega))

/-- the form that was left -/
theorem Stuck.done {h E c : ℕ} {wt : List ℕ} (L : Lost P g a o Dead) (G : Loop wt h E) (M : Mono wt) (H : Stuck P g a o Dead (σ + 1) wt c) : Done1 P g a o Dead (σ + 1) wt (c + E) := by
  obtain ⟨m', w', y', F, cl, e, t, A, R⟩ := H
  have C := L.toChain
  have ay := F.a_lt; have yo := F.y_le; have ym := F.lt
  cases t with
  | nil =>
    exfalso
    obtain ⟨-, -, hm⟩ := A
    have hm : y' + 1 = m' := hm
    have f1 := C.far y' yo
    have f2 := (w'.lip g y' 1 (by omega)).2
    rw [hm, F.goal, F.same_p y' le_rfl] at f2
    push_cast at f2; omega
  | cons q t =>
    obtain ⟨q3, w₂, F₂, lf, A₂⟩ := F.along L cl e rfl (q := q) (t := t) A
    obtain ⟨K, rfl⟩ : ∃ K, q = K + 1 := ⟨q - 1, by omega⟩
    exact (Full.loop L G _ le_rfl F₂ lf A₂ (R.less M (by omega))).one

namespace Setting

variable {n₁ : ℕ} {F : List ℤ}

/-- **From the picture to a legal plan** (Lemmas 7.2 to 7.4 together), without an exception.  `κ`: see `first_done`. -/
theorem done_rel (S : Setting n₁ a o g F) {κ : ℕ} (hκ : κ ≤ 1) (L : Lost S.Γ g a o Dead) (L₁ : Lost S.Γ g a (o + κ) Dead) (tip1 : κ = 1 → Dead (S.Γ.fin o)) (all : o + F.length = n₁)
    (free : ∀ k, a ≤ k → k + 1 ≤ o → S.Γ.D (k + 1) ≠ S.Γ.D k → ∀ i, i ≤ n₁ → S.Γ.p i ≠ S.Γ.fin k)
    {P : ℤ × ℤ} {d : ℤ} {q₀ ex : ℕ} {r : List ℕ} (h : Fits true F P (dirs d (q₀ :: r))) (h0 : 1 ≤ q₀) (hr : ∀ q ∈ r, 2 ≤ q) (st : S.Begins Dead P d ex) (rim : S.Rim Dead P)
    (short : ((q₀ + r.sum : ℕ) : ℤ) + 1 + advance g (S.Γ.p a) + (σ + 1 : ℕ) < advance g (S.Γ.p n₁)) (alive : ∀ t, 1 ≤ t → t ≤ q₀ + r.sum → ¬ Dead (node P (dirs d (q₀ :: r)) t))
    {wt : List ℕ} {η E c : ℕ} (G : Loop wt η E) (M : Mono wt) (c0 : ex = 0 → Rel wt c 0 0 (q₀ :: r)) (c1 : ex = 1 → ∀ z : Fin 6, 2 ≤ z.val → plan wt z q₀ r ≤ c) :
    Done1 S.Γ g a (o + κ) Dead (σ + 1) wt (c + E) := by
  rcases S.first_rel hκ L L₁ tip1 all free h h0 hr st rim short alive G c0 c1 with H | H
  · exact H
  · exact H.done L₁ G M

/-- the same for a plan whose cost is known -/
theorem done (S : Setting n₁ a o g F) {κ : ℕ} (hκ : κ ≤ 1) (L : Lost S.Γ g a o Dead) (L₁ : Lost S.Γ g a (o + κ) Dead) (tip1 : κ = 1 → Dead (S.Γ.fin o)) (all : o + F.length = n₁)
    (free : ∀ k, a ≤ k → k + 1 ≤ o → S.Γ.D (k + 1) ≠ S.Γ.D k → ∀ i, i ≤ n₁ → S.Γ.p i ≠ S.Γ.fin k)
    {P : ℤ × ℤ} {d : ℤ} {q₀ ex : ℕ} {r : List ℕ} (h : Fits true F P (dirs d (q₀ :: r))) (h0 : 1 ≤ q₀) (hr : ∀ q ∈ r, 2 ≤ q) (st : S.Begins Dead P d ex) (rim : S.Rim Dead P)
    (short : ((q₀ + r.sum : ℕ) : ℤ) + 1 + advance g (S.Γ.p a) + (σ + 1 : ℕ) < advance g (S.Γ.p n₁)) (alive : ∀ t, 1 ≤ t → t ≤ q₀ + r.sum → ¬ Dead (node P (dirs d (q₀ :: r)) t))
    {wt : List ℕ} {η E c : ℕ} (G : Loop wt η E) (M : Mono wt) (c0 : ex = 0 → plan wt 0 q₀ r ≤ c) (c1 : ex = 1 → ∀ z : Fin 6, 2 ≤ z.val → plan wt z q₀ r ≤ c) :
    Done1 S.Γ g a (o + κ) Dead (σ + 1) wt (c + E) :=
  S.done_rel hκ L L₁ tip1 all free h h0 hr st rim short alive G M (fun e => Rel.start 0 (c0 e) h0 (by simp) hr) c1

end Setting

end KagomeFront
