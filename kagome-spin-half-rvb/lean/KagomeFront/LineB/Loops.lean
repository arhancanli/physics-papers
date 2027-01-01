/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.List
import KagomeFront.LegalStuck

/-! # Lemmas 7.2 to 7.4 as a procedure on walks, with the price

The last part of `Moves5`, `LegalStart`, `LegalStuck` with `Priced.Rel` in place of `Rel`: the allowance is part of the price of the plan of the picture, so nothing is added at the end.  The replacements themselves
(`Turned`, `Full.step`, `Full.along`) have no number and are used as they are. -/

namespace KagomeFront

open Cost

namespace Cost.Priced

variable {w : List ℕ} {p : Bool → Fin 6 → ℕ → ℕ} {c : ℕ}

theorem Rel.start {x : Fin 6} {Λ : ℕ} {r : List ℕ} (ex : ℕ) (h : planP w p x Λ r ≤ c) (h1 : 1 ≤ Λ) (h2 : x.val = 1 → 2 ≤ Λ) (h3 : ∀ q ∈ r, 2 ≤ q) : Rel w p c x ex ((Λ + ex) :: r) :=
  ⟨x, Λ, r, 0, h, h1, h2, h3, Or.inl ⟨rfl, rfl⟩⟩

theorem Rel.run (G : LoopP w p) {b : ℕ} {t : List ℕ} (H : Rel w p c 0 0 (b :: t)) (hb : 2 ≤ b) {z : Fin 6} (hz : 2 ≤ z.val) : plan w z (b - 1) t ≤ c := by
  obtain ⟨x, Λ, r, s, h0, h1, h2, h3, ⟨rfl, e⟩ | ⟨b', b1, b2, b3, e⟩ | ⟨K, k2, k3, e⟩⟩ := H
  · obtain ⟨e1, rfl⟩ := List.cons.inj e
    have := tip_cost G (s := 0) (b := b - 1) h0 h3 hz (by omega) (by omega)
    rwa [addTo_zero] at this
  · obtain ⟨e1, rfl⟩ := List.cons.inj e
    exact tip_cost G h0 h3 hz (by omega) (by omega)
  · have := (List.cons.inj e).1; omega

theorem mono_plan (M : Mono w) (x : Fin 6) (Λ : ℕ) {K : ℕ} (hK : 2 ≤ K) (t : List ℕ) : planP w p x Λ (K :: t) ≤ planP w p x Λ ((K + 1) :: t) := by
  have := M t.isEmpty K hK
  change p false x Λ + (X w t.isEmpty 1 K + rest w t) ≤ p false x Λ + (X w t.isEmpty 1 (K + 1) + rest w t)
  omega

theorem Rel.less {K : ℕ} {t : List ℕ} (M : Mono w) (H : Rel w p c 0 0 (1 :: (K + 1) :: t)) (hK : 2 ≤ K) : Rel w p c 0 0 (1 :: K :: t) := by
  obtain ⟨x, Λ, r, s, h0, h1, h2, h3, ⟨rfl, e⟩ | ⟨b, b1, b2, b3, e⟩ | ⟨K', k2, k3, e⟩⟩ := H
  · obtain ⟨e1, rfl⟩ := List.cons.inj e
    refine ⟨0, Λ, K :: t, 0, (mono_plan M 0 Λ hK t).trans h0, h1, h2, fun q hq => ?_, Or.inl ⟨rfl, by rw [← e1]⟩⟩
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
        refine ⟨x, Λ, K :: t, 0, (mono_plan M x Λ hK t).trans h0, h1, h2, fun q hq => ?_, Or.inr (Or.inl ⟨1, le_rfl, b2, ?_, rfl⟩)⟩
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

end Cost.Priced

variable {n a o σ m y : ℕ} {P : Walk n} {g : ℤ} {w : Walk m} {Dead : ℤ × ℤ → Prop}

namespace Full

variable (L : Lost P g a o Dead)
include L
variable {wt : List ℕ} {pr : Bool → Fin 6 → ℕ → ℕ} {c : ℕ} (G : LoopP wt pr)
include G

theorem afterP {l : List ℕ} {ex : ℕ} {x₀ : Fin 6} (R : Priced.Rel wt pr c x₀ ex l) (pos : ∀ q ∈ l, 1 ≤ q) (hx : ex = 0 ∧ x₀ = 0 ∨ 1 ≤ ex) (T : Turned P g a o Dead (σ + 1) y ex l)
    (ih : ∀ {m' y' : ℕ} {w' : Walk m'} {l₂ : List ℕ}, area l₂ * (o + 1) + y' < area l * (o + 1) + y → Full P g a o Dead (σ + 1) w' y' → P.D (y' - 1) < w'.D y' → Strokes w' y' (w'.D y') l₂ →
      Priced.Rel wt pr c 0 0 l₂ → Done P g a o Dead (σ + 1) wt c) : Done P g a o Dead (σ + 1) wt c := by
  rcases T with ⟨m', w', y', l₂, F', lf, A', pre, q, l', κ, el, k0, k1, M⟩ | ⟨m', w', y', q, r, F', e, A', cl, el⟩
  · have k0' : pre = [] → κ ≤ q := fun hp => by have := k0 hp; omega
    rcases M with ⟨y1, sl⟩ | de
    · have a1 := Nat.mul_le_mul_right (o + 1) (area_slid el pos k0' k1 sl)
      exact ih (by omega) F' lf A' (R.slid G el k0 k1 sl)
    · have a1 := Nat.mul_le_mul_right (o + 1) (Nat.succ_le_of_lt (area_dented el pos k0' k1 de))
      rw [Nat.succ_mul] at a1
      have := F'.y_le
      exact ih (by omega) F' lf A' (R.dented G el k0 k1 de)
  · subst el
    have R0 : Priced.Rel wt pr c 0 0 (1 :: q :: r) := by
      rcases hx with ⟨rfl, rfl⟩ | hx
      · exact R
      · obtain ⟨x, Λ, r', s, h0, h1, h2, h3, ⟨-, e'⟩ | h4⟩ := R
        · have := (List.cons.inj e').1; omega
        · exact ⟨x, Λ, r', s, h0, h1, h2, h3, Or.inr h4⟩
    have bg := R0.big
    exact ⟨m', w', y', F', cl, Or.inr ⟨e, q, r, A', bg q List.mem_cons_self, fun p hp => bg p (List.mem_cons_of_mem _ hp), fun z hz => R0.tip G hz⟩⟩

theorem loopP : ∀ (μ : ℕ) {m y : ℕ} {w : Walk m} {l : List ℕ}, area l * (o + 1) + y ≤ μ → Full P g a o Dead (σ + 1) w y → P.D (y - 1) < w.D y → Strokes w y (w.D y) l → Priced.Rel wt pr c 0 0 l →
    Done P g a o Dead (σ + 1) wt c := by
  intro μ
  induction μ with
  | zero => intro m y w l hμ F _ _ _; have := F.a_lt; omega
  | succ μ ih =>
    intro m y w l hμ F lf A R
    rcases F.step L A R.big (ex := 0) (Or.inl rfl) with cl | tu
    · cases l with
      | nil => have h : y = m := A; have := F.lt; omega
      | cons b t => exact ⟨m, w, y, F, cl, Or.inl ⟨lf, b, t, A, R.big, R.cost G⟩⟩
    · exact afterP L G R A.pos (Or.inl ⟨rfl, rfl⟩) tu (fun hm F' lf' A' R' => ih (by omega) F' lf' A' R')

/-- **Lemma 7.4.**  A plan that keeps the invariant (`Full`), with rays of the lengths `l` and a cost of at most `c` (`Rel`), has no contact with the chain but its start, or there is a plan of this kind with
a cost of at most `c`.  `ex = 1`: the plan starts straight on at a tip; then the node after one more edge must not be the tip of a
YOUNGER corner (excluded in the rule: this corner is known in the picture). -/
theorem legalP (F : Full P g a o Dead (σ + 1) w y) {l : List ℕ} (A : Strokes w y (w.D y) l) {x₀ : Fin 6} {ex : ℕ} (R : Priced.Rel wt pr c x₀ ex l)
    (hz : (ex = 0 ∧ x₀ = 0 ∧ P.D (y - 1) < w.D y) ∨ (ex = 1 ∧ P.D (y - 1) = w.D y ∧ ∀ k, y ≤ k → k + 1 ≤ o → P.D (k + 1) = P.D k - 1 → w.p (y + 2) ≠ P.fin k)) : Clean P a o w y ∨ Done P g a o Dead (σ + 1) wt c := by
  rcases hz with ⟨rfl, rfl, lf⟩ | ⟨rfl, h1, h2⟩
  · exact Or.inr (loopP L G _ le_rfl F lf A R)
  · rcases F.step L A R.big (Or.inr ⟨rfl, h1, h2⟩) with cl | tu
    · exact Or.inl cl
    · exact Or.inr (afterP L G R A.pos (Or.inr le_rfl) tu (fun _ F' lf' A' R' => loopP L G _ le_rfl F' lf' A' R'))

end Full

/-- the one form that is left (`Stuck`), with the price -/
def StuckP {n : ℕ} (P : Walk n) (g : ℤ) (a o : ℕ) (Dead : ℤ × ℤ → Prop) (σ : ℕ) (wt : List ℕ) (pr : Bool → Fin 6 → ℕ → ℕ) (c : ℕ) : Prop :=
  ∃ m', ∃ w' : Walk m', ∃ y', Full P g a o Dead σ w' y' ∧ Clean P a o w' y' ∧ P.D (y' - 1) = w'.D y' ∧ ∃ t, Strokes w' y' (w'.D y') (1 :: t) ∧ Priced.Rel wt pr c 0 0 (1 :: t)

section

theorem Full.from_cutP {n a o σ m y c b : ℕ} {pr : Bool → Fin 6 → ℕ → ℕ} {g : ℤ} {P : Walk n} {w : Walk m} {Dead : ℤ × ℤ → Prop} {wt l' : List ℕ} (L : Lost P g a o Dead) (G : LoopP wt pr)
    (F : Full P g a o Dead (σ + 1) w y) (A : Strokes w y (w.D y) (b :: l')) (R : Priced.Rel wt pr c 0 0 (b :: l')) : Done1 P g a o Dead (σ + 1) wt c ∨ StuckP P g a o Dead (σ + 1) wt pr c := by
  have C := L.toChain; have S := F.toSt
  have ay := S.a_lt; have yo := S.y_le; have lf := S.left
  rcases lt_or_ge (P.D (y - 1)) (w.D y) with h1 | h1
  · exact Or.inl (Full.loopP L G _ le_rfl F h1 A R).one
  · have tn := C.turns (y - 1) (by omega) (by omega)
    rw [show y - 1 + 1 = y by omega] at tn
    have e : P.D (y - 1) = w.D y := by omega
    have b1 := A.pos b List.mem_cons_self
    rcases F.step L A R.big (Or.inl rfl) with cl | tu
    · rcases Nat.lt_or_ge b 2 with b2 | b2
      · obtain rfl : b = 1 := by omega
        exact Or.inr ⟨m, w, y, F, cl, e, l', A, R⟩
      · exact Or.inl ⟨m, w, y, F, cl, Or.inr ⟨e, b - 1, l', by rw [Nat.sub_add_cancel b1]; exact A, by omega, R.big, fun z hz => R.run G b2 hz⟩⟩
    · exact Or.inl (Full.afterP L G R A.pos (Or.inl ⟨rfl, rfl⟩) tu (fun _ F' lf' A' R' => Full.loopP L G _ le_rfl F' lf' A' R')).one

end

namespace Setting

variable {n₁ a o σ : ℕ} {g : ℤ} {F : List ℤ} {Dead : ℤ × ℤ → Prop}

theorem first_relP (S : Setting n₁ a o g F) {κ : ℕ} (hκ : κ ≤ 1) (L : Lost S.Γ g a o Dead) (L₁ : Lost S.Γ g a (o + κ) Dead) (tip1 : κ = 1 → Dead (S.Γ.fin o)) (all : o + F.length = n₁)
    (free : ∀ k, a ≤ k → k + 1 ≤ o → S.Γ.D (k + 1) ≠ S.Γ.D k → ∀ i, i ≤ n₁ → S.Γ.p i ≠ S.Γ.fin k)
    {P : ℤ × ℤ} {d : ℤ} {q₀ ex : ℕ} {r : List ℕ} (h : Fits true F P (dirs d (q₀ :: r))) (h0 : 1 ≤ q₀) (hr : ∀ q ∈ r, 2 ≤ q) (st : S.Begins Dead P d ex) (rim : S.Rim Dead P)
    (short : ((q₀ + r.sum : ℕ) : ℤ) + 1 + advance g (S.Γ.p a) + (σ + 1 : ℕ) < advance g (S.Γ.p n₁)) (alive : ∀ t, 1 ≤ t → t ≤ q₀ + r.sum → ¬ Dead (node P (dirs d (q₀ :: r)) t))
    {wt : List ℕ} {pr : Bool → Fin 6 → ℕ → ℕ} {c : ℕ} (G : LoopP wt pr) (c0 : ex = 0 → Priced.Rel wt pr c 0 0 (q₀ :: r)) (c1 : ex = 1 → ∀ z : Fin 6, 2 ≤ z.val → Priced.planP wt pr z q₀ r ≤ c) :
    Done1 S.Γ g a (o + κ) Dead (σ + 1) wt c ∨ StuckP S.Γ g a (o + κ) Dead (σ + 1) wt pr c := by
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
    · exact Fu.from_cutP L₁ G St' (c0 rfl)
    · rw [hs, node_zero] at h4
      have kA := S.Γ.index_eq (by omega) (by omega) (h4.trans k6)
      have DA : S.Γ.D (A + 1 - 1) = f.w.D (A + 1) := by rw [Dy, Nat.add_sub_cancel, show A = k by omega, k4]; simp
      rcases Fu.legalP L₁ G St' (x₀ := 2) (Priced.Rel.start 1 (c1 rfl 2 (by decide)) h0 (fun h' => absurd h' (by decide)) hr) (Or.inr ⟨rfl, DA, fun k' a1 a2 a3 => by
        have e2 : node Q (dirs d ((q₀ + 1) :: r)) (s + 2) = P + u d := by rw [hs]; exact n2
        rw [(wp 2).trans e2]
        rcases Nat.lt_or_ge k' o with ko | ko
        · exact k7 k' (by omega) ko a3
        · have h' := al 2 (by omega) (by rw [lds]; omega)
          rw [n2] at h'
          rw [show k' = o by omega]
          exact fun h => h' (by rw [h]; exact tip1 (by omega))⟩) with cl | dn
      · exact Or.inl ⟨_, f.w, A + 1, Fu, cl, Or.inr ⟨DA, q₀, r, St', h0, hr, fun z hz => (Priced.plan_le G z q₀ r).trans (c1 rfl z hz)⟩⟩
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
    refine Fu.from_cutP L₁ G St' ?_
    rcases tip with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Priced.Rel.cut G (c0 rfl) e1 b1 cut b2
    · exact Priced.Rel.cut G (Priced.Rel.start (x := 2) 1 (c1 rfl 2 (by decide)) h0 (fun h' => absurd h' (by decide)) hr) e1 b1 cut b2

/-- the same for a plan whose cost is known -/
theorem first_doneP (S : Setting n₁ a o g F) {κ : ℕ} (hκ : κ ≤ 1) (L : Lost S.Γ g a o Dead) (L₁ : Lost S.Γ g a (o + κ) Dead) (tip1 : κ = 1 → Dead (S.Γ.fin o)) (all : o + F.length = n₁)
    (free : ∀ k, a ≤ k → k + 1 ≤ o → S.Γ.D (k + 1) ≠ S.Γ.D k → ∀ i, i ≤ n₁ → S.Γ.p i ≠ S.Γ.fin k)
    {P : ℤ × ℤ} {d : ℤ} {q₀ ex : ℕ} {r : List ℕ} (h : Fits true F P (dirs d (q₀ :: r))) (h0 : 1 ≤ q₀) (hr : ∀ q ∈ r, 2 ≤ q) (st : S.Begins Dead P d ex) (rim : S.Rim Dead P)
    (short : ((q₀ + r.sum : ℕ) : ℤ) + 1 + advance g (S.Γ.p a) + (σ + 1 : ℕ) < advance g (S.Γ.p n₁)) (alive : ∀ t, 1 ≤ t → t ≤ q₀ + r.sum → ¬ Dead (node P (dirs d (q₀ :: r)) t))
    {wt : List ℕ} {pr : Bool → Fin 6 → ℕ → ℕ} {c : ℕ} (G : LoopP wt pr) (c0 : ex = 0 → Priced.planP wt pr 0 q₀ r ≤ c) (c1 : ex = 1 → ∀ z : Fin 6, 2 ≤ z.val → Priced.planP wt pr z q₀ r ≤ c) :
    Done1 S.Γ g a (o + κ) Dead (σ + 1) wt c ∨ StuckP S.Γ g a (o + κ) Dead (σ + 1) wt pr c :=
  S.first_relP hκ L L₁ tip1 all free h h0 hr st rim short alive G (fun e => Priced.Rel.start 0 (c0 e) h0 (by simp) hr) c1

end Setting

theorem StuckP.done {pr : Bool → Fin 6 → ℕ → ℕ} {c : ℕ} {wt : List ℕ} (L : Lost P g a o Dead) (G : LoopP wt pr) (M : Mono wt) (H : StuckP P g a o Dead (σ + 1) wt pr c) : Done1 P g a o Dead (σ + 1) wt c := by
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
    exact (Full.loopP L G _ le_rfl F₂ lf A₂ (R.less M (by omega))).one

namespace Setting

variable {n₁ : ℕ} {F : List ℤ}

theorem done_relP (S : Setting n₁ a o g F) {κ : ℕ} (hκ : κ ≤ 1) (L : Lost S.Γ g a o Dead) (L₁ : Lost S.Γ g a (o + κ) Dead) (tip1 : κ = 1 → Dead (S.Γ.fin o)) (all : o + F.length = n₁)
    (free : ∀ k, a ≤ k → k + 1 ≤ o → S.Γ.D (k + 1) ≠ S.Γ.D k → ∀ i, i ≤ n₁ → S.Γ.p i ≠ S.Γ.fin k)
    {P : ℤ × ℤ} {d : ℤ} {q₀ ex : ℕ} {r : List ℕ} (h : Fits true F P (dirs d (q₀ :: r))) (h0 : 1 ≤ q₀) (hr : ∀ q ∈ r, 2 ≤ q) (st : S.Begins Dead P d ex) (rim : S.Rim Dead P)
    (short : ((q₀ + r.sum : ℕ) : ℤ) + 1 + advance g (S.Γ.p a) + (σ + 1 : ℕ) < advance g (S.Γ.p n₁)) (alive : ∀ t, 1 ≤ t → t ≤ q₀ + r.sum → ¬ Dead (node P (dirs d (q₀ :: r)) t))
    {wt : List ℕ} {pr : Bool → Fin 6 → ℕ → ℕ} {c : ℕ} (G : LoopP wt pr) (M : Mono wt) (c0 : ex = 0 → Priced.Rel wt pr c 0 0 (q₀ :: r)) (c1 : ex = 1 → ∀ z : Fin 6, 2 ≤ z.val → Priced.planP wt pr z q₀ r ≤ c) :
    Done1 S.Γ g a (o + κ) Dead (σ + 1) wt c := by
  rcases S.first_relP hκ L L₁ tip1 all free h h0 hr st rim short alive G c0 c1 with H | H
  · exact H
  · exact H.done L₁ G M

/-- the same for a plan whose cost is known -/
theorem doneP (S : Setting n₁ a o g F) {κ : ℕ} (hκ : κ ≤ 1) (L : Lost S.Γ g a o Dead) (L₁ : Lost S.Γ g a (o + κ) Dead) (tip1 : κ = 1 → Dead (S.Γ.fin o)) (all : o + F.length = n₁)
    (free : ∀ k, a ≤ k → k + 1 ≤ o → S.Γ.D (k + 1) ≠ S.Γ.D k → ∀ i, i ≤ n₁ → S.Γ.p i ≠ S.Γ.fin k)
    {P : ℤ × ℤ} {d : ℤ} {q₀ ex : ℕ} {r : List ℕ} (h : Fits true F P (dirs d (q₀ :: r))) (h0 : 1 ≤ q₀) (hr : ∀ q ∈ r, 2 ≤ q) (st : S.Begins Dead P d ex) (rim : S.Rim Dead P)
    (short : ((q₀ + r.sum : ℕ) : ℤ) + 1 + advance g (S.Γ.p a) + (σ + 1 : ℕ) < advance g (S.Γ.p n₁)) (alive : ∀ t, 1 ≤ t → t ≤ q₀ + r.sum → ¬ Dead (node P (dirs d (q₀ :: r)) t))
    {wt : List ℕ} {pr : Bool → Fin 6 → ℕ → ℕ} {c : ℕ} (G : LoopP wt pr) (M : Mono wt) (c0 : ex = 0 → Priced.planP wt pr 0 q₀ r ≤ c) (c1 : ex = 1 → ∀ z : Fin 6, 2 ≤ z.val → Priced.planP wt pr z q₀ r ≤ c) :
    Done1 S.Γ g a (o + κ) Dead (σ + 1) wt c :=
  S.done_relP hκ L L₁ tip1 all free h h0 hr st rim short alive G M (fun e => Priced.Rel.start 0 (c0 e) h0 (by simp) hr) c1

end Setting

end KagomeFront
