/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.AssembledT

/-! # The assembled theorem with moves in the form "THERE IS a next state"

`Zok.turn`, `.last`, `.fail` of `LeftT` speak of EVERY state `t` that the rule could take; the rule takes ONE.  `LeftE` asks for one good next state (`TurnR`, `LastR`, `FailR`, `BeginR`), for one start state, and of the invariant `I` only what a unit needs (`KeepU`).
`leftE_of_T`: `LeftE` asks for less than `LeftT`.  **`plain_half_E`**: the theorem from `LeftE`.
`also`: an invariant `E` of the walk is put on the fitting states (`u` fits `s` and `E s`), so **the law needs no new field and every lemma proved for it stays as it is**; `unitR_also` to `closeR_also`. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Pic Cost

/-- of the invariant of the lost points only what a unit needs. -/
structure KeepU (c : Params) (K Kf : ℝ) (Λ : Law) (x : ℕ → ℤ) (W : ℤ) (I : Inv) (Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop) : Prop where
  ahead : ∀ (s : State c K Kf (lawI c K Kf Λ x W I)) (t : State c K Kf (lawK c K Kf Λ x W)), ¬ s.start → s.ph ≤ 5 → s.Typical → UnitMove s.toL t → (∃ (m : ℕ) (h : s.B.o + m < s.B.n), t.B = s.B.go m h) → t.mark.past = s.mark.past →
    t.mark.lost = id s.mark.lost → I t.ph t.mark.past t.B t.mark.lost
  loss : ∀ (s : State c K Kf (lawI c K Kf Λ x W I)) (t : State c K Kf (lawK c K Kf Λ x W)) (l l' : List ℕ) (N i : ℕ), ¬ s.start → s.ph ≤ 5 → s.Typical → UnitMove s.toL t → i < 6 → t.B.Rays l' → Q s.B l N i t.B l' →
    t.mark.past = s.mark.past → t.mark.lost = id (s.mark.lost ∪ {lostPt s.B i}) → I t.ph t.mark.past t.B t.mark.lost

section unit
open Finset
variable {c : Params} {K Kf : ℝ} {x : ℕ → ℤ} {W : ℤ} {I : Inv} {ℓ : Gen.Line} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop}

/-- `unit_T` with `KeepU` (the same proof, copied by a script) -/
theorem unit_E (Nu : ℓ.Num) (Rm : Room c K Kf) (hm : 2 ≤ c.n / 1048576) (hW : (W : ℝ) + 2 ≤ c.n / 1048576) (hW2 : (W : ℝ) ≤ c.K₂) (Kp : KeepU c K Kf (lawF (costG ℓ) c.n) x W I Q) (hU : UnitQD ℓ c K Kf Q) :
    UnitN c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I) ℓ (TrT ℓ Q) := by
  intro C s h5 ns nt sf RS
  have H := sameI s (by omega)
  obtain ⟨D, u1, u2, u3, l, T, N, S, -, co, q1, m₆, hm₆, dn, q6⟩ := hU (Coins.still _) s.mark.low (by rw [H.ph]; exact h5) (fun h => ns (H.start.1 h)) (lawK_turn s.toL ns h5 nt) (H.safe sf)
    (fun p => ⟨H.round (RS (by rw [← H.ph]; exact p)).1, H.sector (RS (by rw [← H.ph]; exact p)).2⟩)
  have len : (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ≤ 6 := by rw [← length_probs]; exact (Nu _).2.2
  rw [H.B] at S q1 hm₆ dn
  have q6 : (D.next s.mark.low 6).B = s.B.go m₆ hm₆ := by rw [q6]; congr 1; exact H.B
  have R : 1 ≤ s.ph → Round s := fun p => (RS p).1
  have six : ∃ t : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I), UnitMove s t ∧ t.V = (D.next s.mark.low 6).V ∧ t.B = (D.next s.mark.low 6).B ∧ (s.ph ≤ 4 → (t.turn ↔ (D.next s.mark.low 6).turn)) ∧ TrI id Q s l N 6 t ∧ (∃ (k : ℕ) (h : s.B.o + k < s.B.n), s.B.Done (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length k ∧ t.B = s.B.go k h) := by
    obtain ⟨t, M, e1, e2, e3, e4⟩ := unit_K Rm hm hW hW2 s.toL h5 ns nt R (u2 6) (id s.mark.lost)
    have go : ∃ (m : ℕ) (h : s.B.o + m < s.B.n), t.B = s.B.go m h := ⟨m₆, hm₆, e2.trans q6⟩
    have i := Kp.ahead s t ns h5 ⟨sf, nt, RS⟩ M go (by rw [e3]; rfl) (by rw [e3])
    exact ⟨t.toI (fun h => absurd h M.start) (fun _ _ => i) (by have q := M.ph; change t.ph = s.ph at q; omega), M.toI _ _ _, e1, e2, e4, ⟨by change t.mark.past = _; rw [e3]; rfl, fun h => absurd rfl h, fun _ => ⟨by change t.mark.lost = _; rw [e3], go⟩⟩, m₆, hm₆, dn, e2.trans q6⟩
  have all : ∀ i : Fin 7, ∃ t : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I), UnitMove s t ∧ t.V - s.V ≤ c.J ∧
      (D.p s.mark.low i = 0 ∨ (t.V = (D.next s.mark.low i).V ∧ t.B = (D.next s.mark.low i).B ∧ (s.ph ≤ 4 → (t.turn ↔ (D.next s.mark.low i).turn)))) ∧
      (((i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → TrI id Q s l N i t ∧ (i = 6 → (∃ (k : ℕ) (h : s.B.o + k < s.B.n), s.B.Done (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length k ∧ t.B = s.B.go k h))) := by
    intro i
    by_cases i6 : i = 6
    · subst i6
      obtain ⟨t, M, e1, e2, e3, e4⟩ := six
      exact ⟨t, M, by rw [e1, ← H.V]; exact u1.2.1 6, Or.inr ⟨e1, e2, e3⟩, fun _ => ⟨e4.1, fun _ => e4.2⟩⟩
    by_cases il : (i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length
    · obtain ⟨l', r1, r2⟩ := q1 i il
      obtain ⟨t, M, e1, e2, e3, e4⟩ := unit_K Rm hm hW hW2 s.toL h5 ns nt R (u2 i) (id (s.mark.lost ∪ {lostPt s.B i}))
      rw [← e2] at r1 r2
      have j := Kp.loss s t l l' N i ns h5 ⟨sf, nt, RS⟩ M (by omega) r1 r2 (by rw [e3]; rfl) (by rw [e3])
      exact ⟨t.toI (fun h => absurd h M.start) (fun _ _ => j) (by have q := M.ph; change t.ph = s.ph at q; omega), M.toI _ _ _, by change t.V - s.V ≤ _; rw [e1, ← H.V]; exact u1.2.1 i, Or.inr ⟨e1, e2, e4⟩,
        fun _ => ⟨⟨by change t.mark.past = _; rw [e3]; rfl, fun _ => ⟨by change t.mark.lost = _; rw [e3], l', r1, r2⟩, fun h => absurd h i6⟩, fun h => absurd h i6⟩⟩
    · obtain ⟨t, M, e1, e2, e3, e4⟩ := six
      refine ⟨t, M, by rw [e1, ← H.V]; exact u1.2.1 6, Or.inl ?_, fun h => (h.elim il i6).elim⟩
      rw [co i, coin, if_neg (show ¬ (i : ℕ) = 6 from fun h => i6 (Fin.ext h)), List.getD_eq_default _ _ (by rw [length_probs]; omega)]
      simp
  choose n a1 a2 a3 a4 using all
  let N' : Coins (State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I)) (Fin 7) := ⟨fun _ => D.p s.mark.low, fun _ => n, fun _ => D.p_nonneg _, fun _ => D.p_sum _⟩
  refine ⟨N', ⟨u1.1, a2, ?_⟩, a1, fun sl => ?_, l, T, N, S, co, fun i hi => ⟨(a4 i hi).1, a1 i, ⟨sf, nt, RS⟩, (a4 i hi).2⟩⟩
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) u1.2.2
    change D.p s.mark.low i * ((n i).V - s.V) = D.p s.mark.low i * ((D.next s.mark.low i).V - s.mark.low.V)
    rcases a3 i with e | ⟨e, -⟩
    · rw [e, zero_mul, zero_mul]
    · rw [e, H.V]
  · rcases Nat.lt_or_ge s.ph 5 with p | p
    · have iffs := (s.legal.1.1 (by omega)).2.2.2.2.2.2 (by omega)
      obtain ⟨v1, v2⟩ := u3 (iffs.1.2 sl)
      have tr : ∀ i, D.p s.mark.low i = 0 ∨ ((n i).turn ↔ (D.next s.mark.low i).turn) := fun i => (a3 i).imp id fun q => q.2.2 (by omega)
      have hf : ∀ i, D.p s.mark.low i = 0 ∨ ((n i).turn ∨ (n i).B.Half ↔ (D.next s.mark.low i).turn ∨ (D.next s.mark.low i).B.Half) := fun i => (a3 i).imp id fun q => by rw [q.2.2 (by omega), q.2.1]
      have e : s.mark.low.B.Half ↔ s.B.Half := by rw [H.B]
      have c1 : N'.chance State.turn s = D.chance State.turn s.mark.low := chance_eq N' D (fun _ => rfl) tr
      have c2 : N'.chance (fun t => t.turn ∨ t.B.Half) s = D.chance (fun t => t.turn ∨ t.B.Half) s.mark.low := chance_eq (P := fun t => t.turn ∨ t.B.Half) (P' := fun t => t.turn ∨ t.B.Half) N' D (fun _ => rfl) hf
      exact ⟨fun h => le_trans (v1 (e.2 h)) (le_of_eq c1.symm), fun h => le_trans (v2 (fun q => h (e.1 q))) (le_of_eq c2.symm)⟩
    · exact absurd ((s.legal.1.2.2.2.2.1 ns (by omega)).1.2 sl) nt
end unit

/-! ## An invariant of the walk on the fitting states -/
section also
variable {c : Params} {K Kf : ℝ} {Λ : Law} {m : Ensemble} {z : State c K Kf Λ → Set m.St} {E : State c K Kf Λ → Prop}

/-- `u` fits `s`, and `s` has the property `E` -/
def also (E : State c K Kf Λ → Prop) (z : State c K Kf Λ → Set m.St) (s : State c K Kf Λ) : Set m.St := {u | E s ∧ u ∈ z s}

theorem real_also {D : Coins (State c K Kf Λ) (Fin 7)} {s : State c K Kf Λ} (h : m.RealAt D z s) (e : E s → ∀ i, 0 < D.p s i → E (D.next s i)) : m.RealAt D (also E z) s :=
  fun d hd u hu => h d (fun i p v hv => hd i p v ⟨e hu.1 i p, hv⟩) u hu.2

theorem unitR_also (h : UnitR c K Kf Λ m z) (e : ∀ s t, UnitMove s t → ¬ s.start → E s → E t) : UnitR c K Kf Λ m (also E z) := fun C s a1 a2 a3 a4 a5 => by
  obtain ⟨D, u1, u2, u3, u4⟩ := h C s a1 a2 a3 a4 a5
  exact ⟨D, u1, u2, u3, fun lo => real_also (u4 lo) fun es i _ => e s _ (u2 i) a2 es⟩

theorem turnR_also (h : TurnR c K Kf Λ m z) (e : ∀ s t, TurnMove s t → E s → E t) : TurnR c K Kf Λ m (also E z) := fun C s a1 a2 a3 a4 a5 a6 a7 a8 => by
  obtain ⟨D, u⟩ := h C s a1 a2 a3 a4 a5 a6 a7 a8
  exact ⟨D, fun i => ⟨(u i).1, fun _ hu => ⟨e s _ (u i).1 hu.1, (u i).2 hu.2⟩⟩⟩

theorem lastR_also (h : LastR c K Kf Λ m z) (e : ∀ s t, LastMove s t → E s → E t) : LastR c K Kf Λ m (also E z) := fun C s a1 a2 a3 a4 a5 a6 a7 => by
  obtain ⟨D, u⟩ := h C s a1 a2 a3 a4 a5 a6 a7
  exact ⟨D, fun i => ⟨(u i).1, fun _ hu => ⟨e s _ (u i).1 hu.1, (u i).2 hu.2⟩⟩⟩

theorem closeR_also (h : CloseR c K Kf Λ m z) (e : ∀ s t, UnitMove s t → ¬ s.start → E s → E t) (e7 : ∀ t : State c K Kf Λ, t.ph = 7 → E t) : CloseR c K Kf Λ m (also E z) := fun C s a1 a2 a3 a4 a5 a6 => by
  obtain ⟨D, u1, u2, u3⟩ := h C s a1 a2 a3 a4 a5 a6
  refine ⟨D, u1, u2, real_also u3 fun es i _ => ?_⟩
  rcases u1 with ⟨-, k⟩ | ⟨k, -⟩
  · exact e s _ (k i) a2 es
  · rcases (k i).2 with k | k
    · exact e7 _ k
    · exact e s _ k a2 es

theorem runsU_also {ℓ : Gen.Line} {Tr : State c K Kf Λ → List ℕ → ℕ → Fin 7 → State c K Kf Λ → Prop} (e : ∀ s l N i t, Tr s l N i t → ¬ s.start → E s → E t)
    (h : ∀ (s : State c K Kf Λ) (l : List ℕ) (T N : ℕ), E s → s.ph ≤ 5 → ¬ s.start → s.B.Sound l T N → ∀ t : Fin 7 → State c K Kf Λ, (∀ i : Fin 7, ((i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → Tr s l N i (t i)) → ¬ s.Low →
      ∀ u ∈ z s, ∃ ws ls v, m.Run u ws ((Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).map (fun f : ℕ => (f : ℝ) / 10000)) ls v ∧ (∀ (i : Fin 7) (hi : (i : ℕ) < ls.length), ls[(i : ℕ)] ∈ z (t i)) ∧ v ∈ z (t 6)) : RunsU c K Kf Λ m (also E z) ℓ Tr := by
  intro s l T N a b S t ht lo u hu
  obtain ⟨ws, ls, v, r, r1, r2⟩ := h s l T N hu.1 a b S t ht lo u hu.2
  have len : ls.length = (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length := by simpa using (Ensemble.Run.length _ _ _ _ _ r).1
  exact ⟨ws, ls, v, r, fun i hi => ⟨e s l N i _ (ht i (Or.inl (by omega))) b hu.1, r1 i hi⟩, e s l N 6 _ (ht 6 (Or.inr rfl)) b hu.1, r2⟩
end also

/-! ## The theorem -/

variable {w : ℤ} {ℓ : Gen.Line}

/-- **what is left for a line, with the moves in the form "there is"** -/
def LeftE (ℓ : Gen.Line) {P : Type*} (dep : P → ℝ) (val : P → Set ℝ) (h : ℝ) : Prop := ∃ Q, LegalisesG ℓ Q ∧ ∃ (w : ℤ) (J' : ℝ), ∀ (J : ℝ) (J₀ : ℕ) (δ c₂ : ℝ), J' ≤ J → 0 < δ → 0 < c₂ → ∃ lam₁ : ℕ, ∀ lam, lam₁ ≤ lam →
  ∃ ps pc N₁ : ℝ, 0 < ps ∧ ps < 1 ∧ 0 < pc ∧ pc ≤ 1 ∧ ∀ p, N₁ ≤ dep p →
    ∃ (x : ℕ → ℤ) (I : Inv) (m : Ensemble) (z : LineWalk ℓ (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (wideL lam) (lawL ℓ (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) lam x w I) → Set m.St),
      KeepU (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) (dep p)) x (w + 6) I Q ∧ RunsU (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (14 * (ℓ.eta : ℝ)) (wideL lam) _ m z ℓ (TrT ℓ Q) ∧
      TurnR (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (14 * (ℓ.eta : ℝ)) (wideL lam) _ m z ∧ LastR (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (14 * (ℓ.eta : ℝ)) (wideL lam) _ m z ∧ BeginR (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (14 * (ℓ.eta : ℝ)) (wideL lam) _ m z ∧
      FailR (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (14 * (ℓ.eta : ℝ)) (wideL lam) _ m z ∧ CloseR (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (14 * (ℓ.eta : ℝ)) (wideL lam) _ m z ∧ (∀ s, ∀ u ∈ z s, m.Osc u h) ∧ (∀ s, s.ph = 7 → ∀ u ∈ z s, m.Osc u 0) ∧
      ∃ s : LineWalk ℓ (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (wideL lam) (lawL ℓ (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) lam x w I), s.start ∧ s.ph = 0 ∧ dep p / 1024 ≤ av 0 (s.B.Γ.p s.B.a) ∧ av 0 (s.B.Γ.p s.B.a) ≤ dep p / 440 ∧ ∃ u ∈ z s, val p ⊆ m.R u

theorem fills_of_E (Fl : ℓ.Full) (U : ℓ.Upper) (Ab : ℓ.Above) (Nu : ℓ.Num) (e6 : ℓ.eta ≤ 1000000) {P : Type*} {dep : P → ℝ} {val : P → Set ℝ} {h : ℝ} (hb : Gen.BeginningsK ℓ) (L : LeftE ℓ dep val h) : Fills ℓ dep val h := by
  obtain ⟨Q, hL, w, J', L⟩ := L
  have e1 : (1 : ℝ) ≤ ℓ.eta := by exact_mod_cast Fl.pos
  have e6' : (ℓ.eta : ℝ) ≤ 1000000 := by exact_mod_cast e6
  obtain ⟨J₂, J₃, hU⟩ := unit_state_coinD Fl Nu (fareG Fl U Ab) hb hL
  refine ⟨Q, hL, max (max J' 0) (J₂ + J₃), fun J J₀ δ c₂ hJ d1 d2 => ?_⟩
  obtain ⟨lam₁, L⟩ := L J J₀ δ c₂ ((le_max_left _ _).trans ((le_max_left _ _).trans hJ)) d1 d2
  refine ⟨max lam₁ (max 3 (w.toNat + 6)), fun lam hl => ?_⟩
  obtain ⟨ps, pc, N₁, p1, p2, p3, p4, L⟩ := L lam ((le_max_left _ _).trans hl)
  have wl : max w 0 + 6 ≤ lam := by have := (le_max_right 3 (w.toNat + 6)).trans ((le_max_right _ _).trans hl); omega
  refine ⟨ps, pc, max N₁ (farL lam), p1, p2, p3, p4, fun p hp => ?_⟩
  obtain ⟨x, I, m, z, Kp, runs, tu, la, be, fa, close, osc, shut, s, s1, s2, s3, s4, fit⟩ := L p ((le_max_left _ _).trans hp)
  have hn := (le_max_right _ _).trans hp
  have j0 : (0 : ℝ) ≤ J := (le_max_right _ _).trans ((le_max_left _ _).trans hJ)
  have jj : (J₂ : ℝ) + J₃ ≤ J := (le_max_right _ _).trans hJ
  have n2 : (0 : ℝ) ≤ J₂ := Nat.cast_nonneg _
  have n3 : (0 : ℝ) ≤ J₃ := Nat.cast_nonneg _
  have n0 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have nl : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
  have Rm : Room (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (14 * (ℓ.eta : ℝ)) (wideL lam) := room_cst e1 j0 hn
  obtain ⟨r1, r2, r3, r4⟩ := relations e1 lam
  obtain ⟨a1, a2, a3, -⟩ := consts e1 e6' hn (le_max_right w 0) wl
  have ww : ((w + 6 : ℤ) : ℝ) ≤ ((max w 0 + 6 : ℤ) : ℝ) := by exact_mod_cast (by omega : w + 6 ≤ max w 0 + 6)
  have D := hU (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (14 * (ℓ.eta : ℝ)) (wideL lam) Rm rfl le_rfl (by change (0 : ℝ) ≤ lam + 14 * ℓ.eta + 16; linarith) (by change (J₂ : ℝ) ≤ J + (J + 16 * ℓ.eta) + J₀; linarith) (by change (J₃ : ℝ) ≤ J; linarith)
    le_rfl le_rfl (by change (73 : ℝ) * 1048576 ≤ dep p; linarith)
  exact ⟨_, m, z, TrT ℓ Q, { unit := fun _ => unit_E Nu Rm a1 (by linarith) (by linarith) Kp D, runs := runs, turned := fun _ => tu, begins := fun _ => be, fails := fun _ => fa, last := la, close := close, osc := osc, shut := shut }, s, s1, s2, s3, s4, fit⟩

/-- `LeftE` asks for less than `LeftT` -/
theorem leftE_of_T (Fl : ℓ.Full) (U : ℓ.Upper) (Ab : ℓ.Above) (e6 : ℓ.eta ≤ 1000000) {P : Type*} {dep : P → ℝ} {val : P → Set ℝ} {h : ℝ} (L : LeftT ℓ dep val h) : LeftE ℓ dep val h := by
  obtain ⟨Q, hL, w, J', L⟩ := L
  have P' := fareG Fl U Ab
  have e1 : (1 : ℝ) ≤ ℓ.eta := by exact_mod_cast Fl.pos
  have e6' : (ℓ.eta : ℝ) ≤ 1000000 := by exact_mod_cast e6
  refine ⟨Q, hL, w, max J' 0, fun J J₀ δ c₂ hJ d1 d2 => ?_⟩
  obtain ⟨lam₁, L⟩ := L J J₀ δ c₂ ((le_max_left _ _).trans hJ) d1 d2
  refine ⟨max lam₁ (max 3 (w + 6).toNat), fun lam hl => ?_⟩
  obtain ⟨ps, pc, N₁, up, p1, p2, p3, p4, hup, L⟩ := L lam ((le_max_left _ _).trans hl)
  have l3 : 3 ≤ lam := (le_max_left _ _).trans ((le_max_right _ _).trans hl)
  have wl : w + 6 ≤ lam := by have := (le_max_right 3 (w + 6).toNat).trans ((le_max_right _ _).trans hl); omega
  refine ⟨ps, pc, max N₁ (farL lam), p1, p2, p3, p4, fun p hp => ?_⟩
  obtain ⟨x, I, m, z, pick, k, Kp, Z, pk, runs, close, fit⟩ := L p ((le_max_left _ _).trans hp)
  have hn := (le_max_right _ _).trans hp
  have j0 : (0 : ℝ) ≤ J := (le_max_right _ _).trans hJ
  have Rm : Room (cstL ℓ J J₀ δ c₂ lam ps pc (dep p)) (14 * (ℓ.eta : ℝ)) (wideL lam) := room_cst e1 j0 hn
  obtain ⟨r1, r2, r3, r4⟩ := relations e1 lam
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := consts e1 e6' hn k.w0 wl
  obtain ⟨s, s1, s2, s3, s4, s5⟩ := start_I (ℓ := ℓ) (J := J) (K₃ := J₀) (δ := δ) (c₂ := c₂) (ps := ps) (pc := pc) (I := I) e1 e6' hn k wl
  have hT := turned_f P' Rm rfl le_rfl (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀) r1 r2 (Fin 7)
  exact ⟨x, I, m, z, ⟨fun s t a b c d e f g => Kp.ahead s t a b (fun p => (c.2.2 p).1) d e f g, fun s t l l' N i a b c d e f g h j => Kp.loss s t l l' N i a b (fun p => (c.2.2 p).1) d e f g h j⟩, runs, turn_I Rm a1 a2 a3 Kp Z hT, last_I Rm P' rfl le_rfl k le_rfl a5 a6 a7 Kp Z,
    begin_I P' Rm rfl le_rfl le_rfl l3 (by change (lam : ℝ) ≤ lam + 14; linarith) (r3.trans hn) p1 p2 k a4 Kp hup Z, fail_I k a4 pk Z, close, Z.osc, Z.shut, s, s1, s2, s3, s4, fit s s1 s2 s3 s4 s5⟩

/-- **the assembled theorem, moves in the form "there is"** -/
theorem plain_half_E (v : Seven) {P : Type*} {dep : P → ℝ} {val : P → Set ℝ} {h a₀ : ℝ} (h0 : 0 ≤ h) (ha : 0 < a₀) (lo : ∀ p, ∀ a ∈ val p, a₀ ≤ a) (small : ∀ p, ∀ a ∈ val p, ∀ b ∈ val p, |a - b| ≤ h)
    (tA : KagomeFront.BeginningsK) (tB : Gen.BeginningsK Gen.lineB) (tC : Gen.BeginningsK Gen.lineC) (A : v.A → LeftE Gen.lA dep val h) (B : v.B → LeftE Gen.lineB dep val h) (C : v.C → LeftE Gen.lineC dep val h)
    (need : v.A ∨ v.B ∨ v.C) : LogRatios dep val :=
  plain_half v h0 ha lo small tA tB tC (fun n => fills_of_E Gen.fulllA Gen.upperlA aboveA numA (by rw [numerals.2.2.1]; norm_num) (Gen.beginningsK_lA.2 tA) (A n)) (fun n => fills_of_E Gen.fullB Gen.upperB aboveB numB (by rw [numerals.2.2.2.1]; norm_num) tB (B n))
    (fun n => fills_of_E Gen.fullC Gen.upperC aboveC numC (by rw [numerals.2.2.2.2]; norm_num) tC (C n)) need

end KagomeFront

#print axioms KagomeFront.leftE_of_T
#print axioms KagomeFront.plain_half_E
