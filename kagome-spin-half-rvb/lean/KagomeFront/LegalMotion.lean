/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LegalStart
import KagomeFront.ReduceTurn

/-! # Motions of the lattice

`Motion φ δ`: `φ` is a motion of the lattice that turns the direction `e` into `e + δ`.  `Lost.carry`, `Done1.carry`: the hypotheses and the result of the procedure of Lemma 7.4 do not change under a motion.
With them `Setting.done`, which speaks about the frame of the pictures (`Board.turned`), is used on the board itself. -/

namespace KagomeFront

open Cost

/-- a motion of the lattice; directions are turned by `δ` -/
structure Motion (φ : ℤ × ℤ → ℤ × ℤ) (δ : ℤ) : Prop where
  step : ∀ q e, φ (q + u e) = φ q + u (e + δ)
  inj : ∀ p q, φ p = φ q → p = q
  onto : ∀ q, ∃ p, φ p = q
  adv : ∀ g p q, advance (g + δ) (φ p) - advance (g + δ) (φ q) = advance g p - advance g q

theorem turnV_back (D : ℤ) (v : ℤ × ℤ) : turnV (-D) (turnV D v) = v := by
  have h0 := turnV_adv 0 D v
  have h2 := turnV_adv 2 D v
  refine Prod.ext ?_ ?_
  · change advance (-D) (turnV D v) = v.1
    rw [show -D = 0 - D by ring, h0]; simp [advance, adv]
  · change advance (-D + 2) (turnV D v) = v.2
    rw [show -D + 2 = 2 - D by ring, h2]; simp [advance, adv]

theorem turnV_back' (D : ℤ) (v : ℤ × ℤ) : turnV D (turnV (-D) v) = v := by
  have := turnV_back (-D) v
  rwa [neg_neg] at this

theorem motion (D : ℤ) (c c' : ℤ × ℤ) : Motion (fun q => turnV D (q - c) + c') (-D) where
  step q e := by
    change turnV D (q + u e - c) + c' = turnV D (q - c) + c' + u (e + -D)
    rw [show e + -D = e - D by ring, ← turnV_u, show q + u e - c = q - c + u e by abel, turnV_add]; abel
  inj p q h := sub_left_inj.1 (turnV_inj (add_right_cancel h))
  onto q := ⟨turnV (-D) (q - c') + c, by
    change turnV D (turnV (-D) (q - c') + c - c) + c' = q
    rw [add_sub_cancel_right, turnV_back', sub_add_cancel]⟩
  adv g p q := by
    change advance (g + -D) (turnV D (p - c) + c') - advance (g + -D) (turnV D (q - c) + c') = _
    rw [show g + -D = g - D by ring, advance_add, advance_add, turnV_adv, turnV_adv]
    have h1 := advance_add g (p - c) c
    have h2 := advance_add g (q - c) c
    rw [sub_add_cancel] at h1 h2
    omega

variable {φ : ℤ × ℤ → ℤ × ℤ} {δ : ℤ}

/-- the moved path -/
def Walk.carry {n : ℕ} (P : Walk n) (M : Motion φ δ) : Walk n where
  p i := φ (P.p i)
  D i := P.D i + δ
  step i h := by
    change φ (P.p (i + 1)) = φ (P.p i) + u (P.D i + δ)
    rw [P.step i h, M.step]
  simple i j h1 h2 h := P.simple i j h1 h2 (M.inj _ _ h)
  turn i h := by
    have := P.turn i h
    change -2 ≤ P.D (i + 1) + δ - (P.D i + δ) ∧ P.D (i + 1) + δ - (P.D i + δ) ≤ 2
    omega

/-- `P'` is the path `P` moved -/
structure Carried (φ : ℤ × ℤ → ℤ × ℤ) (δ : ℤ) {n : ℕ} (P P' : Walk n) : Prop where
  p : ∀ i, P'.p i = φ (P.p i)
  D : ∀ i, P'.D i = P.D i + δ

variable {n m a o σ y c : ℕ} {g : ℤ} {P P' : Walk n} {w w' : Walk m} {Dead Dead' : ℤ × ℤ → Prop} {wt : List ℕ}

theorem Carried.fin (H : Carried φ δ P P') (M : Motion φ δ) (k : ℕ) : P'.fin k = φ (P.fin k) := by unfold Walk.fin; rw [H.p, H.D, M.step]

theorem Lost.carry (L : Lost P g a o Dead) (M : Motion φ δ) (H : Carried φ δ P P') (hD : ∀ q, Dead' (φ q) ↔ Dead q) : Lost P' (g + δ) a o Dead' where
  a_pos := L.a_pos
  a_lt := L.a_lt
  o_lt := L.o_lt
  base i hi := by have h1 := M.adv g (P.p 0) (P.p i); have h2 := L.base i hi; rw [H.p 0, H.p i]; omega
  target i hi := by have h1 := M.adv g (P.p i) (P.p n); have h2 := L.target i hi; rw [H.p i, H.p n]; omega
  slit i hi := by have h1 := M.adv g (P.p i) (P.p a); have h2 := L.slit i hi; rw [H.p i, H.p a]; omega
  far i hi := by have h1 := M.adv g (P.p i) (P.p n); have h2 := L.far i hi; rw [H.p i, H.p n]; omega
  deep i h h' := by have h1 := M.adv g (P.p 0) (P.p i); have h2 := L.deep i h h'; rw [H.p 0, H.p i]; omega
  lastP := by rw [H.D, L.lastP]
  turns k h1 h2 := by have h3 := L.turns k h1 h2; rw [H.D (k + 1), H.D k]; omega
  ends_ k h1 h2 h3 i hi h := L.ends_ k h1 h2 (fun e => h3 (by rw [H.D (k + 1), H.D k, e])) i hi (M.inj _ _ ((H.p i).symm.trans (h.trans (H.fin M k))))
  ends_ne k k' h1 h2 h3 h4 h5 h := L.ends_ne k k' h1 h2 h3 (fun e => h4 (by rw [H.D (k + 1), H.D k, e])) (fun e => h5 (by rw [H.D (k' + 1), H.D k', e]))
    (M.inj _ _ ((H.fin M k).symm.trans (h.trans (H.fin M k'))))
  two k h1 h2 h3 h := L.two k h1 h2 (by rw [H.D (k + 1), H.D k] at h3; omega) (by rw [H.D (k + 2), H.D (k + 1)] at h; omega)
  low q hq := by obtain ⟨r, rfl⟩ := M.onto q; have h1 := L.low r ((hD r).1 hq); have h2 := M.adv g (P.p 0) r; rw [H.p 0]; omega
  high q hq := by obtain ⟨r, rfl⟩ := M.onto q; have h1 := L.high r ((hD r).1 hq); have h2 := M.adv g r (P.p n); rw [H.p n]; omega
  one := by rw [H.p, H.D, ← M.step]; exact (hD _).2 L.one
  left_ := by rw [H.p, H.D, show P.D o + δ + 1 = P.D o + 1 + δ by ring, ← M.step]; exact (hD _).2 L.left_

theorem Strokes.carry (H : Carried φ δ w w') : ∀ {l : List ℕ} {s : ℕ} {d : ℤ}, Strokes w s d l → Strokes w' s (d + δ) l
  | [], _, _, A => A
  | _ :: _, _, d, A => ⟨A.1, fun r r1 r2 => by rw [H.D, A.2.1 r r1 r2], by have := Strokes.carry H A.2.2; rwa [show d - 1 + δ = d + δ - 1 by ring] at this⟩

theorem Reach.uncarry (M : Motion φ δ) (H : Carried φ δ P P') (hD : ∀ q, Dead' (φ q) ↔ Dead q) {q' : ℤ × ℤ} (h : Reach P' o Dead' q') : ∃ q, φ q = q' ∧ Reach P o Dead q := by
  induction h with
  | first e h =>
    have e1 : P'.p o + u e = φ (P.p o + u (e - δ)) := by rw [M.step, H.p, sub_add_cancel]
    exact ⟨_, e1.symm, Reach.first _ ((hD _).1 (by rw [← e1]; exact h))⟩
  | next q e h1 h2 h3 ih =>
    obtain ⟨r, rfl, hr⟩ := ih
    have e1 : φ r + u e = φ (r + u (e - δ)) := by rw [M.step, sub_add_cancel]
    exact ⟨_, e1.symm, Reach.next r _ hr (fun i hi h => h2 i hi (by rw [H.p, h])) ((hD _).1 (by rw [← e1]; exact h3))⟩

theorem Full.carry (F : Full P g a o Dead σ w y) (M : Motion φ δ) (H : Carried φ δ P P') (K : Carried φ δ w w') (hD : ∀ q, Dead' (φ q) ↔ Dead q) : Full P' (g + δ) a o Dead' σ w' y where
  a_lt := F.a_lt
  y_le := F.y_le
  lt := F.lt
  same_p i hi := by rw [H.p, K.p, F.same_p i hi]
  same_D i hi := by rw [H.D, K.D, F.same_D i hi]
  left := by have := F.left; rw [H.D, K.D]; omega
  off i j h1 h2 h3 h := F.off i j h1 h2 h3 (M.inj _ _ ((H.p i).symm.trans (h.trans (K.p j))))
  right k h1 h2 := by have := F.right k h1 h2; rw [K.D (k + 1), K.D k]; omega
  last k hk := by rw [K.D, F.last k hk]
  high i hi := by have h1 := F.high i hi; have h2 := M.adv g (w.p i) (w.p m); rw [K.p i, K.p m]; omega
  goal := by have h1 := F.goal; have h2 := M.adv g (w.p m) (P.p n); rw [K.p m, H.p n]; omega
  short := by have h1 := F.short; have h2 := M.adv g (P.p a) (P.p n); rw [H.p a, H.p n]; omega
  side := by have h1 := F.side; have h2 := M.adv (g + 2) (P.p n) (w.p m); rw [K.p m, H.p n, show g + δ + 2 = g + 2 + δ by ring]; omega
  alive j h1 h2 h := by
    obtain ⟨q, h3, h4⟩ := h.uncarry M H hD
    rw [K.p] at h3
    rw [M.inj _ _ h3] at h4
    exact F.alive j h1 h2 h4
  rim h1 e h2 := by
    have e1 : P'.p o + u e = φ (P.p o + u (e - δ)) := by rw [M.step, H.p, sub_add_cancel]
    rw [e1] at h2 ⊢
    rcases F.rim h1 (e - δ) ((hD _).1 h2) with ⟨i, i1, i2⟩ | ⟨e', e2, e3, e4, e5⟩
    · exact Or.inl ⟨i, i1, by rw [H.p, i2]⟩
    · refine Or.inr ⟨e' + δ, ?_, by rw [H.D]; omega, by rw [H.D]; omega, by rw [K.D]; omega⟩
      have h3 := M.step 0 e'
      have h4 := M.step 0 (e - δ)
      rw [e2, h4, sub_add_cancel] at h3
      exact (add_left_cancel h3).symm
  stub k h1 h2 h3 j h4 h5 h := F.stub k h1 h2 (by rw [H.D k, H.D (k + 1)] at h3; omega) j h4 h5 (M.inj _ _ ((K.p j).symm.trans (h.trans (H.fin M k))))
  own h1 h2 j h3 h4 h := F.own (by rw [H.D, K.D] at h1; omega) (by rw [H.D y, H.D (y - 1)] at h2; omega) j h3 h4 (M.inj _ _ ((K.p j).symm.trans (h.trans (H.fin M _))))

theorem Clean.carry (C : Clean P a o w y) (M : Motion φ δ) (H : Carried φ δ P P') (K : Carried φ δ w w') : Clean P' a o w' y := fun t => by
  constructor
  · rintro ⟨h1, h2, k, k1, k2, k3, k4, k5⟩
    refine (C t).1 ⟨h1, h2, k, k1, k2, by rw [H.D (k + 1), H.D k] at k3; omega, M.inj _ _ ((K.p t).symm.trans (k4.trans (H.fin M k))), fun a1 a2 => ?_⟩
    have := k5 a1 a2
    rw [H.D, K.D] at this; omega
  · rintro ⟨h1, h2, h3, h4⟩
    have e1 : w'.p t + u (w'.D (t - 1)) = φ (w.p t + u (w.D (t - 1))) := by rw [M.step, K.p, K.D]
    refine (C t).2 ⟨h1, h2, by rw [K.D t, K.D (t - 1)] at h3; omega, ?_⟩
    rcases h4 with ⟨i, i1, i2⟩ | ⟨k, k1, k2, k3, k4⟩
    · exact Or.inl ⟨i, i1, M.inj _ _ ((H.p i).symm.trans (i2.trans e1))⟩
    · exact Or.inr ⟨k, k1, k2, by rw [H.D (k + 1), H.D k] at k3; omega, M.inj _ _ (e1.symm.trans (k4.trans (H.fin M k)))⟩

/-- **The result of the procedure under a motion.** -/
theorem Done1.carry (h : Done1 P g a o Dead σ wt c) (M : Motion φ δ) (H : Carried φ δ P P') (hD : ∀ q, Dead' (φ q) ↔ Dead q) : Done1 P' (g + δ) a o Dead' σ wt c := by
  obtain ⟨m, w, y, F, C, h⟩ := h
  have K : Carried φ δ w (w.carry M) := ⟨fun _ => rfl, fun _ => rfl⟩
  refine ⟨m, w.carry M, y, F.carry M H K hD, C.carry M H K, ?_⟩
  rcases h with ⟨h1, b, t, A, h2⟩ | ⟨h1, q, t, A, h2⟩
  · exact Or.inl ⟨by rw [H.D, K.D]; omega, b, t, by rw [K.D]; exact A.carry K, h2⟩
  · exact Or.inr ⟨by rw [H.D, K.D, h1], q, t, by rw [K.D]; exact A.carry K, h2⟩

end KagomeFront
