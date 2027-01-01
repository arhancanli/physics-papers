/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RaiseAll

/-! # An example: a state in which the final direction is raised

`exBoard`: `K'` has `x_j = j / 2`; from `A = (p, -2p)` the chain goes 32 edges to the right and `q` edges up, the plan goes `M` edges to the right.  The last corner is the front, so the raise takes the way out.
`ex_state`: with `n = 2^28`, `p = 2^24`, `q = 3 * 2^23` there is a state of the law with this board that satisfies ALL premises of `raise_small`.  `raiseTo_ex`: so `RaiseTo` is met: the field `turn` is not empty at the raise to 1. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

theorem exBoard (p q M : ℕ) (hq : 8 ≤ q) (hM : 8 ≤ M) : ∃ B : Board, B.g = 0 ∧ B.n = 33 + q + M ∧ B.a = 1 ∧ B.o = 33 + q ∧
    (∀ i : ℕ, (i ≤ 33 ∧ (B.Γ.p i).1 = (p : ℤ) - 1 + i ∧ (B.Γ.p i).2 = -2 * (p : ℤ)) ∨ (33 < i ∧ i ≤ 33 + q ∧ (B.Γ.p i).1 = (p : ℤ) + 32 ∧ (B.Γ.p i).2 = -2 * (p : ℤ) + ((i : ℤ) - 33)) ∨
      (33 + q < i ∧ (B.Γ.p i).1 = (p : ℤ) + 32 + ((i : ℤ) - (33 + q)) ∧ (B.Γ.p i).2 = -2 * (p : ℤ) + q)) ∧
    (∀ i : ℕ, (i < 33 ∧ B.Γ.D i = 0) ∨ (33 ≤ i ∧ i < 33 + q ∧ B.Γ.D i = 1) ∨ (33 + q ≤ i ∧ B.Γ.D i = 0)) ∧ B.Fine := by
  obtain ⟨P, L⟩ : ∃ P : ℕ → ℤ × ℤ, ∀ i : ℕ, (i ≤ 33 ∧ (P i).1 = (p : ℤ) - 1 + i ∧ (P i).2 = -2 * (p : ℤ)) ∨ (33 < i ∧ i ≤ 33 + q ∧ (P i).1 = (p : ℤ) + 32 ∧ (P i).2 = -2 * (p : ℤ) + ((i : ℤ) - 33)) ∨
      (33 + q < i ∧ (P i).1 = (p : ℤ) + 32 + ((i : ℤ) - (33 + q)) ∧ (P i).2 = -2 * (p : ℤ) + q) := by
    refine ⟨fun i => if i ≤ 33 then ((p : ℤ) - 1 + i, -2 * (p : ℤ)) else if i ≤ 33 + q then ((p : ℤ) + 32, -2 * (p : ℤ) + ((i : ℤ) - 33)) else ((p : ℤ) + 32 + ((i : ℤ) - (33 + q)), -2 * (p : ℤ) + q), fun i => ?_⟩
    by_cases h1 : i ≤ 33
    · left; beta_reduce; rw [if_pos h1]; exact ⟨h1, rfl, rfl⟩
    · by_cases h2 : i ≤ 33 + q
      · right; left; beta_reduce; rw [if_neg h1, if_pos h2]; exact ⟨by omega, h2, rfl, rfl⟩
      · right; right; beta_reduce; rw [if_neg h1, if_neg h2]; exact ⟨by omega, rfl, rfl⟩
  obtain ⟨D, DL⟩ : ∃ D : ℕ → ℤ, ∀ i : ℕ, (i < 33 ∧ D i = 0) ∨ (33 ≤ i ∧ i < 33 + q ∧ D i = 1) ∨ (33 + q ≤ i ∧ D i = 0) := by
    refine ⟨fun i => if 33 ≤ i ∧ i < 33 + q then 1 else 0, fun i => ?_⟩
    by_cases h : 33 ≤ i ∧ i < 33 + q
    · right; left; exact ⟨h.1, h.2, if_pos h⟩
    · rcases Nat.lt_or_ge i 33 with r | r
      · exact Or.inl ⟨r, if_neg h⟩
      · exact Or.inr (Or.inr ⟨by omega, if_neg h⟩)
  -- a node plus a unit vector
  have V : ∀ (v : ℤ × ℤ) (i : ℕ), (D i = 0 → (v + u (D i)).1 = v.1 + 1 ∧ (v + u (D i)).2 = v.2) ∧ (D i = 1 → (v + u (D i)).1 = v.1 ∧ (v + u (D i)).2 = v.2 + 1) := fun v i =>
    ⟨fun h => by rw [h, uZero, Prod.fst_add, Prod.snd_add]; exact ⟨rfl, add_zero _⟩, fun h => by rw [h, uOne, Prod.fst_add, Prod.snd_add]; exact ⟨add_zero _, rfl⟩⟩
  have step : ∀ i, i < 33 + q + M → P (i + 1) = P i + u (D i) := fun i _ => by
    obtain ⟨v0, v1⟩ := V (P i) i
    have l1 := L i; have l2 := L (i + 1); have d := DL i
    push_cast at l2
    apply Prod.ext
    · rcases d with d | d | d
      · have := (v0 d.2).1; omega
      · have := (v1 d.2.2).1; omega
      · have := (v0 d.2).1; omega
    · rcases d with d | d | d
      · have := (v0 d.2).2; omega
      · have := (v1 d.2.2).2; omega
      · have := (v0 d.2).2; omega
  have simple : ∀ i j, i < j → j ≤ 33 + q + M → P i ≠ P j := fun i j h _ e => by
    have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
    have l1 := L i; have l2 := L j; omega
  have turn : ∀ i, i + 1 < 33 + q + M → -2 ≤ D (i + 1) - D i ∧ D (i + 1) - D i ≤ 2 := fun i _ => by have a := DL i; have b := DL (i + 1); omega
  let W : Walk (33 + q + M) := ⟨P, D, step, simple, turn⟩
  have A0 : ∀ v : ℤ × ℤ, advance 0 v = v.1 := fun v => (adv_xy v).1
  have fin' : ∀ k, (D k = 0 → (W.fin k).1 = (P (k + 1)).1 + 1 ∧ (W.fin k).2 = (P (k + 1)).2) ∧ (D k = 1 → (W.fin k).1 = (P (k + 1)).1 ∧ (W.fin k).2 = (P (k + 1)).2 + 1) := fun k => V (P (k + 1)) k
  refine ⟨⟨0, 33 + q + M, 1, 33 + q, W, le_rfl, by omega, by omega, fun k h _ => ?_, fun k hk => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩, rfl, rfl, rfl, rfl, L, DL, ?_⟩
  · change D (k + 1) = D k ∨ D (k + 1) = D k - 1
    have a := DL k; have b := DL (k + 1); omega
  · change D k = 0; have a := DL k; omega
  · change advance 0 (P i) < advance 0 (P (33 + q + M))
    rw [A0, A0]; have l1 := L i; have l2 := L (33 + q + M); push_cast at l2; omega
  · change advance 0 (P 0) ≤ advance 0 (P i)
    rw [A0, A0]; have l1 := L i; have l2 := L 0; omega
  · change advance 0 (P i) ≤ advance 0 (P 1)
    rw [A0, A0]; have l1 := L i; have l2 := L 1; omega
  · refine ⟨by change 1 < 33 + q; omega, fun i i1 i2 => ?_, fun i hi => ?_, fun k k1 k2 => ?_, fun k k1 k2 e => ?_, fun k k1 k2 tu i hi e => ?_, fun k k' k1 k2 k3 tu tu' e => ?_⟩
    · change 1 ≤ i at i1
      change advance 0 (P 0) + 1 ≤ advance 0 (P i)
      rw [A0, A0]; have l1 := L i; have l2 := L 0; omega
    · change i < 33 + q at hi
      change advance 0 (P i) + 8 ≤ advance 0 (P (33 + q + M))
      rw [A0, A0]; have l1 := L i; have l2 := L (33 + q + M); push_cast at l2; omega
    · change D (k + 1) = D k ∨ D (k + 1) = D k - 1 ∨ D (k + 1) = D k + 1 ∨ D (k + 1) = D k + 2
      have a := DL k; have b := DL (k + 1); omega
    · change D (k + 1) = D k - 1 at e
      change D (k + 2) ≠ D (k + 1) - 1
      have a := DL k; have b := DL (k + 1); have d := DL (k + 2); omega
    · change D (k + 1) ≠ D k at tu
      change P i = W.fin k at e
      obtain ⟨f0, f1⟩ := fin' k
      rw [← e] at f0 f1
      have a := DL k; have b := DL (k + 1); have l1 := L i; have l2 := L (k + 1)
      push_cast at l2
      rcases a with a | a | a
      · have := f0 a.2; omega
      · have := f1 a.2.2; omega
      · omega
    · change D (k + 1) ≠ D k at tu; change D (k' + 1) ≠ D k' at tu'
      change W.fin k = W.fin k' at e
      have a := DL k; have b := DL (k + 1); have a' := DL k'; have b' := DL (k' + 1)
      have l1 := L (k + 1); have l2 := L (k' + 1)
      push_cast at l1 l2
      have r1 := (fin' k).1 (by omega)
      have r2 := (fin' k').2 (by omega)
      rw [e] at r1; omega

/-- the numbers: `n = 2^28`, `J = 0`, costs of line A -/
noncomputable def exC : Params := ⟨1, 0, 1, 616177, 16 * 616177, 0, 0, 0, 0, 0, 0, 14 * 616177 + 16, 0, 268435456⟩
/-- the line `K'` -/
def exX (j : ℕ) : ℤ := (j : ℤ) / 2

theorem exX_line : KLine exX 1 := ⟨by decide, fun j => by unfold exX; push_cast; omega, fun j => by unfold exX; omega⟩
theorem exRoom : Room exC (14 * 616177) 14 := by constructor <;> norm_num [exC]

theorem adv_within {C : ℤ} {v : ℤ × ℤ} (h1 : -C ≤ v.1 ∧ v.1 ≤ C) (h2 : -C ≤ v.2 ∧ v.2 ≤ C) (h3 : -C ≤ v.1 + v.2 ∧ v.1 + v.2 ≤ C) (j : ℤ) : -C ≤ advance j v ∧ advance j v ≤ C := by
  unfold advance adv; split_ifs <;> omega

theorem ex_state : ∃ s : State exC (14 * 616177) 14 (lawI exC (14 * 616177) 14 (lawF costA exC.n) exX 0 (InvW exX exC.n)), s.ph = 0 ∧ ¬ s.start ∧ s.turn ∧ (ruleOf (Coins.still _)).safe exC s ∧ Round s ∧ (ruleOf (Coins.still _)).Sector exC s ∧ Due s ∧ s.B.LastCorner := by
  have cn : exC.n = 268435456 := rfl
  have cη : exC.η = 616177 := rfl
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = 16777216 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 25165824 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 268435456 := ⟨_, rfl⟩
  obtain ⟨B, g, bn, ba, bo, L, DL, F⟩ := exBoard p q M (by omega) (by omega)
  obtain ⟨T, N, K'⟩ := B.kind_ex
  have A0 : ∀ v : ℤ × ℤ, advance 0 v = v.1 := fun v => (adv_xy v).1
  have Am : ∀ v : ℤ × ℤ, advance (0 - 1) v = -v.2 := fun v => by unfold advance adv; norm_num
  have sm : ([M] : List ℕ).sum = M := by simp
  have le' := fareA.le [M] T N K'.small.1 K'.small.2
  have ge' := fareA.ge [M] T N K'.small.1 (fun q h => by simp at h)
  rw [sm] at le' ge'
  rw [show ([M] : List ℕ).length = 1 from rfl] at le'
  obtain ⟨v, hv⟩ : ∃ v : ℕ, costA [M] T N = v := ⟨_, rfl⟩
  rw [hv] at le' ge'
  have le2 : (v : ℝ) ≤ 616177 * M + 6 * 616177 * 1 := by exact_mod_cast le'
  have ge2 : (616177 : ℝ) * M ≤ v + 14 * 616177 := by exact_mod_cast ge'
  have nO : (B.n : ℝ) - B.o = M := by rw [bn, bo]; push_cast; ring
  have rays : B.Rays [M] := by
    refine ⟨by rw [dirs_sum, sm]; omega, fun t ht => ?_⟩
    have e : (dirs 0 [M]).getD t 0 = 0 := by simp [dirs, List.getD_eq_getElem?_getD, show t < M by omega]
    rw [e]
    have a := DL (B.o + t); have b := DL B.o; omega
  have box : ∀ i, i ≤ B.o → ∀ j, -33554432 ≤ advance j (B.Γ.p i) ∧ advance j (B.Γ.p i) ≤ 33554432 := fun i hi j => by
    have l := L i
    exact adv_within (by omega) (by omega) (by omega) j
  have boxR : ∀ i, i ≤ B.o → ∀ j, |av j (B.Γ.p i)| ≤ 33554432 := fun i hi j => by
    obtain ⟨a, b⟩ := box i hi j
    unfold av; rw [abs_le]; constructor
    · exact_mod_cast a
    · exact_mod_cast b
  have pa : B.Γ.p B.a = ((p : ℤ), -(p : ℤ) - p) := by
    have l := L 1
    rw [ba]; exact Prod.ext (by (try dsimp only); omega) (by (try dsimp only); omega)
  have D1 : B.Γ.D (B.o - 1) = 1 := by have a := DL (B.o - 1); omega
  have D0 : B.Γ.D B.o = 0 := by have a := DL B.o; omega
  let low : State exC (14 * 616177) 14 (lawF costA exC.n) :=
    { ph := 0, clock := 1, start := False, late := True, turn := True, V := (v : ℝ), B := B, tag := fun _ => 0, mark := ()
      dir_eq := by rw [g, if_pos (by norm_num)]; rfl
      below := fun _ => ⟨p, p, pa, fun _ => by rw [sub_self, abs_zero]; norm_num [exC]⟩
      above := fun h => absurd h (by norm_num)
      cost_ge := fun _ _ => by rw [nO, cη]; linarith
      cost_last := fun _ _ _ => by rw [nO, cη]; linarith
      late_of := fun _ _ _ => trivial
      turn_late := id
      tag_le := fun _ _ _ => le_rfl
      tag_mono := fun _ _ _ _ _ => le_rfl
      legal := ⟨fun _ j => by have := boxR B.a (by omega) j; rw [cn]; linarith, fun _ _ => ⟨fun i _ _ => by have a := DL i; left; push_cast; omega,
        ⟨fun _ i hi => by have a := DL i; omega, fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩,
        ⟨fun i _ i2 j => by have := boxR i i2.le j; rw [cn]; linarith, fun j => by have := boxR B.o le_rfl j; rw [cn]; linarith⟩,
        ⟨fun _ => ⟨trivial, by norm_num, Or.inr (Or.inl (by rw [D1, g]; norm_num))⟩, fun _ => trivial⟩,
        [M], T, N, ⟨F, rays, fun x hx => by
          have : x = M := by simpa using hx
          omega, fun x hx => by simp at hx, K', fun _ h => absurd rfl h⟩, by rw [hv]⟩⟩
      fresh := fun _ _ h => absurd h one_ne_zero }
  have foot : B.Γ.p B.a = kn exX (2 * p) := by
    rw [pa]; unfold kn exX
    exact Prod.ext (by (try dsimp only); push_cast; omega) (by (try dsimp only); push_cast; omega)
  let mk : Mem exC (14 * 616177) 14 (lawF costA exC.n) := ⟨low, ⟨0, fun _ => B.Γ.p B.a, fun _ => 0⟩, ∅⟩
  have en : (B.Γ.p B.n).1 = (p : ℤ) + 32 + M := by have l := L B.n; omega
  have lgK : (lawK exC (14 * 616177) 14 (lawF costA exC.n) exX 0).legal low.ph low.clock low.start True True low.V low.B low.tag mk := by
    refine ⟨fun _ => ⟨rfl, rfl, Iff.rfl, rfl, rfl, rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩, fun h => False.elim h, fun _ _ => ⟨⟨⟨2 * p, by omega, foot⟩, rfl, rfl, Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero i), fun i _ => ⟨Nat.zero_le _, fun _ => ?_, fun h => absurd h (by change ¬ 6 ≤ 0; norm_num)⟩, fun i _ j => ?_⟩, fun i _ i2 j => ?_⟩,
      fun _ _ => ?_, fun _ h => absurd h (by change ¬ (0 : ℕ) = 5; norm_num), fun _ h => absurd h (by change ¬ (0 : ℕ) = 6; norm_num), fun h => absurd h (by change ¬ (0 : ℕ) = 7; norm_num)⟩
    · change 1 ≤ advance (((0 : ℕ) : ℤ) - 1) (B.Γ.p B.a) ∧ 1 ≤ advance ((0 : ℕ) : ℤ) (B.Γ.p B.a)
      rw [pa, Nat.cast_zero, Am, A0]; (try dsimp only); omega
    · change av j (B.Γ.p B.a) ≤ exC.n
      have := (abs_le.1 (boxR B.a (by omega) j)).2; rw [cn]; linarith
    · change av j (B.Γ.p i) ≤ exC.n
      have := (abs_le.1 (boxR i i2 j)).2; rw [cn]; linarith
    · change exC.n ≤ av B.g (B.Γ.p B.n)
      rw [g, cn]; unfold av; rw [A0, en]; push_cast; rw [hM]; push_cast
      have : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      linarith
  have inv : InvW exX exC.n 0 mk.past B ∅ := by
    refine ⟨?_, fun _ => rfl, ?_, fun h => absurd h (by norm_num), fun _ y h => absurd h (Set.notMem_empty y), fun h => absurd h (by norm_num), fun h => absurd h (by norm_num), fun h => absurd h (by norm_num), fun h => absurd h (by norm_num), fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩
    · unfold Board.Low; have a := DL B.a; omega
    · rintro - v (⟨k, k1, k2, rfl⟩ | ⟨k, k1, k2, ne, rfl⟩)
      · intro j e
        have l := L k; unfold exX; omega
      · intro j e
        have a := DL k; have b := DL (k + 1); have l := L (k + 1)
        push_cast at l
        change (B.Γ.p (k + 1) + u (B.Γ.D k)).2 = _ at e
        change _ < (B.Γ.p (k + 1) + u (B.Γ.D k)).1
        unfold exX
        rcases a with a | a | a
        · rw [a.2, uZero, Prod.snd_add] at e; rw [a.2, uZero, Prod.fst_add]; (try dsimp only at e ⊢); omega
        · rw [a.2.2, uOne, Prod.snd_add] at e; rw [a.2.2, uOne, Prod.fst_add]; (try dsimp only at e ⊢); omega
        · omega
  let sK := State.over (Λ' := lawK exC (14 * 616177) 14 (lawF costA exC.n) exX 0) low True True (fun _ => trivial) id mk lgK
  let s := sK.toI (x := exX) (W := 0) (I := InvW exX exC.n) (fun h => False.elim h) (fun _ _ => inv) (by change ¬ (0 : ℕ) = 7; norm_num)
  have rr : B.rr = M := by
    obtain ⟨i, i1, i2, i3⟩ := B.top_at
    have t := B.le_top (i := B.o) (by omega) le_rfl
    have e : B.rr = advance B.g (B.Γ.p B.n) - B.top := rfl
    rw [g, A0] at i3 t; rw [g, A0] at e
    have l := L i; have l' := L B.o; omega
  have X : (v : ℝ) - 616177 * ((B.rr : ℤ) : ℝ) ≤ 6 * 616177 := by rw [rr]; push_cast; linarith
  have fr : (B.Γ.p B.o).1 = 16777248 ∧ (B.Γ.p B.o).2 = -8388608 := by have l := L B.o; omega
  have av0 : av 0 (B.Γ.p B.o) = 16777248 := by unfold av; rw [A0, fr.1]; norm_num
  have avm : av (0 - 1) (B.Γ.p B.o) = 8388608 := by unfold av; rw [Am, fr.2]; norm_num
  have ds : (ruleOf (Coins.still _)).dir s = 0 := by rw [dir_g]; exact g
  refine ⟨s, rfl, fun h => h, trivial, ⟨?_, fun j => ?_, fun _ => ?_⟩, fun i i1 i2 _ => ?_, fun _ => ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · unfold Rule.X Rule.depth
    rw [ds]
    change (v : ℝ) - exC.η * ((B.rr : ℤ) : ℝ) + exC.J + exC.K₁ + exC.K₃ < exC.η * (av 0 (B.Γ.p B.n) - ((B.rr : ℤ) : ℝ) - av 0 (B.Γ.p B.a))
    have e1 : av 0 (B.Γ.p B.n) = p + 32 + M := by unfold av; rw [A0, en]; first | (push_cast; ring) | push_cast
    have e2 : av 0 (B.Γ.p B.a) = p := by unfold av; rw [A0, pa]; first | (push_cast; ring) | push_cast | simp
    rw [e1, e2, cη, show exC.J = 0 from rfl, show exC.K₁ = 16 * 616177 from rfl, show exC.K₃ = 0 from rfl, show ((B.rr : ℤ) : ℝ) = M by rw [rr]; exact Int.cast_natCast M]
    rw [rr] at X; push_cast at X
    linarith
  · change |av j (B.Γ.p B.o)| ≤ exC.n / 2
    have := boxR B.o le_rfl j; rw [cn]; linarith
  · change (9 : ℝ) ≤ ((B.rr : ℤ) : ℝ)
    rw [rr]; push_cast; rw [hM]; norm_num
  · change exC.n / 1048576 ≤ av (((0 : ℕ) : ℤ) - 1) (B.Γ.p i) ∧ exC.n / 1048576 ≤ av ((0 : ℕ) : ℤ) (B.Γ.p i)
    change B.a ≤ i at i1; change i ≤ B.o at i2
    have l := L i
    rw [Nat.cast_zero, cn]; unfold av; rw [Am, A0]
    constructor
    · have : (256 : ℤ) ≤ -(B.Γ.p i).2 := by omega
      have : ((256 : ℤ) : ℝ) ≤ ((-(B.Γ.p i).2 : ℤ) : ℝ) := Int.cast_le.2 this
      push_cast at this ⊢; linarith
    · have : (256 : ℤ) ≤ (B.Γ.p i).1 := by omega
      have : ((256 : ℤ) : ℝ) ≤ (((B.Γ.p i).1 : ℤ) : ℝ) := Int.cast_le.2 this
      push_cast at this ⊢; linarith
  · rw [ds]
    change exC.n / 524288 ≤ av (0 - 1) (B.Γ.p B.o) ∧ exC.n / 524288 ≤ av 0 (B.Γ.p B.o)
    rw [av0, avm, cn]; norm_num
  · change (v : ℝ) - exC.η * ((B.rr : ℤ) : ℝ) ≤ exC.η * exC.n / 2097152
    rw [cη, cn]; linarith
  · change 2 * av (B.g - 1) (B.Γ.p B.o) ≤ av B.g (B.Γ.p B.o) + exC.n / 131072
    rw [g, av0, avm, cn]; norm_num
  · change av (B.g - 1) (B.Γ.p B.o) + exC.n / 4194304 ≤ av B.g (B.Γ.p B.o)
    rw [g, av0, avm, cn]; norm_num
  · change B.Γ.D B.o = B.g ∧ _
    exact ⟨by rw [D0, g], Or.inl (by change B.Γ.D (B.o - 1) = B.g + 1; rw [D1, g]; norm_num)⟩

/-- **`RaiseTo` is met** by a state of the law, for every size `R` of the region and every length of `K'`; the raise takes the way out. -/
theorem raiseTo_ex (R : ℤ) (N' : ℕ) : ∃ (s : State exC (14 * 616177) 14 (lawI exC (14 * 616177) 14 (lawF costA exC.n) exX 0 (InvW exX exC.n))) (t : State exC (14 * 616177) 14 (lawK exC (14 * 616177) 14 (lawF costA exC.n) exX 0)),
    s.ph = 0 ∧ s.B.LastCorner ∧ RaiseTo R (kSteps exX N') s t := by
  obtain ⟨s, p0, ns, tu, sf, Rd, S, d, lc⟩ := ex_state
  obtain ⟨t, ht⟩ := raise_small (R := R) (N' := N') fareA exRoom (by norm_num [exC]) (by norm_num) (by norm_num [exC]) (by norm_num [exC]) (by norm_num [exC]) exX_line (by norm_num [exC]) (by norm_num [exC]) (by norm_num [exC]) (Coins.still _) s (by omega) (by omega) ns tu sf Rd S d
  exact ⟨s, t, p0, lc, ht⟩

end KagomeFront

#print axioms KagomeFront.ex_state
#print axioms KagomeFront.raiseTo_ex
