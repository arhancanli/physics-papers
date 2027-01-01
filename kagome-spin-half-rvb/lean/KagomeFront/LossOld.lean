/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LossBase

/-! # `Loss.beside`, part 1: both nodes of the common side are old -/

namespace KagomeFront

open Win Finset

variable {B t : Board} {i σ y : ℕ} {Dead : ℤ × ℤ → Prop}

namespace Loss

section
variable (L : Loss B t i σ y Dead)
include L

/-- the new node is not the outer neighbour of a left chord -/
theorem beside_pk {T T' : Tri} {s : Win.Step} (hT' : T' ∈ (B.bare i).win (B.stepAt i)) (cut : s ∉ (B.bare i).M) {k : ℕ} (yk : y < k) (kn : k ≤ t.n) (kn' : k < t.n) (hk : t.Γ.p k ∈ corners (co T)) (ne : co T ≠ co T')
    {m l : ℕ} {f' : ℤ} (am : B.a < m) (ml1 : m + 1 < l) (lo : l ≤ B.o + i / 3) (hl : B.Γ.p l = B.Γ.p m + u f') (hs : s ∈ fine (B.Γ.p m) (dir6 f')) (c1 : B.Γ.p m ∈ corners (co T)) (c2 : B.Γ.p l ∈ corners (co T)) (c3 : B.Γ.p m ∈ corners (co T'))
    (c4 : B.Γ.p l ∈ corners (co T')) (p2 : f' ≠ B.Γ.D m) (p3 : -2 ≤ f' - B.Γ.D (m - 1)) (p4 : f' - B.Γ.D (m - 1) ≤ 2) (p5 : f' < B.Γ.D m → 1 ≤ f' - B.Γ.D (l - 1) ∧ f' - B.Γ.D (l - 1) ≤ 5) (p6 : B.Γ.D m < f' → 1 ≤ B.Γ.D (l - 1) - f' ∧ B.Γ.D (l - 1) - f' ≤ 5)
    (p7 : -2 ≤ B.Γ.D l - f') (p8 : B.Γ.D l - f' ≤ 2)
    (q1 : B.Γ.D m < f') (q2 : t.Γ.p k = B.Γ.p m + u (f' + 1)) : False := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := L.nums
  have R := L.h.renew
  have i6 := L.i6
  have o2 := L.o2
  have aw := L.aw
  have goal := R.goal
  have nk := L.new yk kn
  have fm := (Board.front_near B.g hT' c3).1
  have fm' := (Board.front_near B.g hT' c3).2
  have tm := B.Γ.turn (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at tm
  have un : ∀ {m' : ℕ}, m' ≤ y → B.Γ.p m' = t.Γ.p m' := fun h => (R.p _ h).symm
  have ml : m < l := by omega
  have p6 := p6 q1
  refine L.pocket T' hT' m l f' (f' + 3) am ml1 lo hl q1 (by omega) (by rw [← q2]; exact nk) le_rfl (by omega) ?_
  rw [hl] at c2 c4
  have a : co T = tri (B.Γ.p m) (dir6 f') := by
    rcases tri_of' c1 c2 with q | q
    · exact q
    · exfalso
      rw [q, q2] at hk
      rcases tri_mem' hk with r | r | r
      · exact u_zero (add_eq_left.1 r)
      · have := same_dir r; omega
      · have := same_dir r; omega
  rcases tri_of' c3 c4 with q | q
  · exact absurd (a.trans q.symm) ne
  · have r := tri_turn2 (B.Γ.p m) (f' - 1)
    rw [sub_add_cancel, ← hl, show f' - 1 + 4 = f' + 3 by ring] at r
    rw [q, r]

theorem beside_old {T T' : Tri} {s : Win.Step} (hT' : T' ∈ (B.bare i).win (B.stepAt i)) (cut : s ∉ (B.bare i).M) {k : ℕ} (yk : y < k) (kn : k ≤ t.n) (kn' : k < t.n) (hk : t.Γ.p k ∈ corners (co T)) (ne : co T ≠ co T')
    {m l : ℕ} {f' : ℤ} (am : B.a < m) (ml1 : m + 1 < l) (lo : l ≤ B.o + i / 3) (hl : B.Γ.p l = B.Γ.p m + u f') (hs : s ∈ fine (B.Γ.p m) (dir6 f')) (c1 : B.Γ.p m ∈ corners (co T)) (c2 : B.Γ.p l ∈ corners (co T)) (c3 : B.Γ.p m ∈ corners (co T'))
    (c4 : B.Γ.p l ∈ corners (co T')) (p2 : f' ≠ B.Γ.D m) (p3 : -2 ≤ f' - B.Γ.D (m - 1)) (p4 : f' - B.Γ.D (m - 1) ≤ 2) (p5 : f' < B.Γ.D m → 1 ≤ f' - B.Γ.D (l - 1) ∧ f' - B.Γ.D (l - 1) ≤ 5) (p6 : B.Γ.D m < f' → 1 ≤ B.Γ.D (l - 1) - f' ∧ B.Γ.D (l - 1) - f' ≤ 5)
    (p7 : -2 ≤ B.Γ.D l - f') (p8 : B.Γ.D l - f' ≤ 2) (c : y < m) : False := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := L.nums
  have R := L.h.renew
  have i6 := L.i6
  have o2 := L.o2
  have aw := L.aw
  have goal := R.goal
  have nk := L.new yk kn
  have fm := (Board.front_near B.g hT' c3).1
  have fm' := (Board.front_near B.g hT' c3).2
  have tm := B.Γ.turn (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at tm
  have un : ∀ {m' : ℕ}, m' ≤ y → B.Γ.p m' = t.Γ.p m' := fun h => (R.p _ h).symm
  have ml : m < l := by omega
  have pk : B.Γ.D m < f' → t.Γ.p k = B.Γ.p m + u (f' + 1) → False := fun q1 q2 => L.beside_pk hT' cut yk kn kn' hk ne am ml1 lo hl hs c1 c2 c3 c4 p2 p3 p4 p5 p6 p7 p8 q1 q2
  rcases lt_or_gt_of_ne p2 with q1 | q1
  · have lo' : l ≤ B.o := by
      by_contra z
      have := (Board.strand L.F L.low am.le ml1 (by omega) (by omega) hl (by omega) q1).1
      omega
    have C : B.RC m l f' := ⟨am, ml1, lo', hl, by omega, q1⟩
    refine Board.no_touch (i := i) L.F L.low o2 aw _ m l f' C le_rfl ⟨T', hT', ?_⟩
    rw [hl] at c4
    rcases tri_of' c3 c4 with q | q
    · exact .inl q
    · exact .inr (.inl q)
  · have p6 := p6 q1
    obtain ⟨g, g1⟩ := corner_step c1 hk (fun z => nk (by rw [z]; exact (L.reach hT' c3).2))
    obtain ⟨g', g1'⟩ := corner_step c2 hk (fun z => nk (by rw [z]; exact (L.reach hT' c4).2))
    have sf := L.h.full
    have hit : ∀ (r : ℕ) (e : ℤ), y < r → r ≤ B.o + i / 3 → t.Γ.p k = B.Γ.p r + u e → ∃ κ : ℤ, κ % 6 = 0 ∧ -2 ≤ e + κ - B.Γ.D (r - 1) ∧ e + κ - B.Γ.D (r - 1) ≤ 2 ∧ -2 ≤ t.Γ.D k - (e + κ) ∧ t.Γ.D k - (e + κ) ≤ 2 := fun r e r1 r2 he => by
      have e1 : k - 1 + 1 = k := by omega
      obtain ⟨κ, k0, ⟨k1, k2⟩, h⟩ := hit_numbers (P := t.Γ) (g := t.g) (i := y) (j := k - 1) (B.Γ.take r (by omega)) (by omega) (by omega) (by omega) (by omega) t.base t.target' (fun j hj => (R.p j hj).symm)
        (fun j hj => (R.D j hj).symm) (fun j j1 j2 j' hj' z => by
          change t.Γ.p j' = B.Γ.p j at z
          rcases Nat.lt_or_ge y j' with w | w
          · exact sf.off j j' (by omega) w hj' z.symm
          · rw [R.p j' w] at z; exact B.Γ.simple j' j (by omega) (by omega) z) (fun j hj => by rw [n4, R.p 0 (by omega)]; exact B.base j (by omega)) (fun j hj => by rw [n4, goal]; exact B.target' j (by omega)) (e := e) (by rw [e1]; exact he)
      rw [if_pos (by omega : y < r)] at h
      have lf := sf.left
      have h := (h (by change t.Γ.D y ≠ B.Γ.D y; omega)).2.2 (by omega)
      rw [e1] at h
      exact ⟨κ, k0, k1, k2, h.1, h.2⟩
    obtain ⟨κ, k0, k1, k2, k3, k4⟩ := hit m g c (by omega) g1
    obtain ⟨κ', k0', k1', k2', k3', k4'⟩ := hit l g' (by omega) lo g1'
    have c2' := c2
    rw [hl] at c2'
    rcases tri_of' c1 c2' with q | q
    · rw [q] at hk
      rcases tri_mem' hk with r | r | r
      · exact nk (by rw [r]; exact (L.reach hT' c3).2)
      · exact nk (by rw [r, ← hl]; exact (L.reach hT' c4).2)
      · exact pk q1 r
    · rw [q] at hk
      rcases tri_mem' hk with r | r | r
      · exact nk (by rw [r]; exact (L.reach hT' c3).2)
      · have z1 := same_dir (g1.symm.trans r)
        have z2 : (g' - (f' + 4)) % 6 = 0 := by
          refine same_dir (X := B.Γ.p l) (g1'.symm.trans ?_)
          rw [r, hl, add_assoc]
          congr 1
          have b := u_base (f' + 1)
          have b' := u_base f'
          have b2 := (u_base (f' + 1)).2.2.1
          rw [show f' + 1 + 3 = f' + 4 by ring] at b2
          rw [b2, b'.1]; abel
        omega
      · exact nk (by rw [r, sub_add_cancel, ← hl]; exact (L.reach hT' c4).2)

end
end Loss

end KagomeFront
