/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.OtherEnd

/-! # The field `other` and `LegalisesG ℓ QLow` from `Around` and `Pocket` -/

namespace KagomeFront

open Win Finset Cost Pic

variable {B t : Board} {i σ y : ℕ} {Dead : ℤ × ℤ → Prop} {X X' : ℤ × ℤ}

namespace Loss

section
variable (L : Loss B t i σ y Dead)
include L

/-- **no start by 120 degrees whose first edge the window touches**: here the clause at a ray and at a right corner is used, and `Pocket` when the node between is on the chain -/
theorem c4_false (E : Ends B t y X X') {T T' : Tri} (N : C4 B t y X X' (co T)) (hT' : T' ∈ (B.bare i).win (B.stepAt i)) (q : co T = co T' ∨ ∃ s, s ∈ sides T ∧ s ∈ sides T' ∧ s ∉ (B.bare i).M) : False := by
  have N₀ := N
  obtain ⟨A, c4, c5, d2, d3⟩ := N
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := L.nums
  have R := L.h.renew
  have i6 := L.i6
  have o2 := L.o2
  have py := R.p y le_rfl
  have lf := L.h.full.left
  have tu := L.F.turns (y - 1) (by omega) (by omega)
  rw [show y - 1 + 1 = y by omega] at tu
  have st := t.Γ.step y n2
  rw [d2] at st
  have nw := L.new (k := y + 1) (by omega) (by omega)
  generalize hc : B.Γ.D (y - 1) = c at *
  have c1 : t.Γ.p y ∈ corners (co T) := by rw [A]; exact tri_self _ (dir6_lt _)
  have sum : t.Γ.p y + u (c + 1) + u (c + 5) = t.Γ.p y + u c := by
    rw [u_congr (show (c + 5 - (c - 1)) % 6 = 0 by omega), (u_base c).1]; abel
  have main : Dead (t.Γ.p y) → t.Γ.p y + u (c + 1) ∈ corners (co T') → (∃ g : ℤ, (g = c + 4 ∨ g = c + 5 ∧ ∃ s, s ∉ (B.bare i).M ∧ s ∈ fine (t.Γ.p y + u (c + 1)) (dir6 (c + 5))) ∧ co T' = tri (t.Γ.p y + u (c + 1)) (dir6 g)) → False := by
    rintro dy hz ⟨g, hg, gT⟩
    obtain ⟨dz, rz⟩ := L.reach hT' hz
    have hz' := hz
    rw [py] at dy dz rz hz' gT hg
    have yl : y < B.o + i / 3 := by
      by_contra z
      have yo := L.yo
      have e1 : y = B.o := by omega
      have i3 : i < 3 := by omega
      have e2 : B.Γ.D (B.o - 1) = B.Γ.D B.o + 1 := by rw [← e1, hc]; rw [← e1] at yo; omega
      have h := Board.half_out L.F i3 e2 hT' (e := 2) (co_at (by rw [← e1, show B.Γ.D y + 2 = c + 1 by rw [← e1, hc] at e2; omega]; exact hz'))
      exact absurd h (by decide)
    have nb : ¬ (y + 1 = B.o + i / 3 ∨ ∀ j, j ≤ B.o + i / 3 → B.Γ.p j ≠ B.Γ.p y + u (c + 1)) := fun nb => by
      have cl := L.clause
      rw [hc] at cl
      refine cl ?_ dy (Lf.Reach.of rz) nb yl d2
      by_cases w : B.Γ.D y = c
      · exact .inl w
      · exact .inr ⟨by omega, dz⟩
    push_neg at nb
    obtain ⟨nb1, j, jo, hj⟩ := nb
    rcases lt_trichotomy j y with w | w | w
    · have aj : B.a < j := Board.late L.aw hT' hz' (j := j) (by rw [hj]; omega)
      have jj : j + 1 < y := by
        by_contra z
        obtain rfl : y = j + 1 := by omega
        have b := back_step B.Γ (i := j) (by omega)
        rw [Nat.add_sub_cancel] at hc
        rw [hc, hj] at b
        have := same_dir b; omega
      have hq : B.Γ.p y = B.Γ.p j + u (c + 4) := by rw [hj]; exact (u_opp (by omega)).symm
      obtain ⟨f1, p1, p2, p3, p4, p5, p6, p7, p8⟩ := pairW B.base B.target' (by omega) jj (by omega) hq
      rw [← R.p y le_rfl, ← R.p j (by omega)] at hq
      obtain ⟨f2, q1, q2, q3, q4, q5, q6, q7, q8⟩ := pairW t.base t.target' (by omega) jj n2 hq
      rw [R.D (j - 1) (by omega)] at q3 q4
      omega
    · rw [w] at hj; exact u_zero (left_eq_add.1 hj)
    · by_cases jj : j = y + 1
      · rw [jj, B.Γ.step y (by omega)] at hj
        have := same_dir hj; omega
      obtain ⟨f', p1, p2, p3, p4, p5, p6, p7, p8⟩ := pairW B.base B.target' (by omega) (by omega : y + 1 < j) (by omega) hj
      rw [hc] at p3 p4
      obtain rfl : f' = c + 1 := by omega
      have p6 := p6 (by omega)
      have un : ¬ KagomeFront.Reach B.Γ (B.o + i / 3) Dead (B.Γ.p y + u (c + 1 + 1)) := by rw [← py, show c + 1 + 1 = c + 2 by ring, ← st]; exact nw
      rw [← hj] at gT
      rcases hg with rfl | ⟨rfl, s, cut, hs⟩
      · exact L.pocket T' hT' y j (c + 1) (c + 4) n5 (by omega) jo hj (by omega) (by rw [hc]; omega) un (by omega) (by omega) gT
      · by_cases w2 : B.Γ.D (j - 1) = c + 2
        · refine cut (Board.cut_old_back (k := j - 1) (by omega) (by omega) (by omega) i6 ?_)
          rw [show j - 1 + 1 = j by omega, w2, hj, show c + 2 + 3 = c + 5 by ring]; exact hs
        · exact L.pocket T' hT' y j (c + 1) (c + 5) n5 (by omega) jo hj (by omega) (by rw [hc]; omega) un (by omega) (by omega) gT
  by_cases ne : co T = co T'
  · refine main (L.reach hT' (ne ▸ c1)).1 (by rw [← ne, A]; exact tri_far _ _) ⟨c + 4, .inl rfl, ?_⟩
    rw [← ne, A, tri_turn2]
  obtain ⟨s, s1, s2, cut⟩ := q.resolve_left ne
  by_cases pT : t.Γ.p y ∈ corners (co T')
  · exact nw (L.reach hT' (L.step4 E s1 s2 cut ne N₀ ⟨_, pT, c5⟩).2.1).2
  obtain ⟨v, w, v1, w1, v2, w2, S1, S2⟩ := pass_side s1 s2 ne
  have fin : ∀ a b, Sd s a b → a = t.Γ.p y + u (c + 1) → b = t.Γ.p y + u c → a ∈ corners (co T') → b ∈ corners (co T') → False := by
    rintro a b ⟨e, he, hs⟩ rfl rfl a2 b2
    have e0 : (e - (c + 5)) % 6 = 0 := same_dir (he.symm.trans sum.symm)
    rw [dir6_congr e0] at hs
    refine main (L.around T T' s hT' s1 s2 cut ne _ c1) a2 ⟨c + 5, .inr ⟨rfl, s, cut, hs⟩, ?_⟩
    rcases tri_of' a2 (by rw [sum]; exact b2) with r | r
    · exact r
    · rw [show c + 5 - 1 = c + 4 by ring, tri_turn2] at r
      exact absurd (A.trans r.symm) ne
  have nn := S1.ne
  rw [A] at v1 w1
  rcases tri_mem' v1 with a | a | a <;> rcases tri_mem' w1 with b | b | b
  · exact pT (a ▸ v2)
  · exact pT (a ▸ v2)
  · exact pT (a ▸ v2)
  · exact pT (b ▸ w2)
  · exact nn (b.trans a.symm)
  · exact fin w v S2 b a w2 v2
  · exact pT (b ▸ w2)
  · exact fin v w S1 a b v2 w2
  · exact nn (b.trans a.symm)

/-- the two ends of an edge, if it is not on the right side of a common node -/
theorem ends_of {d : ℕ} (d6 : d < 6) (h1 : ¬ t.Right X) (h2 : ¬ t.Right (X + U d)) (h3 : ¬ t.ChainEdge X d)
    (hR : ¬ ∃ m, ∃ e : ℤ, t.a ≤ m ∧ m ≤ y ∧ t.Γ.D (m - 1) - 3 < e ∧ e < t.Γ.D m ∧ (X = t.Γ.p m ∧ X + U d = t.Γ.p m + u e ∨ X = t.Γ.p m + u e ∧ X + U d = t.Γ.p m))
    (lo : ∀ x, x = X ∨ x = X + U d → advance B.g (B.Γ.p B.o) ≤ advance B.g x + 6) (hi : ∀ x, x = X ∨ x = X + U d → advance B.g x ≤ advance B.g (B.Γ.p B.o) + 5) : Ends B t y X (X + U d) := by
  have ud : U d = u (d : ℤ) := by rw [u_dir6, show dir6 (d : ℤ) = d by unfold dir6; omega]
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := L.nums
  refine ⟨⟨d, by rw [ud]⟩, by rintro x (rfl | rfl); exacts [h1, h2], lo, hi, fun x x' px m my hm e he e1 e2 => ?_⟩
  have xe : x = X ∨ x = X + U d := px.imp And.left And.left
  obtain ⟨a1, a2, -, -⟩ := L.mid my (by rw [hm]; have := lo x xe; omega)
  have st := t.Γ.step m (by omega)
  have bk := back_step t.Γ (i := m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at bk
  have dir : ∀ {f : ℤ}, ((d : ℤ) - f) % 6 = 0 → d = dir6 f := fun h => by unfold dir6; omega
  have pos : (X = t.Γ.p m ∧ X + U d = t.Γ.p m + u e ∧ ((d : ℤ) - e) % 6 = 0) ∨ (X = t.Γ.p m + u e ∧ X + U d = t.Γ.p m ∧ ((d : ℤ) - (e + 3)) % 6 = 0) := by
    rcases px with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine .inl ⟨hm.symm, he, ?_⟩
      rw [hm, ud] at he; exact same_dir he
    · refine .inr ⟨he, hm.symm, ?_⟩
      have o : t.Γ.p m + u e + u (e + 3) = t.Γ.p m := u_opp (by omega)
      rw [← he] at o
      rw [ud] at hm
      exact same_dir (hm.symm.trans o.symm)
  by_cases x1 : e = t.Γ.D m
  · by_cases mo : m < t.o
    · refine (h3 ⟨m, a1.le, mo, ?_⟩).elim
      rcases pos with ⟨q1, -, q3⟩ | ⟨q1, -, q3⟩
      · exact .inl ⟨q1, by rw [← x1]; exact dir q3⟩
      · exact .inr ⟨by rw [q1, st, x1], by rw [← x1]; exact dir q3⟩
    · have : m = y := by omega
      exact ⟨this, by rw [x1, this], by omega⟩
  by_cases x2 : e = t.Γ.D (m - 1) - 3
  · refine (h3 ⟨m - 1, by omega, by omega, ?_⟩).elim
    rw [show m - 1 + 1 = m by omega]
    rcases pos with ⟨q1, -, q3⟩ | ⟨q1, -, q3⟩
    · exact .inr ⟨q1, dir (by omega)⟩
    · exact .inl ⟨by rw [q1, ← bk, u_congr (show (e - (t.Γ.D (m - 1) + 3)) % 6 = 0 by omega)], dir (by omega)⟩
  exact (hR ⟨m, e, a1.le, my, by omega, by omega, pos.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩⟩).elim

/-- the four classes are kept along the window of the edge -/
theorem classes {d : ℕ} (d6 : d < 6) {j : ℕ} (j3 : j < 3) (E : Ends B t y X (X + U d)) : ∀ T, InWin ((B.bare i).M ∪ own X d j) (Win.org X d j) d T →
    NN t y (co T) ∨ C2 t y X (X + U d) (co T) ∨ C3 t y X (X + U d) (co T) ∨ C4 B t y X (X + U d) (co T) := by
  have cov : ∀ {T}, Near (Win.org X d j) d T → ∃ x ∈ corners (co T), x = X ∨ x = X + U d := fun nr => by
    rcases Near.cover d6 j3 nr with c | c
    exacts [⟨X, at_co c, .inl rfl⟩, ⟨_, at_co c, .inr rfl⟩]
  intro T h
  induction h with
  | seed T nr sd =>
    obtain ⟨c1, c2⟩ := at_fine d6 (mem_fine j3) sd
    rcases L.seed E (at_co c1) (at_co c2) with r | ⟨⟨k, k1, k2, k3⟩, -⟩ | r
    · exact .inl r
    · exact .inr (.inl ⟨k, k1, k2, by rw [k3]; exact at_co c1, .inl k3⟩)
    · exact .inr (.inr (.inl r))
  | pass T T' s w h1 h2 h3 nr ih =>
    by_cases ne : co T = co T'
    · rw [← ne]; exact ih
    have cut : s ∉ (B.bare i).M := fun z => h2 (.inl z)
    have a := cov (inWin_near w)
    have b := cov nr
    rcases ih with r | r | r | r
    · rcases L.stepN E h1 h3 cut ne r a b with q | q | q
      exacts [.inl q, .inr (.inl q), .inr (.inr (.inl q))]
    · exact L.step2 E h1 h3 cut ne r b
    · exact L.step3 E h1 h3 cut ne r b
    · exact .inr (.inr (.inl (L.step4 E h1 h3 cut ne r b)))

theorem touch {d : ℕ} (d6 : d < 6) {j : ℕ} (j3 : j < 3) (h1 : ¬ t.Right X) (h2 : ¬ t.Right (X + U d)) (h3 : ¬ t.ChainEdge X d)
    (hR : ¬ ∃ m, ∃ e : ℤ, t.a ≤ m ∧ m ≤ y ∧ t.Γ.D (m - 1) - 3 < e ∧ e < t.Γ.D m ∧ (X = t.Γ.p m ∧ X + U d = t.Γ.p m + u e ∨ X = t.Γ.p m + u e ∧ X + U d = t.Γ.p m))
    {T T' : Tri} (hT : InWin ((B.bare i).M ∪ own X d j) (Win.org X d j) d T) (hT' : T' ∈ (B.bare i).win (B.stepAt i)) (q : co T = co T' ∨ ∃ s, s ∈ sides T ∧ s ∈ sides T' ∧ s ∉ (B.bare i).M) : False := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := L.nums
  have ud : U d = u (d : ℤ) := by rw [u_dir6, show dir6 (d : ℤ) = d by unfold dir6; omega]
  obtain ⟨x, x1, x2⟩ : ∃ x ∈ corners (co T), x = X ∨ x = X + U d := by
    rcases Near.cover d6 j3 (inWin_near hT) with c | c
    exacts [⟨X, at_co c, .inl rfl⟩, ⟨_, at_co c, .inr rfl⟩]
  have com : ∃ v, v ∈ corners (co T) ∧ v ∈ corners (co T') := by
    by_cases ne : co T = co T'
    · exact ⟨x, x1, ne ▸ x1⟩
    · obtain ⟨s, s1, s2, -⟩ := q.resolve_left ne
      obtain ⟨v, w, v1, -, v2, -⟩ := pass_side s1 s2 ne
      exact ⟨v, v1, v2⟩
  have bd : ∀ z, z = X ∨ z = X + U d → advance B.g (B.Γ.p B.o) ≤ advance B.g z + 6 ∧ advance B.g z ≤ advance B.g (B.Γ.p B.o) + 5 := by
    obtain ⟨v, v1, v2⟩ := com
    have f1 := (Board.front_near B.g hT' v2).1
    have f2 := (Board.front_near B.g hT' v2).2
    have a := corner_adv1 B.g v1 x1
    have b := Board.adv_nb B.g X (d : ℤ)
    rw [← ud] at b
    rintro z (rfl | rfl) <;> rcases x2 with rfl | rfl <;> omega
  have E := L.ends_of d6 h1 h2 h3 hR (fun z hz => (bd z hz).1) fun z hz => (bd z hz).2
  have un : ∀ k, y < k → k ≤ t.n → t.Γ.p k ∈ corners (co T) → False := fun k k1 k2 k3 => by
    by_cases ne : co T = co T'
    · exact L.new k1 k2 (L.reach hT' (ne ▸ k3)).2
    · obtain ⟨s, s1, s2, cut⟩ := q.resolve_left ne
      exact L.beside hT' s1 s2 cut k1 k2 k3
  rcases L.classes d6 j3 E T hT with r | ⟨k, k1, k2, k3, -⟩ | r | r
  · by_cases ne : co T = co T'
    · rcases L.h.common_or_right (L.reach hT' (ne ▸ x1)).2 with ⟨m, my, hm⟩ | z
      · have c : t.Γ.p m ∈ corners (co T) := by rw [hm]; exact x1
        exact r.2 m my c (by rw [ne]; exact L.h.win_colour L.F L.i6 (by have := L.o2; omega) L.N L.aw T' hT' m my (ne ▸ c))
      · exact r.1 x x1 z
    · obtain ⟨s, s1, s2, cut⟩ := q.resolve_left ne
      obtain ⟨v, w, v1, w1, v2, w2, ⟨e, rfl, hs⟩, -⟩ := pass_side s1 s2 ne
      rcases L.h.common_or_right (L.reach hT' v2).2 with ⟨m, my, hm⟩ | z
      · subst hm
        obtain ⟨a1, a2, -, -⟩ := L.mid my (L.near E ⟨x, x1, x2⟩ v1).1
        rcases L.h.turnR L.i6 my a1 a2 (L.h.win_colour L.F L.i6 (by have := L.o2; omega) L.N L.aw T' hT' m my v2) v1 w2 w1 hs cut with z | ⟨-, z⟩
        · exact r.2 m my v1 z
        · exact L.new (k := y + 1) (by omega) (by omega) (by rw [← z]; exact (L.reach hT' w2).2)
      · exact r.1 v v1 z
  · exact un k k1 k2 k3
  · exact un (y + 1) (by omega) (by omega) r.2.1
  · exact L.c4_false E r hT' q

/-- **the field `other` of `GeoDead`, for every edge** -/
theorem other {d : ℕ} (d6 : d < 6) (h1 : ¬ t.Right X) (h2 : ¬ t.Right (X + U d)) (h3 : ¬ t.ChainEdge X d) {j : ℕ} (j3 : j < 3) : (B.bare i).Apart (B.stepAt i) (own X d j) (Win.org X d j, d) := by
  by_cases hR : ∃ m, ∃ e : ℤ, t.a ≤ m ∧ m ≤ y ∧ t.Γ.D (m - 1) - 3 < e ∧ e < t.Γ.D m ∧ (X = t.Γ.p m ∧ X + U d = t.Γ.p m + u e ∨ X = t.Γ.p m + u e ∧ X + U d = t.Γ.p m)
  · obtain ⟨m, e, am, my, e1, e2, hX⟩ := hR
    exact L.h.other_right L.i6 L.F L.Ft L.low L.o2 L.aw am my e1 e2 (by rcases hX with ⟨-, q⟩ | ⟨q, -⟩ <;> rw [← q] <;> assumption) d6 hX j3
  refine ⟨fun T hT hW => L.touch d6 j3 h1 h2 h3 hR hT hW (.inl rfl), fun T hT T' hT' s s1 s2 => ?_⟩
  by_contra cut
  exact L.touch d6 j3 h1 h2 h3 hR hT hT' (.inr ⟨s, s1, s2, fun z => cut (.inl z)⟩)

end
end Loss

/-- **`LegalisesG ℓ QLow` from two statements about the board before the loss** -/
theorem legalisesG_two {ℓ : Pic.Gen.Line} (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) (P : Fare (costG ℓ) ℓ.eta)
    (ar : ∀ (B : Board) (r T N K i : ℕ), B.Fine → B.Cls r T N → i < 6 → advance B.g (B.Γ.p B.a) + 8 ≤ advance B.g (B.Γ.p B.o) → B.Around i (B.dead T N i) ∧ B.Around i (B.deadB r K i))
    (po : ∀ (B : Board) (i : ℕ) (Dead : ℤ × ℤ → Prop), B.Fine → B.Low → i < 6 → B.o + 2 < B.n → B.NearD i Dead → advance B.g (B.Γ.p B.a) + 8 ≤ advance B.g (B.Γ.p B.o) → B.Pocket i Dead) : LegalisesG ℓ QLow := by
  obtain ⟨J₁, H⟩ := Bc.legalisesG_new (ℓ := ℓ) Fl Mo
  refine ⟨J₁ + 26 * ℓ.eta, fun B l r T N i x F room h i6 ch p => ?_⟩
  have c1 : ((x + J₁ : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) := le_trans (by push_cast; omega) ch
  obtain ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, q⟩ := H B l r T N i x F room (h.mono (by omega)) i6 c1 p
  refine ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, fun low => ?_⟩
  obtain ⟨r', T', σ, y, C, Dead, hD, nc⟩ := q
  have n := nc.bk
  have tl := n.low low
  have n' := n.old.old
  have fr := n'.front F i6 C hD (n.back F i6 C hD)
  have on : B.o + 1 < B.n := by
    obtain ⟨q1, q2, -, -⟩ := B.plan_num
    omega
  have o2 : B.o + 2 < B.n := by
    have f := Board.far7 F (le_refl B.o)
    have s := B.Γ.step B.o B.o_lt
    have n1 := Board.adv_nb B.g (B.Γ.p B.o) (B.Γ.D B.o)
    rw [← s] at n1
    by_contra z
    have e : B.n = B.o + 1 + 1 := by omega
    have s2 := B.Γ.step (B.o + 1) on
    have n2 := Board.adv_nb B.g (B.Γ.p (B.o + 1)) (B.Γ.D (B.o + 1))
    rw [← s2, show B.Γ.p (B.o + 1 + 1) = B.Γ.p B.n from congrArg B.Γ.p e.symm] at n2
    omega
  have aw := Board.away P h (by omega)
  have N₂ : B.NearD i Dead := by
    rcases hD with rfl | rfl
    · exact Board.nearD_dead F i6 C
    · exact Board.nearD_deadB F i6 C
  have ar' : B.Around i Dead := by
    rcases hD with rfl | rfl
    · exact (ar B r' T' N 0 i F C i6 aw).1
    · exact (ar B r' T' N _ i F C i6 aw).2
  have L : Loss B t i σ y Dead := ⟨n, F, Ft, low, i6, o2, N₂, aw, fr y n'.renew, nc.full.back, ar', po B i Dead F low i6 o2 N₂ aw⟩
  have W := n.whole F i6 on N₂ (fun i3 e => by
    rcases hD with rfl | rfl
    · exact Board.far_dead i6 i3 C e
    · exact Board.far_deadB i6 i3 e) (by have := fr y n'.renew; omega)
  have O : ∀ X d, d < 6 → ¬ t.Right X → ¬ t.Right (X + U d) → ¬ t.ChainEdge X d → ∀ j, j < 3 → (B.bare i).Apart (B.stepAt i) (own X d j) (Win.org X d j, d) := fun X d d6 p1 p2 p3 j j3 => L.other d6 p1 p2 p3 j3
  have G₀ : GeoDead B t i T N := ⟨n.kept F i6 on N₂ (fr y n'.renew), W, fun X d p _ => by
    obtain ⟨d6, p1, p2, p3⟩ := Board.plan_free Ft p
    exact O X d d6 p1 p2 p3, fun X d d6 p1 p2 p3 _ => O X d d6 p1 p2 p3⟩
  have G₁ := G₀.four (h.room Fl (by omega)) i6 n.old.left n.old.tips
  exact ⟨n'.geo i6 (n'.core ⟨fr, G₁.kept, n'.ends F, G₁.whole, n.old.left, G₁.new, G₁.other⟩), tl⟩

end KagomeFront
#print axioms KagomeFront.Loss.other
#print axioms KagomeFront.legalisesG_two
