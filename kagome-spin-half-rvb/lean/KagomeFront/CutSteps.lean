/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RestEdge
import KagomeFront.WindowTyp

/-! # The cut steps of a chain, and the edges of the rest

`Walk.cutSteps`: the steps that are cut when the lost edge is the `(E + 1)`-st one from the front, in the frame of the lost edge: the first `E` edges of the unit, all edges of the chain between the nodes `a` and `o`,
and at every corner there the older line for one more coarse edge.  `Around.edge_allowed`: every edge of the old plan behind the first (or second) corner, prolonged by any number of edges, is allowed. -/

namespace KagomeFront

open Pic Win

/-- the direction as a number below six -/
def dir6 (d : ℤ) : ℕ := (d % 6).toNat
/-- the frame of the lost edge: `E` edges to the right -/
def rel (E : ℕ) (q : ℤ × ℤ) : ℤ × ℤ := (q.1 - E, q.2)

theorem dir6_lt (d : ℤ) : dir6 d < 6 := by unfold dir6; omega

theorem u_dir6 (d : ℤ) : u d = U (dir6 d) := by
  rcases u_cases d with ⟨h, a, b⟩ | ⟨h, a, b⟩ | ⟨h, a, b⟩ | ⟨h, a, b⟩ | ⟨h, a, b⟩ | ⟨h, a, b⟩
  · rw [show dir6 d = 0 by unfold dir6; omega]; exact Prod.ext a b
  · rw [show dir6 d = 1 by unfold dir6; omega]; exact Prod.ext a b
  · rw [show dir6 d = 2 by unfold dir6; omega]; exact Prod.ext a b
  · rw [show dir6 d = 3 by unfold dir6; omega]; exact Prod.ext a b
  · rw [show dir6 d = 4 by unfold dir6; omega]; exact Prod.ext a b
  · rw [show dir6 d = 5 by unfold dir6; omega]; exact Prod.ext a b

theorem U_inj : ∀ e < 6, ∀ e' < 6, U e = U e' → e = e' := by decide

theorem rel_go (E d : ℕ) (q : ℤ × ℤ) : rel E (q + U d) = go (rel E q) d 1 :=
  Prod.ext (by change q.1 + (U d).1 - (E : ℤ) = q.1 - (E : ℤ) + 1 * (U d).1; ring) (by change q.2 + (U d).2 = q.2 + 1 * (U d).2; ring)

/-- the same edge in the other direction has the same steps -/
theorem fine_rev {X : ℤ × ℤ} {d : ℕ} (hd : d < 6) : ∀ s ∈ fine (go X d 1) ((d + 3) % 6), s ∈ fine X d := by
  obtain ⟨x, y⟩ := X
  intro s hs
  have e0 : Win.stp (org (go (x, y) d 1) ((d + 3) % 6) 0) ((d + 3) % 6) = Win.stp (org (x, y) d 2) d := by interval_cases d <;> simp [Win.stp, org, go, U] <;> omega
  have e1 : Win.stp (org (go (x, y) d 1) ((d + 3) % 6) 1) ((d + 3) % 6) = Win.stp (org (x, y) d 1) d := by interval_cases d <;> simp [Win.stp, org, go, U] <;> omega
  have e2 : Win.stp (org (go (x, y) d 1) ((d + 3) % 6) 2) ((d + 3) % 6) = Win.stp (org (x, y) d 0) d := by interval_cases d <;> simp [Win.stp, org, go, U] <;> omega
  unfold fine at hs ⊢
  rw [e0, e1, e2] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
  rcases hs with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h

theorem dead_rel {i : ℕ} (hi : i < 6) (q : ℤ × ℤ) : dead 3 i q = dead 3 (i % 3) (rel (i / 3) q) := by
  interval_cases i <;> simp [dead, rel]

theorem dead_rel' {c i : ℕ} (hc : c < 3) (hi : i < 6) (q : ℤ × ℤ) : dead c i q = dead (min 3 (c + i / 3)) (i % 3) (rel (i / 3) q) := by
  interval_cases c <;> interval_cases i <;> simp [dead, rel]

theorem half5 {m E : ℕ} {z : ℤ × ℤ} (h : z.1 - (E : ℤ) + z.2 ≤ -1 - (m : ℤ)) : Win.half 5 m (rel E z) = true := decide_eq_true h
theorem half5' {m E : ℕ} {z : ℤ × ℤ} (h : z.1 - (E : ℤ) ≤ -2 - (m : ℤ)) : Win.half' 5 m (rel E z) = true := decide_eq_true h
theorem half1 {m E : ℕ} {z : ℤ × ℤ} (h : z.1 - (E : ℤ) ≤ -1 - (m : ℤ)) : Win.half 1 m (rel E z) = true := decide_eq_true h
theorem half1' {m E : ℕ} {z : ℤ × ℤ} (h : z.1 - (E : ℤ) + z.2 ≤ -2 - (m : ℤ)) : Win.half' 1 m (rel E z) = true := decide_eq_true h

theorem cuts_sub {m : ℕ} {line : List ℕ} {ext : List ((ℤ × ℤ) × ℕ)} {M : List Win.Step} (h1 : ∀ t : ℕ, t < m → ∀ x ∈ fine (-(t : ℤ) - 1, 0) 0, x ∈ M)
    (h2 : ∀ e ∈ line, (∀ x ∈ fine (-(m : ℤ), 0) e, x ∈ M) ∧ ∀ x ∈ fine (-(m : ℤ), 0) ((e + 3) % 6), x ∈ M) (h3 : ∀ E ∈ ext, ∀ x ∈ fine E.1 E.2, x ∈ M) : ∀ x ∈ cuts m line ext, x ∈ M := by
  intro x hx
  unfold cuts at hx
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨t, t1, t2⟩ := List.mem_flatMap.1 hx
      exact h1 t (List.mem_range.1 t1) x t2
    · obtain ⟨e, e1, e2⟩ := List.mem_flatMap.1 hx
      rcases List.mem_append.1 e2 with e2 | e2
      · exact (h2 e e1).1 x e2
      · exact (h2 e e1).2 x e2
  · obtain ⟨E, e1, e2⟩ := List.mem_flatMap.1 hx
    exact h3 E e1 x e2

namespace Walk

variable {n : ℕ}

/-- the cut steps between the nodes `a` and `o` of the chain, in the frame of the lost edge -/
def cutSteps (w : Walk n) (a o E : ℕ) : List Win.Step :=
  ((List.range E).flatMap fun t : ℕ => fine (-(t : ℤ) - 1, 0) 0) ++ (List.range (o - a)).flatMap fun j =>
    fine (rel E (w.p (a + j))) (dir6 (w.D (a + j))) ++ if w.D (a + j) = w.D (a + j + 1) then [] else fine (rel E (w.p (a + j + 1))) (dir6 (w.D (a + j)))

variable {w : Walk n} {a s o K E : ℕ}

theorem edge_cut {k : ℕ} (h1 : a ≤ k) (h2 : k < o) : ∀ x ∈ fine (rel E (w.p k)) (dir6 (w.D k)), x ∈ w.cutSteps a o E := by
  obtain ⟨j, rfl⟩ : ∃ j, k = a + j := ⟨k - a, by omega⟩
  exact fun x hx => List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 (by omega), List.mem_append_left _ hx⟩)

theorem line_cut {k : ℕ} (h1 : a < k) (h2 : k ≤ o) (ne : w.D (k - 1) ≠ w.D k) : ∀ x ∈ fine (rel E (w.p k)) (dir6 (w.D (k - 1))), x ∈ w.cutSteps a o E := by
  obtain ⟨j, rfl⟩ : ∃ j, k = a + j + 1 := ⟨k - a - 1, by omega⟩
  intro x hx
  rw [Nat.add_sub_cancel] at ne hx
  exact List.mem_append_right _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 (by omega), List.mem_append_right _ (by rw [if_neg ne]; exact hx)⟩)

theorem edge_both {k d : ℕ} (h1 : a ≤ k) (h2 : k < o) (hn : k < n) (hd : d < 6) (e : w.p (k + 1) = w.p k + U d) :
    (∀ x ∈ fine (rel E (w.p k)) d, x ∈ w.cutSteps a o E) ∧ ∀ x ∈ fine (rel E (w.p (k + 1))) ((d + 3) % 6), x ∈ w.cutSteps a o E := by
  have st := w.step k hn
  rw [e, u_dir6] at st
  have dd : d = dir6 (w.D k) := U_inj _ hd _ (dir6_lt _) (add_left_cancel st)
  have c := edge_cut (w := w) (E := E) h1 h2
  rw [← dd] at c
  exact ⟨c, fun x hx => c x (fine_rev hd x (by rw [← rel_go, ← e]; exact hx))⟩

theorem arch_cut {x : ℤ} (hs : s ≤ o) (on : o < n) (A : w.Arch a s x) : ∀ y ∈ fine (x - E, 1) 3, y ∈ w.cutSteps a o E := by
  obtain ⟨m, m1, m2, ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c0, c1, c2, c3⟩⟩ := A
  · have := (edge_both (w := w) (a := a) (o := o) (E := E) (k := m) (d := 3) m1 (by omega) (by omega) (by decide)
      (by rw [c1, c2]; exact Prod.ext (by change x - 1 = x + (-1); ring) (by change (1 : ℤ) = 1 + 0; norm_num))).1
    rw [c1] at this; exact this
  · have := (edge_both (w := w) (a := a) (o := o) (E := E) (k := m) (d := 0) m1 (by omega) (by omega) (by decide)
      (by rw [c1, c2]; exact Prod.ext (by change x = x - 1 + 1; ring) (by change (1 : ℤ) = 1 + 0; norm_num))).2
    rw [c2] at this; exact this
  · have L := line_cut (w := w) (o := o) (E := E) c0 (by omega) c2
    rw [c1] at c3
    have f1 := congrArg Prod.fst c3
    have f2 := congrArg Prod.snd c3
    simp only [Prod.fst_add, Prod.snd_add] at f1 f2
    have e : u (w.D (m - 1)) = U 3 := Prod.ext (by change _ = (-1 : ℤ); omega) (by change _ = (0 : ℤ); omega)
    rw [u_dir6] at e
    rw [U_inj _ (dir6_lt _) _ (by decide) e, c1] at L
    exact L

/-- the present ray of the chain, from the node `s` to the front -/
structure Ray (w : Walk n) (a s o : ℕ) : Prop where
  lt : a < s
  so : s ≤ o
  on : o < n
  pos : ∀ j, s ≤ j → j ≤ o → w.p j = ((j : ℤ) - o, 0)
  flat : ∀ j, s ≤ j → j ≤ o → w.D j = 0

theorem Around.ray {g : ℤ} (A : w.Around g a s o K) : w.Ray a s o :=
  ⟨A.a_lt, A.so, by have := A.long; omega, fun j h1 h2 => A.pos h1 (by omega), fun j h1 h2 => A.flat j h1 (by have := A.K1; omega)⟩

theorem Ray.cut (A : w.Ray a s o) : ∀ t : ℕ, t < o - s + E → ∀ x ∈ fine (-(t : ℤ) - 1, 0) 0, x ∈ w.cutSteps a o E := by
  intro t ht x hx
  have hs := A.so
  have ha := A.lt
  by_cases h : t < E
  · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨t, List.mem_range.2 h, hx⟩)
  · have c := edge_cut (w := w) (a := a) (o := o) (E := E) (k := o + E - t - 1) (by omega) (by omega) x
    rw [A.pos _ (by omega) (by omega), A.flat _ (by omega) (by omega), show dir6 0 = 0 by decide,
      show rel E (((o + E - t - 1 : ℕ) : ℤ) - o, 0) = (-(t : ℤ) - 1, 0) from Prod.ext (by change ((o + E - t - 1 : ℕ) : ℤ) - o - E = -(t : ℤ) - 1; omega) rfl] at c
    exact c hx

/-- the older line at the corner where the present ray begins, on both sides -/
theorem Ray.line (A : w.Ray a s o) (typ : w.D (s - 1) = 1 ∨ w.D (s - 1) = -1 ∨ w.D (s - 1) = -2) : ∀ e : ℕ, e = (if w.D (s - 1) = -1 then 5 else 1) →
    (∀ x ∈ fine (-((o - s + E : ℕ) : ℤ), 0) e, x ∈ w.cutSteps a o E) ∧ ∀ x ∈ fine (-((o - s + E : ℕ) : ℤ), 0) ((e + 3) % 6), x ∈ w.cutSteps a o E := by
  have hs := A.so
  have ha := A.lt
  have hn := A.on
  have L := line_cut (w := w) (a := a) (o := o) (E := E) (k := s) ha hs (by rw [A.flat s le_rfl hs]; omega)
  have M := (edge_both (w := w) (a := a) (o := o) (E := E) (k := s - 1) (d := dir6 (w.D (s - 1))) (by omega) (by omega) (by omega) (dir6_lt _) (by rw [← u_dir6]; exact w.step _ (by omega))).2
  rw [show s - 1 + 1 = s by omega] at M
  have P : rel E (w.p s) = (-((o - s + E : ℕ) : ℤ), 0) := by
    rw [A.pos s le_rfl hs]; exact Prod.ext (by change (s : ℤ) - o - E = -((o - s + E : ℕ) : ℤ); omega) rfl
  rw [P] at L M
  intro e he
  rcases typ with t | t | t
  · rw [t, show dir6 1 = 1 by decide] at L M
    rw [t, if_neg (by decide)] at he
    subst he; exact ⟨L, M⟩
  · rw [t, show dir6 (-1) = 5 by decide] at L M
    rw [t, if_pos rfl] at he
    subst he; exact ⟨L, M⟩
  · rw [t, show dir6 (-2) = 4 by decide] at L M
    rw [t, if_neg (by decide)] at he
    subst he; exact ⟨M, L⟩

namespace Around

variable {g : ℤ}

set_option maxHeartbeats 800000 in
/-- **every edge of the rest is allowed** -/
theorem edge_allowed (A : w.Around g a s o K) {h : ℕ} (h1 : o + K ≤ h) (hn : h < n) (hk : w.D h ≤ -2 ∨ 6 ≤ K) {t i : ℕ} (hi : i < 6) (hK : i / 3 ≤ K)
    (c1 : t = 0 → h = o + K + 2 → w.D h = -2 → dead 3 i (w.p h) = false) : Allowed (w.cutSteps a o (i / 3)) (i % 3) (rel (i / 3) (w.p h + ku t (w.D h))) (dir6 (w.D h)) := by
  have j3 : i % 3 < 3 := Nat.mod_lt _ (by decide)
  have d6 := dir6_lt (w.D h)
  have E1 : i / 3 ≤ 1 := by omega
  have hs := A.so
  have hK1 := A.K1
  have hl := A.long
  have hY : go (rel (i / 3) (w.p h + ku t (w.D h))) (dir6 (w.D h)) 1 = rel (i / 3) (w.p h + ku (t + 1) (w.D h)) := by rw [← rel_go, ← u_dir6, ku_succ]
  have DX := dead_rel hi (w.p h + ku t (w.D h))
  have DY := dead_rel hi (w.p h + ku (t + 1) (w.D h))
  have key := A.rest_edge h1 hn hk hi hK c1 (q := w.p h + ku t (w.D h)) (q' := w.p h + ku (t + 1) (w.D h)) rfl rfl
  generalize w.p h + ku t (w.D h) = q at *
  generalize w.p h + ku (t + 1) (w.D h) = q' at *
  by_cases dd : dead 3 i q = true ∨ dead 3 i q' = true
  swap
  · refine allowed_free j3 d6 ?_ ?_
    · rw [← DX]; exact Bool.eq_false_iff.2 fun c => dd (Or.inl c)
    · rw [hY, ← DY]; exact Bool.eq_false_iff.2 fun c => dd (Or.inr c)
  have dd' : dead 3 (i % 3) (rel (i / 3) q) = true ∨ dead 3 (i % 3) (go (rel (i / 3) q) (dir6 (w.D h)) 1) = true := by rw [hY, ← DX, ← DY]; exact dd
  have R := A.ray.cut (E := i / 3)
  have typ : o - s + i / 3 < 4 → w.D (s - 1) = 1 ∨ w.D (s - 1) = -1 ∨ w.D (s - 1) = -2 := fun h => by
    rcases A.typ with t | t | t | ⟨-, t⟩
    · exact Or.inl t
    · exact Or.inr (Or.inl t)
    · exact Or.inr (Or.inr t)
    · omega
  have e15 : (if w.D (s - 1) = -1 then 5 else 1) = 1 ∨ (if w.D (s - 1) = -1 then 5 else 1) = 5 := by split_ifs <;> simp
  rcases key dd with b | ⟨b1, b2, b3⟩ | ⟨b0, b1, b2, b3⟩
  · by_cases hm : o - s + i / 3 < 4
    · refine allowed_behind (m := o - s + i / 3) (e := if w.D (s - 1) = -1 then 5 else 1) e15 j3 d6
        (cuts_sub R (fun e he => by rw [List.mem_singleton.1 he]; exact A.ray.line (typ hm) _ rfl) (fun E hE => absurd hE List.not_mem_nil)) dd' ?_
      rw [hY]
      have hc : (o : ℤ) - s + ((i / 3 : ℕ) : ℤ) = ((o - s + i / 3 : ℕ) : ℤ) := by omega
      rw [hc] at b
      unfold Same at b
      by_cases ty : w.D (s - 1) = -1
      · rw [if_pos ty] at b ⊢
        exact b.imp (fun b => ⟨half5 b.1, half5 b.2⟩) fun b => ⟨half5' b.1, half5' b.2⟩
      · rw [if_neg ty] at b ⊢
        exact b.imp (fun b => ⟨half1 b.1, half1 b.2⟩) fun b => ⟨half1' b.1, half1' b.2⟩
    · exfalso
      unfold Same at b
      rcases dd with dd | dd <;> obtain ⟨-, q1, q2, q3, q4, q5, q6⟩ := KagomeFront.dead_near hi dd <;> split_ifs at b <;> dsimp only at b <;> omega
  · have roofs : ∀ m' a' : ℕ, m' ≤ o - s + i / 3 → m' ≤ 2 → a' + i / 3 ≤ K + 1 → a' ≤ 2 → ∀ E' ∈ Win.roof m' a', ∀ x ∈ fine E'.1 E'.2, x ∈ w.cutSteps a o (i / 3) := by
      intro m' a' r1 r2 r3 r4 E' hE x hx
      obtain ⟨y, y1, rfl⟩ := List.mem_map.1 hE
      have y1 := List.mem_range.1 y1
      have c := arch_cut (w := w) (a := a) (E := i / 3) hs (by omega) (b3 ((y : ℤ) - m' + (i / 3 : ℕ)) (by omega) (by omega) (by omega) (by omega)) x
      rw [add_sub_cancel_right] at c
      exact c hx
    by_cases hm : o - s + i / 3 < 3
    · refine allowed_roof (m := o - s + i / 3) (e := if w.D (s - 1) = -1 then 5 else 1) e15 j3 d6
        (cuts_sub R (fun e he => by rw [List.mem_singleton.1 he]; exact A.ray.line (typ (by omega)) _ rfl) (roofs _ _ (min_le_left _ _) (min_le_right _ _) (by split_ifs <;> omega) (by split_ifs <;> omega))) dd' b1 (by rw [hY]; exact b2)
    · exact allowed_roof3 j3 d6 (cuts_sub (fun t ht => R t (by omega)) (fun e he => absurd he List.not_mem_nil) (roofs 2 1 (by omega) le_rfl (by omega) (by omega))) dd' b1 (by rw [hY]; exact b2)
  · have fen : ∀ E' ∈ Win.fence, ∀ x ∈ fine E'.1 E'.2, x ∈ w.cutSteps a o (i / 3) := by
      intro E' hE x hx
      obtain rfl := List.mem_singleton.1 hE
      obtain ⟨k, k1, k2, -, k4, k5, -⟩ := b3
      have c := (edge_both (w := w) (a := a) (o := o) (E := i / 3) (k := k) (d := 2) (by omega) (by omega) (by omega) (by decide) (by rw [k4, k5]; decide)).1 x
      rw [k4, show i / 3 = 1 by omega] at c
      rw [show i / 3 = 1 by omega]
      exact c hx
    have g1 : 3 ≤ (rel (i / 3) q).1 + (rel (i / 3) q).2 := by dsimp only [rel]; omega
    have g2 : 3 ≤ (rel (i / 3) q').1 + (rel (i / 3) q').2 := by dsimp only [rel]; omega
    by_cases hm : o - s + i / 3 < 3
    · exact allowed_fence (m := o - s + i / 3) (e := if w.D (s - 1) = -1 then 5 else 1) (by omega) e15 j3 d6
        (cuts_sub R (fun e he => by rw [List.mem_singleton.1 he]; exact A.ray.line (typ (by omega)) _ rfl) fen) dd' g1 (by rw [hY]; exact g2)
    · exact allowed_fence3 j3 d6 (cuts_sub (fun t ht => R t (by omega)) (fun e he => absurd he List.not_mem_nil) fen) dd' g1 (by rw [hY]; exact g2)

end Around

end Walk

end KagomeFront

#print axioms KagomeFront.Walk.Around.edge_allowed
