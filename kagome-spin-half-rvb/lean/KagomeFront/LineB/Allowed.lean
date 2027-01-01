/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.Meet
import KagomeFront.RestAllowed

/-! # The edges of a whole plan are allowed (windows), for every line

 `Board.Room` in place of `Board.Good`; the plan of a picture enters by its geometry (`Gen.Plan.toPic`). -/

namespace KagomeFront

open Pic Win

variable {ℓ : Gen.Line}

theorem deadW_allowedR {B : Board} {l : List ℕ} {r T N : ℕ} (h : B.Room l r T N) {k : ℕ} (h1 : 1 ≤ k) (hkl : k < l.length) (hk : 2 ≤ k ∨ 6 ≤ l.headD 0)
    {i : ℕ} (hi : i < 6) {c : ℕ} (cor : dead c i (lastNode (0, 0) (dirs 0 (l.take k))) = false) {t : ℕ} (ht : t < (dirs (-k) (l.drop k)).length) (f : ℕ) :
    Allowed (B.turned.cutSteps B.a B.o (i / 3)) (i % 3) (rel (i / 3) (node (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k)) t + ku f ((dirs (-k) (l.drop k)).getD t 0)))
      (dir6 ((dirs (-k) (l.drop k)).getD t 0)) := by
  have lenK : k = 2 → l.headD 0 + 2 ≤ (dirs 0 (l.take k)).length := by
    rintro rfl
    obtain ⟨L, L', q, rfl⟩ : ∃ L L' q, l = L :: L' :: q := by
      match l, hkl with
      | L :: L' :: q, _ => exact ⟨L, L', q, rfl⟩
    have len : 1 ≤ L ∧ Rest (L' :: q) := h.lengths
    have := rest_ge len.2 L' (by simp)
    rw [Board.dirs_length]
    simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, List.headD_cons]
    omega
  obtain ⟨s, -, A⟩ := h.around (by omega)
  have hK1 := A.K1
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
  rw [← hD] at dz
  rw [← hp, ← hD]
  refine A.edge_allowed (by omega) (by omega) (by omega) hi (by omega) fun _ e d2 => ?_
  by_cases h6 : 6 ≤ l.headD 0
  · refine Bool.eq_false_iff.2 fun x => ?_
    rw [e, A.next2] at x
    obtain ⟨-, -, q2, -⟩ := KagomeFront.dead_near hi x
    dsimp only at q2
    omega
  · have k2 : k = 2 := by omega
    have lk := lenK k2
    have t0 : t = 0 := by omega
    have z : lastNode (0, 0) (dirs 0 (l.take k)) = ((l.headD 0 : ℤ) + 2, -2) := by rw [← A.next2, ← e, hp, t0, node_zero]
    rw [z, dead_right (by dsimp only; omega)] at cor
    rw [e, A.next2]; exact cor


namespace Board

theorem alive_allowedR {B : Board} {l : List ℕ} {r T N : ℕ} (h : B.Room l r T N) {i : ℕ} (hi : i < 6) {X : ℤ × ℤ} {d : ℤ}
    (a1 : dead (if T = 1 then N else 3) i X = false) (a2 : dead (if T = 1 then N else 3) i (X + u d) = false) : Allowed (B.turned.cutSteps B.a B.o (i / 3)) (i % 3) (rel (i / 3) X) (dir6 d) := by
  have j3 : i % 3 < 3 := Nat.mod_lt _ (by decide)
  have d6 := dir6_lt d
  have g : go (rel (i / 3) X) (dir6 d) 1 = rel (i / 3) (X + u d) := by rw [← rel_go, ← u_dir6]
  have hN := h.cls.le
  by_cases c : (if T = 1 then N else 3) < 3
  · have hT : T = 1 := by
      by_contra c'
      rw [if_neg c'] at c; omega
    subst hT
    rw [if_pos rfl] at a1 a2 c
    rw [dead_rel' c hi] at a1 a2
    rcases h.cls with ⟨hr, C⟩ | ⟨hr, -, -, hN⟩
    · by_cases m3 : N + i / 3 < 3
      · rw [min_eq_right (by omega)] at a1 a2
        exact allowed_typ m3 j3 d6 (typ_cuts C hr c _).2 a1 (by rw [g]; exact a2)
      · rw [min_eq_left (by omega)] at a1 a2
        exact allowed_free j3 d6 a1 (by rw [g]; exact a2)
    · exfalso; have := h.far; omega
  · have e3 : (if T = 1 then N else 3) = 3 := by split_ifs at c ⊢ <;> omega
    rw [e3, dead_rel hi] at a1 a2
    exact allowed_free j3 d6 a1 (by rw [g]; exact a2)

/-- **The new part of a plan** -/
theorem plan_allowedR {B : Board} {l : List ℕ} {r T N : ℕ} (h : B.Room l r T N) {b : Beg} {m i y kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (hi : i < 6) (p : Plan b B.back m T N i y kd P d R) :
    PathAllowed (B.turned.cutSteps B.a B.o (i / 3)) (i / 3) (i % 3) P (dirs d R) (b.g - 1) := by
  have al : ∀ t, 1 ≤ t → t ≤ (dirs d R).length → dead (if T = 1 then N else 3) i (node P (dirs d R) t) = false := fun t t1 t2 =>
    p.alive.1 _ (List.mem_append_left _ (node_mem_tail (P := P) (ds := dirs d R) (t := t) (by omega) (by omega)))
  refine ⟨fun t ht => ?_, fun t ht co => ?_⟩
  · have nx := al (t + 1) (by omega) ht
    rw [node_succ _ _ _ ht] at nx
    rcases Nat.eq_zero_or_pos t with rfl | t0
    · by_cases k2 : kd = 2
      · clear nx
        rcases p.start with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, hT, N2, Nm, hP, hd, hc⟩
        · omega
        · omega
        · subst hT
          have hd0 : (dirs d R).getD 0 0 = d := by
            have f := p.first
            cases R with
            | nil => simp at f
            | cons q R =>
              obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by simp at f; omega⟩
              rfl
          rcases h.cls with ⟨hr, C⟩ | ⟨hr, -, -, hN⟩
          · obtain ⟨Q, cu⟩ := typ_cuts C hr (by omega) (i / 3)
            have rN : N ≤ r := by have := C.N; omega
            have e : rel (i / 3) (node P (dirs d R) 0) = (-((N + i / 3 : ℕ) : ℤ), 0) := by
              rw [node_zero, hP, B.nd_turned _ (by omega), Q.pos _ le_rfl (by omega)]
              exact Prod.ext (by change ((B.o - N : ℕ) : ℤ) - B.o - ((i / 3 : ℕ) : ℤ) = -((N + i / 3 : ℕ) : ℤ); omega) rfl
            rw [e, hd0]
            exact allowed_shield (Nat.mod_lt _ (by decide)) (by rcases hd with rfl | rfl <;> decide) hc cu
          · exfalso; have := h.far; omega
      · exact alive_allowedR h hi (by rw [node_zero]; exact p.alive.2 k2) nx
    · exact alive_allowedR h hi (al t t0 ht.le) nx
  · refine alive_allowedR h hi (al (t + 1) (by omega) ht) (p.alive.1 _ (List.mem_append_right _ (mem_tips_iff.2 ⟨t, by rw [List.length_append, List.length_singleton]; omega, ?_, ?_⟩)))
    · rw [co, List.getD_append _ _ _ _ ht]
    · rw [node_append_left _ _ _ _ (by omega), List.getD_append _ _ _ _ ht]

/-- **Every edge and every overshoot of a new plan is allowed**, for every plan of `whole_w` -/
theorem planW_allowedG (Fl : ℓ.Full) {B : Board} {l : List ℕ} {r T N J₀ : ℕ} (h₀ : B.GoodL ℓ l r T N J₀) (hJ : 26 * ℓ.eta ≤ J₀) {i x : ℕ} (hi : i < 6) (p : B.PlanWG ℓ l r T N i x) :
    (∃ m kd P d R, Gen.Plan ℓ ⟨true, l, 0⟩ B.back m T N i x kd P d R ∧ PathAllowed (B.turned.cutSteps B.a B.o (i / 3)) (i / 3) (i % 3) P (dirs d R) (Beg.g ⟨true, l, 0⟩ - 1)) ∨
      ∃ k m y kd P d R, Gen.Plan ℓ ⟨false, l.take k, 0⟩ B.back m T N i y kd P d R ∧ PathAllowed (B.turned.cutSteps B.a B.o (i / 3)) (i / 3) (i % 3) P (dirs d R) (Beg.g ⟨false, l.take k, 0⟩ - 1) ∧
        PathAllowed (B.turned.cutSteps B.a B.o (i / 3)) (i / 3) (i % 3) (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k)) (-(l.length : ℤ)) := by
  have h := h₀.room Fl hJ
  rcases p with ⟨m, kd, P, d, R, -, p⟩ | ⟨k, m, y, kd, P, d, R, k1, kl, hk, -, p, -, -⟩
  · exact Or.inl ⟨m, kd, P, d, R, p, plan_allowedR h hi p.toPic⟩
  · have cor : dead (if T = 1 then N else 3) i (lastNode (0, 0) (dirs 0 (l.take k))) = false := by
      have e := p.fits.arrive rfl
      have pN := p.fits.posN
      have a := p.alive.1 _ (List.mem_append_left _ (node_mem_tail (P := P) (ds := dirs d R) (t := (dirs d R).length) (by omega) le_rfl))
      rw [e, ← lastNode_eq] at a
      exact a
    have key := fun t ht f => deadW_allowedR h k1 kl hk hi cor (t := t) ht f
    refine Or.inr ⟨k, m, y, kd, P, d, R, p, plan_allowedR h hi p.toPic, fun t ht => ?_, fun t ht _ => ?_⟩
    · have a := key t ht 0
      rwa [ku_nil] at a
    · have a := key t ht 1
      rwa [← ku_succ, ku_nil, ← node_succ _ _ _ ht] at a

end Board

end KagomeFront
