/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.Costs

/-! # The tree of pictures is complete, for every line

`tree_sound` and `Checked.decided` as in `PictureSound`, `PictureCover`, with the line as a parameter; no property of the numbers of the line is used. -/

namespace KagomeFront.Pic.Gen

open Cost

variable {ℓ : Line} {b : Beg} {A : ℕ → ℤ}

theorem probs_len (K : ℕ) : (probs (losses ℓ K)).length ≤ 6 := by rcases K with _ | _ | _ | K <;> simp [losses, probs]

theorem ent_sound {E r : ℕ} (h : entB ℓ b E r = true) : Fits b.last (dirs 0 b.l) (eP E) (dirs (eD E) (digs 20 r)) ∧ 1 ≤ (digs 20 r).headD 0 ∧ box (eP E) = true ∧
    newCost ℓ (min 2 (E / 2 ^ 82)) b.last (b.place (eD E)) (digs 20 r) = E % 2 ^ 32 ∧ (∀ q ∈ (digs 20 r).tail, 2 ≤ q) ∧
    (b.lg ≠ 0 → 1 ≤ eD E + b.lg ∧ (∀ q ∈ nodes (eP E) (dirs (eD E) ((digs 20 r).take (b.place (eD E) - 1))), b.near q) ∧
      ∀ q, Fits b.last (dirs 0 (raise (b.lg - 1) q b.l)) (eP E) (dirs (eD E) (raise (b.place (eD E) - 1) q (digs 20 r)))) ∧
    ∀ c, c < 24 → (E / 2 ^ 32).testBit c = true → (∀ q ∈ (nodes (eP E) (dirs (eD E) (digs 20 r))).tail ++ tips (eP E) (dirs (eD E) (digs 20 r) ++ [b.g - 1]), dead (c / 6) (c % 6) q = false) ∧
      (min 2 (E / 2 ^ 82) ≠ 2 → dead (c / 6) (c % 6) (eP E) = false) ∧
      (min 2 (E / 2 ^ 82) = 2 → c / 6 + c % 6 / 3 ≤ 1 ∨ c / 6 + c % 6 / 3 = 2 ∧ c % 6 % 3 = 0) := by
  unfold entB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hw⟩, h0⟩, h4⟩ := h
  obtain ⟨f2, f1, f3⟩ := Item.sound h1
  refine ⟨f1, f2, h2, beq_iff_eq.mp h3, fun q hq => Nat.ble_eq.mp (List.all_eq_true.1 hw q hq), fun hl => ?_, fun c hc hm => ?_⟩
  · rw [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h0
    obtain ⟨k1, k2⟩ := h0.resolve_left hl
    refine ⟨k1, fun q hq => by simpa using k2 q hq, fun q => ?_⟩
    have := f3 (b.lg - 1) (by change b.lg = _; omega) q
    have e : (eD E + ((b.lg - 1 : ℕ) : ℤ)).toNat = b.place (eD E) - 1 := by unfold Beg.place; rw [if_neg hl]; omega
    change Fits b.last (dirs 0 (raise (b.lg - 1) q b.l)) (eP E) (dirs (eD E) (raise (eD E + ((b.lg - 1 : ℕ) : ℤ)).toNat q (digs 20 r))) at this
    rwa [e] at this
  have h5 := (List.all_eq_true.1 h4) c (List.mem_range.mpr hc)
  rw [hm] at h5
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h5
  obtain ⟨h6, h7⟩ := h5
  refine ⟨fun q hq => alive_of hc h6 (by rw [List.append_assoc]; exact List.mem_append_right _ hq), fun hk => alive_of hc h6 ?_, fun hk => ?_⟩
  · rw [if_neg hk]; simp [eP]
  · rw [hk] at h7
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h7
    exact h7

theorem fam_sound {D : Data} (h1 : checkPlans ℓ D = true) (h2 : checkSides ℓ D = true) {M m p cu occ hist n t T N v r : ℕ} {pr : Bool} (L : ∀ j, j < M → Legal D.b A j) (hM : M ≤ 34) (hm : m ≤ M)
    (I : Inv D.b A m p cu occ hist pr n t) (C : Class A r T N) (h : famB D m hist occ T N v = true) : Solved ℓ D.b A m T N := by
  have hN : N ≤ 3 := by have := C.N; omega
  have hT : T < 2 := by have := C.T; split_ifs at this <;> omega
  have hs := (List.all_eq_true.1 h2) (4 * T + N) (List.mem_range.mpr (by omega))
  rw [show (4 * T + N) / 4 = T + N / 4 by omega, show (4 * T + N) % 4 = N % 4 by omega] at hs
  unfold Solved
  simp only
  by_cases hu : unitK D.b N = 3 ∧ N = 1
  · exact Or.inl hu
  right
  rcases Nat.lt_or_ge N 4 with h4 | h4
  swap
  · omega
  rw [Nat.mod_eq_of_lt h4, Nat.div_eq_of_lt h4, add_zero, Bool.and_eq_true] at hs
  obtain ⟨s1, s2⟩ := hs
  have hu' : (unitK D.b N == 3 && N == 1) = false := by
    rw [Bool.eq_false_iff]; intro hh; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hh; exact hu hh
  unfold psB at s1
  unfold rhsB at s2
  rw [hu'] at s1 s2
  simp only [Bool.false_eq_true, if_false, beq_iff_eq, Bool.false_or, Nat.ble_eq] at s1 s2
  unfold famB at h
  simp only [force_eq] at h
  change sumB D.T D.len m hist occ T N (6 * (cond (Nat.beq T 1) N 3)) (D.rhs.getD (4 * T + N) 0) (D.ps.getD (4 * T + N) []) 0 v 0 = true at h
  rw [s1] at h
  obtain ⟨cs, l1, l2, l3⟩ := sum_sound _ _ _ _ h
  refine ⟨cs, l1, fun i hi => ?_, ?_⟩
  · obtain ⟨j, a, j1, j2, j3, j4⟩ := l3 i hi
    have hi6 := lt_of_lt_of_le hi (probs_len _)
    have ej := (List.all_eq_true.1 h1) j (List.mem_range.mpr j1)
    obtain ⟨f1, f2, f3, f4, fw, f6, f5⟩ := ent_sound ej
    have cl : cond (Nat.beq T 1) N 3 = if T = 1 then N else 3 := by
      by_cases e : T = 1
      · subst e; rfl
      · rw [if_neg e]; have : Nat.beq T 1 = false := by rw [Bool.eq_false_iff]; intro hh; exact e (Nat.beq_eq ▸ hh)
        rw [this]; rfl
    rw [cl, zero_add] at j2
    set K := if T = 1 then N else 3 with hK
    have K3 : K ≤ 3 := by rw [hK]; split_ifs <;> omega
    obtain ⟨g1, g2, g3⟩ := f5 (6 * K + i) (by omega) j2
    have e1 : (6 * K + i) / 6 = K := by omega
    have e2 : (6 * K + i) % 6 = i := by omega
    rw [e1, e2] at g1 g2 g3
    refine ⟨min 2 (look 84 D.T j / 2 ^ 82), eP (look 84 D.T j), eD (look 84 D.T j), _, f1, f2, fw, f4.trans j4.symm, f6, ?_, g1, g2⟩
    exact start_sound L hM hm I C f3 (fun a1 a2 => by have := g3 a1; rw [hK, if_pos a2] at this; exact this) j3
  · rw [sum_allow ℓ.allow _ _ l1]
    omega

theorem leaf_sound {D : Data} (h1 : checkPlans ℓ D = true) (h2 : checkSides ℓ D = true) {M m p cu occ hist n t T N v r : ℕ} {pr : Bool} (L : ∀ j, j < M → Legal D.b A j) (hM : M ≤ 34) (hm : m ≤ M)
    (I : Inv D.b A m p cu occ hist pr n t) (C : Class A r T N) (h : leaf D m hist occ n t v = true) : Solved ℓ D.b A m T N := by
  unfold leaf at h
  rcases I.nt with ⟨t2, n2, z⟩ | ⟨t2, r', -, C'⟩
  · rw [t2] at h
    change (Nat.beq n 3 && (famB D m hist occ 0 3 (Nat.mod v 79228162514264337593543950336) && famB D m hist occ 1 3 (Nat.div v 79228162514264337593543950336))) = true at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨q1, q2, q3⟩ := h
    have rm : m ≤ r := by
      by_contra hh
      exact C.corner (z r (by omega))
    have eN : N = 3 := by have := C.N; omega
    have hT : T = 0 ∨ T = 1 := by have := C.T; split_ifs at this <;> omega
    rcases hT with rfl | rfl
    · subst eN; exact fam_sound h1 h2 L hM hm I C q2
    · subst eN; exact fam_sound h1 h2 L hM hm I C q3
  · have : Nat.beq t 2 = false := by rw [Bool.eq_false_iff]; intro hh; have := Nat.beq_eq ▸ hh; omega
    rw [this, cond_false] at h
    obtain ⟨e1, e2⟩ := class_unique C' C
    subst e1 e2
    exact fam_sound h1 h2 L hM hm I C h

theorem child_sound {D : Data} (h1 : checkPlans ℓ D = true) (h2 : checkSides ℓ D = true) (sm : D.b.small)
    {M m p cu occ hist n t T N r : ℕ} {pr : Bool} (L : ∀ j, j < M → Legal D.b A j) (hM : M ≤ 34) (hm : m < M)
    (I : Inv D.b A m p cu occ hist pr n t) (near : ∀ i, i ≤ m → D.b.near (nd A i)) (C : Class A r T N) {rec : Run} {kind Dn : ℕ} {ok : Bool} {hs : List ℕ}
    (hD : (Dn : ℤ) = A m + 600) (hk : (kind = 0 ∧ A m = out A m) ∨ (kind = 1 ∧ A m = out A m + 1) ∨ (kind = 2 ∧ A m ≠ out A m ∧ A m ≠ out A m + 1)) (hok : ok = true)
    (hrec : ∀ p cu occ hist pr n t hs, Inv D.b A (m + 1) p cu occ hist pr n t → (∀ i, i ≤ m + 1 → D.b.near (nd A i)) → (rec (m + 1) p cu occ hist pr n t hs).isSome = true → ∃ k, k ≤ 34 ∧ (∀ i, i ≤ k → D.b.near (nd A i)) ∧ Solved ℓ D.b A k T N)
    (h : (child D D.b.par rec m p occ hist n t kind ok Dn hs).isSome = true) : ∃ k, k ≤ 34 ∧ (∀ i, i ≤ k → D.b.near (nd A i)) ∧ Solved ℓ D.b A k T N := by
  have J := inv_next L hM hm I hD hk
  have l := L m hm
  have b0 := nd_bound A m
  have b1 := nd_bound A (m + 1)
  have b2 := add_bound b0 (A m)
  push_cast at b1
  have x0 : box (nd A m) = true := by rw [box_iff]; omega
  have x1 : box (nd A (m + 1)) = true := by rw [box_iff]; omega
  have x2 : box (nd A m + u (A m)) = true := by rw [box_iff]; omega
  have q2 : fw Dn p = cod (nd A m + u (A m)) := by rw [I.p, fw_spec hD x0]
  have c1 : clr occ (fw (Dn + 3) p) = true := by rw [J.p]; exact (occ_iff I x1).mpr l.free
  have c2 : (Nat.beq kind 0 || clr occ (fw Dn p)) = true := by
    rcases hk with ⟨k, e⟩ | hk
    · subst k; rfl
    · rw [Bool.or_eq_true]; right
      rw [q2]; exact (occ_iff I x2).mpr (l.line (by omega))
  have c3 : Nat.ble D.b.par.gl Dn = true := by
    rw [Nat.ble_eq]
    change (if D.b.last then (D.b.g + 599).toNat else 0) ≤ Dn
    cases hl : D.b.last with
    | true => have := l.low hl; rw [if_pos rfl]; omega
    | false => rw [if_neg (by simp)]; omega
  have c4 : gate D.b.par (fw (Nat.add Dn 3) p) = true := by
    have e : fw (Nat.add Dn 3) p = cod (nd A (m + 1)) := J.p
    rw [e]; exact gate_spec sm x1 l.open_
  unfold child at h
  simp only [force_eq] at h
  have c1 : clr occ (fw (Nat.add Dn 3) p) = true := c1
  rw [hok, c1, c2, c3, c4] at h
  simp only [Bool.and_self, cond_true] at h
  by_cases st : stay D.b.par (fw (Nat.add Dn 3) p) = true
  swap
  · rw [Bool.not_eq_true] at st
    rw [st] at h; simp at h
  rw [st, cond_true] at h
  have near' : ∀ i, i ≤ m + 1 → D.b.near (nd A i) := by
    intro i hi
    rcases Nat.lt_or_ge i (m + 1) with h | h
    · exact near i (by omega)
    · obtain rfl : i = m + 1 := by omega
      have e : fw (Nat.add Dn 3) p = cod (nd A (m + 1)) := J.p
      rw [e] at st; exact stay_spec x1 st
  cases hs with
  | nil => simp at h
  | cons h0 ht =>
    simp only at h
    by_cases hz : Nat.beq (Nat.mod h0 4096) 0 = true
    · rw [hz, cond_true] at h
      by_cases hl : leaf D (Nat.succ m) (Nat.add (Nat.mul hist 67108864) (Nat.add (fw (Nat.add Dn 3) p) (Nat.mul 16384 Dn)))
          (Nat.lor (Nat.lor occ (Nat.pow 2 (fw (Nat.add Dn 3) p))) (cond (Nat.beq kind 0) 0 (Nat.pow 2 (fw Dn p))))
          (cond (Nat.beq t 2) (cond (Nat.beq kind 0) (cond (Nat.beq n 3) 3 (Nat.succ n)) n) n) (cond (Nat.beq t 2) (cond (Nat.beq kind 0) 2 (cond (Nat.beq kind 1) 1 0)) t) (Nat.div h0 4096) = true
      · exact ⟨m + 1, by omega, near', leaf_sound h1 h2 L hM hm J C hl⟩
      · rw [Bool.not_eq_true] at hl
        rw [hl] at h; simp at h
    · rw [Bool.not_eq_true] at hz
      rw [hz, cond_false] at h
      exact hrec _ _ _ _ _ _ _ _ J near' h

theorem run_sound {D : Data} (h1 : checkPlans ℓ D = true) (h2 : checkSides ℓ D = true) (sm : D.b.small)
    (L : ∀ j, j < 34 → (∀ i, i ≤ j → D.b.near (nd A i)) → Legal D.b A j) {T N r : ℕ} (C : Class A r T N) : ∀ (fuel m p cu occ hist : ℕ) (pr : Bool) (n t : ℕ) (hs : List ℕ), m + fuel ≤ 34 → Inv D.b A m p cu occ hist pr n t → (∀ i, i ≤ m → D.b.near (nd A i)) →
      (run D D.b.par fuel m p cu occ hist pr n t hs).isSome = true → ∃ k, k ≤ 34 ∧ (∀ i, i ≤ k → D.b.near (nd A i)) ∧ Solved ℓ D.b A k T N := by
  intro fuel
  induction fuel with
  | zero => intro m p cu occ hist pr n t hs _ _ _ h; exact absurd h (by simp [run])
  | succ fuel ih =>
    intro m p cu occ hist pr n t hs hf I near h
    have L : ∀ j, j < m + 1 → Legal D.b A j := fun j hj => L j (by omega) (fun i hi => near i (by omega))
    change ((child D D.b.par (run D D.b.par fuel) m p occ hist n t 0 true cu hs).bind fun h1 => (child D D.b.par (run D D.b.par fuel) m p occ hist n t 1 (!pr) (Nat.succ cu) h1).bind fun h2 =>
      (child D D.b.par (run D D.b.par fuel) m p occ hist n t 2 true (Nat.pred cu) h2).bind fun h3 => child D D.b.par (run D D.b.par fuel) m p occ hist n t 2 true (Nat.pred (Nat.pred cu)) h3).isSome = true at h
    have rec' : ∀ p cu occ hist pr n t hs, Inv D.b A (m + 1) p cu occ hist pr n t → (∀ i, i ≤ m + 1 → D.b.near (nd A i)) → (run D D.b.par fuel (m + 1) p cu occ hist pr n t hs).isSome = true → ∃ k, k ≤ 34 ∧ (∀ i, i ≤ k → D.b.near (nd A i)) ∧ Solved ℓ D.b A k T N :=
      fun p cu occ hist pr n t hs J near' hh => ih (m + 1) p cu occ hist pr n t hs (by omega) J near' hh
    have ob := out_bound L m (by omega)
    have cu' := I.cu
    have l := L m (by omega)
    cases e0 : child D D.b.par (run D D.b.par fuel) m p occ hist n t 0 true cu hs with
    | none => rw [e0] at h; simp at h
    | some a0 =>
    rw [e0, Option.bind_some] at h
    cases e1 : child D D.b.par (run D D.b.par fuel) m p occ hist n t 1 (!pr) (Nat.succ cu) a0 with
    | none => rw [e1] at h; simp at h
    | some a1 =>
    rw [e1, Option.bind_some] at h
    cases e2 : child D D.b.par (run D D.b.par fuel) m p occ hist n t 2 true (Nat.pred cu) a1 with
    | none => rw [e2] at h; simp at h
    | some a2 =>
    rw [e2, Option.bind_some] at h
    rcases l.turn with e | e | e | e
    · exact child_sound h1 h2 sm L (by omega) (by omega) I near C (Dn := cu) (by omega) (Or.inl ⟨rfl, e⟩) rfl rec' (by rw [e0]; rfl)
    · refine child_sound h1 h2 sm L (by omega) (by omega) I near C (Dn := Nat.succ cu) (by change ((cu + 1 : ℕ) : ℤ) = _; push_cast; omega) (Or.inr (Or.inl ⟨rfl, e⟩)) ?_ rec' (by rw [e1]; rfl)
      cases pr with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨t1, t2⟩ := l.two e
        rcases I.pr rfl with ⟨m0, k1, k2⟩ | ⟨j, j1, j2⟩
        · rcases t1 m0 with h | h
          · exact h k1
          · rw [k2] at h; exact absurd h (by simp)
        · exact t2 j j1 j2
    · exact child_sound h1 h2 sm L (by omega) (by omega) I near C (Dn := Nat.pred cu) (by change ((cu - 1 : ℕ) : ℤ) = _; omega) (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)) rfl rec' (by rw [e2]; rfl)
    · exact child_sound h1 h2 sm L (by omega) (by omega) I near C (Dn := Nat.pred (Nat.pred cu)) (by change ((cu - 1 - 1 : ℕ) : ℤ) = _; omega) (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)) rfl rec' h

/-- **The tree of pictures of one beginning is complete, and (8.1) holds in every picture.**  `A` is any chain, read backwards from the front, with the properties `Legal` for its last 34 edges, as long as
its nodes are near (for `lg = 0` all nodes are near); `r` is the number of edges since its last corner. -/
theorem tree_sound {D : Data} (h1 : checkPlans ℓ D = true) (h2 : checkSides ℓ D = true) (h3 : checkTree D = true) (h4 : D.b.near (0, 0)) (A : ℕ → ℤ)
    (L : ∀ j, j < 34 → (∀ i, i ≤ j → D.b.near (nd A i)) → Legal D.b A j) {r T N : ℕ} (C : Class A r T N) :
    ∃ m, m ≤ 34 ∧ (∀ i, i ≤ m → D.b.near (nd A i)) ∧ Solved ℓ D.b A m T N := by
  unfold checkTree at h3
  rw [Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨sm, h3⟩ := h3
  simp only [forcePar_eq, force_eq] at h3
  have near : ∀ i, i ≤ 0 → D.b.near (nd A i) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    exact h4
  refine run_sound h1 h2 sm L C 34 0 _ _ _ _ _ _ _ _ (by omega) ?_ near h3
  refine ⟨by change 8256 = cod (0, 0); decide, by change ((600 : ℕ) : ℤ) = 0 + 600; norm_num, fun v => ?_, fun a ha => ?_, fun h => Or.inl ⟨rfl, by simpa using h⟩,
    Or.inl ⟨rfl, by decide, fun j hj => absurd hj (by omega)⟩⟩
  · rw [bits_spec]
    constructor
    · rintro ⟨q, q1, q2, q3⟩; exact ⟨q, q2, q3, Or.inl q1⟩
    · rintro ⟨q, q2, q3, q1 | ⟨j, j1, j2⟩ | ⟨j, j1, -⟩⟩
      · exact ⟨q, q1, q2, q3⟩
      · obtain rfl : j = 0 := by omega
        refine ⟨q, ?_, q2, q3⟩
        rw [j2]
        unfold Beg.known
        rw [List.mem_filter]
        refine ⟨List.mem_append_left _ ?_, decide_eq_true h4⟩
        have := mem_nodes D.b.path (0, 0) 0 (by omega)
        rwa [node_zero] at this
      · omega
  · obtain rfl : a = 0 := by omega
    change look 26 9838656 0 = cod (0, 0) + 16384 * ((0 : ℤ) + 600).toNat
    decide

theorem Checked.decided {D : Data} (h : Checked ℓ D) : Decided ℓ D.b := fun A L _ _ _ C => tree_sound h.1 h.2.1 h.2.2.1 (of_decide_eq_true h.2.2.2) A L C

end KagomeFront.Pic.Gen
