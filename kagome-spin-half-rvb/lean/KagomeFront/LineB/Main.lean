/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.Cheap
import KagomeFront.LineB.NoCut
import KagomeFront.ReduceMain

/-! # Lemmas 8.3, 8.4 and 8.5 for every line

`channelG` (8.3), `solved_up` (8.4), `beginnings_of` (8.5): as in `ReduceStrip`, `ReduceMain`, with the line as a parameter; the geometry is taken from the files for line A, which do not use its numbers.
 -/

namespace KagomeFront.Pic.Gen

open Cost

variable {ℓ : Line}

theorem new_old (F : ℓ.Full) (kd : ℕ) (last : Bool) (i : ℕ) (R : List ℕ) (k : ℕ) (h1 : 1 ≤ k) (hk : k < R.length) (h6 : 6 ≤ R.getD k 0) : newCost ℓ kd last 0 (raise k (2 * i) R) = newCost ℓ kd last 0 R + i * ℓ.h := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  cases R with
  | nil => simp at hk
  | cons L R =>
    have hk : k < R.length := by simpa using hk
    have hR : R ≠ [] := by rintro rfl; simp at hk
    rw [raise_tail, new_cons, new_cons]
    simp only [Nat.zero_sub]
    rw [rest_old F.toGood last i R k hk (by simpa using h6)]
    have e1 : (raise k (2 * i) R).isEmpty = false := by rw [List.isEmpty_eq_false_iff]; exact raise_ne _ _ _
    have e2 : R.isEmpty = false := by rw [List.isEmpty_eq_false_iff]; exact hR
    rw [e1, e2]; omega

/-- **A plan of the test gives a plan for the true lengths** (Lemma 8.4). -/
theorem plan_up (F : ℓ.Full) {last : Bool} {r : List ℕ} (pre : Pre r) {L₀ M₀ i₁ i₂ : ℕ} (hL : 9 ≤ L₀) (hM : 1 ≤ i₂ → 6 ≤ M₀) {A : ℕ → ℤ} {m T N i c kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (hN : N ≤ 3) (hi : i < 6)
    (lines : ∀ j, j < m → A j ≠ out A j → nd A j + u (A j) ∉ (LongB last r L₀ (tl M₀)).known) (h : Plan ℓ (LongB last r L₀ (tl M₀)) A m T N i c kd P d R) :
    ∃ c' R', c' ≤ c + (i₁ + i₂) * ℓ.h ∧ Plan ℓ (TrueB last r (L₀ + 2 * i₁) (tl (M₀ + 2 * i₂))) A m T N i c' kd P d R' := by
  obtain ⟨l1, l2, l3⟩ := h.long (by simp)
  have l1 : 1 ≤ d + ((r.length + 1 : ℕ) : ℤ) := l1
  obtain ⟨j, hj⟩ : ∃ j : ℕ, d - j = er r := ⟨(d + r.length).toNat, by unfold er; push_cast at l1; omega⟩
  have pl : (LongB last r L₀ (tl M₀)).place d = j + 1 := by
    unfold Beg.place; rw [if_neg (by simp)]; unfold er at hj; change (d + ((r.length + 1 : ℕ) : ℤ)).toNat = _; push_cast; omega
  rw [pl] at l2 l3
  simp only [Nat.add_sub_cancel] at l2 l3
  have f0 : Fits last (dirs 0 (r ++ L₀ :: tl M₀)) P (dirs d R) := h.fits
  have hfirst := h.first
  obtain ⟨B, m₀, μ, Z, b1, b2, b3, b4, b5, b6, b7⟩ := decomp (by omega) f0 hfirst hj
  -- the plans with other lengths of the two long rays
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ → List ℕ, ∀ x y, G x y = if M₀ = 0 then B ++ x :: Z else B ++ x :: y :: Z := ⟨_, fun _ _ => rfl⟩
  have hR : R = G m₀ μ := by
    rw [hG]; split_ifs with M0
    · exact (b3 M0).2
    · exact (b4 (by omega)).2
  have i20 : M₀ = 0 → i₂ = 0 := fun h => by by_contra h'; have := hM (by omega); omega
  have dG : ∀ x y, (M₀ = 0 → y = 0) → dirs d (G x y) = dirs d B ++ (List.replicate x (er r) ++ List.replicate y (er r - 1)) := by
    intro x y hy
    rw [hG, b7]; split_ifs with M0
    · rw [hy M0]; rfl
    · rfl
  have μ0 : M₀ = 0 → μ = 0 := fun h => (b3 h).1
  have rG : ∀ x y q, raise j q (G x y) = G (x + q) y := by
    intro x y q
    rw [hG, hG]; split_ifs <;> rw [← b1, raise_mid]
  have f1 := l3 (2 * i₁)
  rw [raise_mid, hR, rG, dirs_form, dG _ _ μ0] at f1
  have N0 := dG m₀ μ μ0
  rw [← hR] at N0
  rw [dirs_form, N0] at f0
  have tB : R.take j = B := by rw [hR, hG]; split_ifs <;> rw [← b1, List.take_left]
  rw [tB] at l2
  have near : ∀ t, t ≤ (dirs d B).length → cX r (node P (dirs d B) t) < L₀ ∧ cS r (node P (dirs d B) t) < L₀ := fun t ht => (near_long last r L₀ (tl M₀) _).1 (l2 _ (mem_nodes _ _ _ ht))
  have hd0 : (dirs d R).getD 0 0 = d := (head_dirs hfirst d).2
  generalize hX : dirs d B = X at *
  generalize hp : node P X X.length = p at *
  have eF : ∀ k, k ≤ L₀ → node (0, 0) (dirs 0 r ++ (List.replicate L₀ (er r) ++ List.replicate M₀ (er r - 1))) ((dirs 0 r).length + k) = orgR r + ku k (er r) := fun k hk => on_ray hk
  have endF : ∀ L M : ℕ, node (0, 0) (dirs 0 r ++ (List.replicate L (er r) ++ List.replicate M (er r - 1))) (dirs 0 r ++ (List.replicate L (er r) ++ List.replicate M (er r - 1))).length =
      orgR r + ku L (er r) + ku M (er r - 1) := by
    intro L M
    rw [len_f, node_c le_rfl, ← lastNode_eq]; rfl
  have endN : ∀ x y : ℕ, node P (X ++ (List.replicate x (er r) ++ List.replicate y (er r - 1))) (X ++ (List.replicate x (er r) ++ List.replicate y (er r - 1))).length = p + ku x (er r) + ku y (er r - 1) := by
    intro x y
    rw [len_f, node_c le_rfl, hp]
  have c0 : cX r (orgR r) = 0 ∧ cS r (orgR r) = 0 ∧ cY r (orgR r) = 0 := by unfold cX cS cY; omega
  -- the parallel ray is on or left of the long ray
  have yp : 0 ≤ cY r p := by
    have := f0.beta X.length (dirs 0 r).length (by rw [len_f]; omega) (by rw [len_f]; omega) (by
      have h1 := dir_ray (r := r) (L := L₀) (W := List.replicate M₀ (er r - 1)) (k := 0) (by omega)
      rw [Nat.add_zero] at h1
      rw [h1]
      rcases getD_mem_dir (X := X) (m := m₀) (n := μ) (e := er r) (t := X.length) (by rw [len_f]; omega) with k | k | k
      · omega
      · exact k.2.2
      · omega)
    have h1 := dir_ray (r := r) (L := L₀) (W := List.replicate M₀ (er r - 1)) (k := 0) (by omega)
    have h2 := eF 0 (by omega)
    rw [Nat.add_zero] at h1 h2
    rw [h1, h2, ku_zero, node_a le_rfl, hp] at this
    unfold cY; omega
  have lastd : (dirs 0 r ++ (List.replicate L₀ (er r) ++ List.replicate M₀ (er r - 1))).getD ((dirs 0 r ++ (List.replicate L₀ (er r) ++ List.replicate M₀ (er r - 1))).length - 1) 0 = if M₀ = 0 then er r else er r - 1 := by
    rw [len_f]
    rcases getD_mem_dir (X := dirs 0 r) (m := L₀) (n := M₀) (e := er r) (t := (dirs 0 r).length + L₀ + M₀ - 1) (by rw [len_f]; omega) with k | k | k
    · omega
    · rw [k.2.2, if_pos (by omega)]
    · rw [k.2.2, if_neg (by omega)]
  have kF := c_ku r (orgR r) L₀ M₀
  have kN := c_ku r p m₀ μ
  -- the end of the next ray
  have hμ : 1 ≤ M₀ → M₀ ≤ μ := by
    intro M1
    have e1 : cY r (p + ku m₀ (er r) + ku μ (er r - 1)) = cY r (orgR r + ku L₀ (er r) + ku M₀ (er r - 1)) := by
      cases last with
      | false => rw [← endN, ← endF, f0.arrive rfl]
      | true =>
        have := (f0.target rfl).1
        rw [lastd, if_neg (by omega), endN, endF, adv_opp, adv_opp] at this
        unfold cY; omega
    omega
  -- the corner behind the parallel ray
  have hc : (L₀ : ℤ) ≤ cS r p + m₀ := by
    by_cases M0 : M₀ = 0
    · have μ1 := μ0 M0
      have e1 : cX r (p + ku m₀ (er r) + ku μ (er r - 1)) = cX r (orgR r + ku L₀ (er r) + ku M₀ (er r - 1)) := by
        cases last with
        | false => rw [← endN, ← endF, f0.arrive rfl]
        | true =>
          have := (f0.target rfl).1
          rw [lastd, if_pos M0, endN, endF] at this
          unfold cX; omega
      have := cS_sum r p
      omega
    · have μ1 := (b4 (by omega)).1
      have h1 : (dirs 0 r ++ (List.replicate L₀ (er r) ++ List.replicate M₀ (er r - 1))).getD ((dirs 0 r).length + L₀) 0 = er r - 1 := by
        rcases getD_mem_dir (X := dirs 0 r) (m := L₀) (n := M₀) (e := er r) (t := (dirs 0 r).length + L₀) (by rw [len_f]; omega) with k | k | k
        · omega
        · omega
        · exact k.2.2
      have := f0.beta (X.length + m₀) ((dirs 0 r).length + L₀) (by rw [len_f]; omega) (by rw [len_f]; omega) (by
        rw [h1]
        rcases getD_mem_dir (X := X) (m := m₀) (n := μ) (e := er r) (t := X.length + m₀) (by rw [len_f]; omega) with k | k | k
        · omega
        · omega
        · exact k.2.2)
      rw [h1, eF L₀ le_rfl, node_b le_rfl, hp, show er r - 1 + 2 = er r + 1 by ring] at this
      have k1 := c_ku r (orgR r) L₀ 0
      have k2 := c_ku r p m₀ 0
      rw [ku_zero] at k1 k2
      rw [ku_zero] at this
      unfold cS at k1 k2 c0 ⊢
      omega
  have fin : Fits last (dirs 0 (r ++ (L₀ + 2 * i₁) :: tl (M₀ + 2 * i₂))) P (dirs d (G (m₀ + 2 * i₁) (μ + 2 * i₂))) := by
    rw [dirs_form, dG _ _ (fun h => by rw [μ0 h, i20 h])]
    by_cases M0 : M₀ = 0
    · rw [i20 M0]; exact f1
    · rw [← List.append_assoc, ← List.append_assoc] at f1 ⊢
      have lx : (X ++ List.replicate (m₀ + 2 * i₁) (er r)).length = X.length + (m₀ + 2 * i₁) := by simp
      have lz : (dirs 0 r ++ List.replicate (L₀ + 2 * i₁) (er r)).length = (dirs 0 r).length + (L₀ + 2 * i₁) := by simp
      refine ext_ray (2 * i₂) f1 (by omega) (b4 (by omega)).1 ?_ ?_ ?_
      · intro t ht
        rcases Nat.lt_or_ge t X.length with c' | c'
        · rw [getD_left _ _ c']; have := b5 t c'; omega
        · rw [getD_rep_end c' (by omega)]; omega
      · intro t ht
        rcases Nat.lt_or_ge t (dirs 0 r).length with c' | c'
        · rw [getD_left _ _ c']; have := dirs_gt r 0 t c'; unfold er; omega
        · rw [getD_rep_end c' (by omega)]; omega
      · rintro rfl t ht
        have a0 := f1.arrive rfl
        rw [List.append_assoc, List.append_assoc, endN, endF] at a0
        have a1 := c_ku r p (m₀ + 2 * i₁) μ
        have a2 := c_ku r (orgR r) (L₀ + 2 * i₁) M₀
        rw [a0] at a1
        have a3 := c_ku r (orgR r) (L₀ + 2 * i₁) 0
        have μ1 := (b4 (by omega)).1
        rw [show er r - 1 + 1 = er r by ring, lz, node_rep_end le_rfl, ← lastNode_eq]
        change _ < advance (er r) (orgR r + ku (L₀ + 2 * i₁) (er r)) + _
        rw [ku_zero] at a3
        have key : cX r (node P (X ++ List.replicate (m₀ + 2 * i₁) (er r)) t) < cX r (orgR r + ku (L₀ + 2 * i₁) (er r)) + M₀ := by
          rcases Nat.lt_or_ge X.length t with c' | c'
          · obtain ⟨k, rfl⟩ : ∃ k, t = X.length + k := ⟨t - X.length, by omega⟩
            rw [node_rep_end (by omega), hp]
            have a4 := c_ku r p k 0
            rw [ku_zero] at a4
            omega
          · rw [node_append_left _ _ _ _ c']
            have := near t c'
            omega
        unfold cX at key
        omega
  -- the cost
  have jR : j < R.length := by rw [hR, hG]; split_ifs <;> simp <;> omega
  have cost0 : newCost ℓ kd last (j + 1) R = c := by have := h.cost_eq; rw [pl] at this; exact this
  have cost1 := new_long F.toGood kd last i₁ R j jR
  rw [cost0, hR, rG] at cost1
  have cost2 : newCost ℓ kd last 0 (G (m₀ + 2 * i₁) (μ + 2 * i₂)) = newCost ℓ kd last 0 (G (m₀ + 2 * i₁) μ) + i₂ * ℓ.h := by
    rcases Nat.eq_zero_or_pos i₂ with h0 | h0
    · rw [h0]; simp
    · have M6 := hM h0
      have := new_old F kd last i₂ (G (m₀ + 2 * i₁) μ) (j + 1) (by omega) (by rw [hG, if_neg (by omega)]; simp; omega) (by
        rw [hG, if_neg (by omega), show B ++ (m₀ + 2 * i₁) :: μ :: Z = (B ++ [m₀ + 2 * i₁]) ++ μ :: Z by simp, ← b1]
        have : (B ++ [m₀ + 2 * i₁]).length = B.length + 1 := by simp
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by omega)]
        simp; have := hμ (by omega); omega)
      rw [← this]
      congr 1
      rw [hG, hG, if_neg (by omega), if_neg (by omega), show B ++ (m₀ + 2 * i₁) :: μ :: Z = (B ++ [m₀ + 2 * i₁]) ++ μ :: Z by simp,
        show j + 1 = (B ++ [m₀ + 2 * i₁]).length by simp; omega, raise_mid]
      simp
  have hg : (TrueB last r (L₀ + 2 * i₁) (tl (M₀ + 2 * i₂))).g = (LongB last r L₀ (tl M₀)).g ∧ ((M₀ = 0 ∧ (LongB last r L₀ (tl M₀)).g - 1 = er r - 1) ∨ (LongB last r L₀ (tl M₀)).g - 1 = er r - 2) := by
    unfold Beg.g er tl
    by_cases M0 : M₀ = 0
    · rw [i20 M0, M0]; constructor
      · simp
      · left; exact ⟨rfl, by simp⟩
    · rw [if_neg M0, if_neg (by omega)]; constructor
      · simp
      · right; simp; ring
  refine ⟨newCost ℓ kd last 0 (G (m₀ + 2 * i₁) (μ + 2 * i₂)), G (m₀ + 2 * i₁) (μ + 2 * i₂), by rw [cost2, Nat.add_mul]; omega, ?_⟩
  refine ⟨fin, ?_, ?_, rfl, fun h => absurd rfl h, ?_, ?_⟩
  · rw [hR, hG] at hfirst
    rw [hG]
    cases B with
    | nil => split_ifs <;> simp <;> omega
    | cons x B => split_ifs at hfirst ⊢ <;> simpa using hfirst
  · have tw := h.two
    rw [hR, hG] at tw
    rw [hG]
    intro q hq
    cases B with
    | nil =>
      split_ifs at tw hq with M0
      · exact tw q (by simpa using hq)
      · simp only [List.nil_append, List.tail_cons, List.mem_cons] at tw hq
        rcases hq with rfl | hq
        · have := tw μ (Or.inl rfl); omega
        · exact tw q (Or.inr hq)
    | cons x B =>
      split_ifs at tw hq with M0
      · simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_cons] at tw hq
        rcases hq with hq | rfl | hq
        · exact tw q (Or.inl hq)
        · have := tw m₀ (Or.inr (Or.inl rfl)); omega
        · exact tw q (Or.inr (Or.inr hq))
      · simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_cons] at tw hq
        rcases hq with hq | rfl | rfl | hq
        · exact tw q (Or.inl hq)
        · have := tw m₀ (Or.inr (Or.inl rfl)); omega
        · have := tw μ (Or.inr (Or.inr (Or.inl rfl))); omega
        · exact tw q (Or.inr (Or.inr (Or.inr hq)))
  · rcases h.start with s | ⟨s1, j', s2, s3, s4, s5, s6⟩ | s
    · exact Or.inl s
    · refine Or.inr (Or.inl ⟨s1, j', s2, s3, s4, s5, ?_⟩)
      rintro (k | k)
      · refine s6 (Or.inl (known_up pre hL (by omega) (tl_len _) k ?_))
        by_cases nr : (LongB last r L₀ (tl M₀)).near (P + u d)
        · exact Or.inl nr
        · right
          rw [near_long] at nr
          have e1 : node P (dirs d R) 1 = P + u d := by rw [node_succ _ _ _ (by rw [N0, len_f]; omega), hd0, node_zero]
          rcases Nat.eq_zero_or_pos j with j0 | j0
          · have B0 : B = [] := List.length_eq_zero_iff.1 (by omega)
            rw [B0] at hX
            have X0 : X = [] := hX.symm
            have pP : p = P := by rw [← hp, X0]; rfl
            have de : d = er r := by rw [← hj, j0]; simp
            rw [de] at nr ⊢
            have cu := c_u r P
            have nP := near 0 (by omega)
            rw [node_zero] at nP
            have ss := cS_sum r P
            rw [pP] at yp
            rw [cu.2.2.1]
            by_contra hy
            have y0 : cY r P = 0 := by omega
            refine lines j' s2 (by omega) ?_
            rw [← s5]
            have : P = orgR r + ku (L₀ - 1) (er r) := by
              have cc := coords (r := r) (L₀ - 1)
              apply point_eq (e := er r)
              · have : cX r P = cX r (orgR r + ku (L₀ - 1) (er r)) := by rw [cc.1]; omega
                unfold cX at this; omega
              · have : cY r P = cY r (orgR r + ku (L₀ - 1) (er r)) := by rw [cc.2.2]; omega
                unfold cY at this; omega
            rw [mem_known, near_long]
            refine ⟨Or.inl ?_, nP⟩
            rw [path_long, mem_nodes_iff]
            exact ⟨(dirs 0 r).length + (L₀ - 1), by simp; omega, by rw [on_ray (by omega)]; exact this⟩
          · exfalso
            have := near 1 (b6 j0)
            rw [N0, node_a (b6 j0)] at e1
            rw [e1] at this
            exact nr this
      · exact s6 (Or.inr k)
    · exact Or.inr (Or.inr s)
  · obtain ⟨al1, al2⟩ := h.alive
    refine ⟨?_, al2⟩
    rw [hg.1, dG _ _ (fun h => by rw [μ0 h, i20 h])]
    rw [N0] at al1
    refine alive_up pre b2 (by omega) b5 (by rw [hp]; omega) (by split_ifs <;> omega) hi ?_ al1
    rcases hg.2 with ⟨k1, k2⟩ | k2
    · left; exact ⟨by rw [μ0 k1, i20 k1], k2⟩
    · right; exact k2

end KagomeFront.Pic.Gen

namespace KagomeFront.Board

open Pic Cost

variable {ℓ : Gen.Line} {B : Board}

/-- all parts together: one plan for every lost step -/
theorem assembleG (F : ℓ.Full) {la : Bool} {K r R : List ℕ} {ds : List ℤ} {y T N c : ℕ} {d : ℤ} (pre : Pre r) (hy : B.a ≤ y) (hyo : y ≤ B.o) (hT : T = 0 ∨ T = 1) (hN : N ≤ 3) (hR : dirs d R = ds) (h1 : 1 ≤ R.headD 0) (h2 : ∀ q ∈ R.tail, 2 ≤ q)
    (fit : Fits la (dirs 0 K) (B.turned.p y) ds) (side : B.turned.D y < ds.getD 0 0 ∧ ds.getD 0 0 ≤ B.turned.D y + 3) (hd : ∀ t, t < ds.length → ds.getD t 0 = er r ∨ ds.getD t 0 = er r - 1)
    (hs : 7 ≤ cS r (B.turned.p y)) (hc : Gen.newCost ℓ 0 la 0 R = c) (cost : ¬ (unitK ⟨la, K, 0⟩ N = 3 ∧ N = 1) → c + ℓ.allow ≤ Gen.oldCost ℓ ⟨la, K, 0⟩ T N)
    (one : T = 1 → N = 0 → K.headD 0 ≠ 1 ∨ Beg.lone ⟨la, K, 0⟩ = true) : Gen.SolvedR ℓ 0 ⟨la, K, 0⟩ B.back (B.o - B.a) T N := by
  have hd0 : ds.getD 0 0 = d := by rw [← hR]; exact (head_dirs h1 d).2
  rw [hd0] at side
  refine Gen.solved_const F hT hN (c := c) (kd := 0) (P := B.turned.p y) (d := d) (R := R) (fun i hi => ?_) cost one
  have al := alive_far pre hd hs (c := if T = 1 then N else 3) (i := i) (by split_ifs <;> omega) hi (Beg.g ⟨la, K, 0⟩ - 1)
  refine ⟨by rw [hR]; exact fit, h1, h2, ?_, fun h => absurd rfl h, Or.inl ⟨rfl, B.o - y, by omega, ?_, ?_⟩, ?_⟩
  · rw [← hc]; rfl
  · rw [nd_turned B _ (by omega), show B.o - (B.o - y) = y by omega]
  · rw [out_turned B (by omega), show B.o - (B.o - y) = y by omega]; exact side
  · rw [hR]; exact ⟨al.1, fun _ => al.2⟩

/-- **Lemma 8.3 (channel), every line.** -/
theorem channelG (F : ℓ.Full) {r : List ℕ} {L : ℕ} {q : List ℕ} (pre : Pre r) (hL9 : 9 ≤ L) (hl : B.Rays (r ++ L :: q)) (tf : B.TipsFree) (hL : Lengths (r ++ L :: q)) (hao : B.a < B.o)
    (far : ∀ j, j < B.o - B.a → Far ⟨true, r ++ L :: q, 0⟩ B.back j) {r₀ T N : ℕ} (C : B.Cls r₀ T N)
    (cheap : ((Gen.oldCost ℓ ⟨true, r ++ L :: q, 0⟩ T N + 14 * ℓ.eta : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)))
    (str : ∃ i, B.a ≤ i ∧ i ≤ B.o ∧ InStrip r L (B.turned.p i)) :
    ∃ k, 1 ≤ k ∧ k ≤ (r ++ L :: q).length ∧ (k = (r ++ L :: q).length ∨ 2 ≤ k ∨ 6 ≤ (r ++ L :: q).headD 0) ∧ Gen.SolvedR ℓ 0 ⟨decide (k = (r ++ L :: q).length), (r ++ L :: q).take k, 0⟩ B.back (B.o - B.a) T N := by
  have wide : 2 ≤ r.length + 1 ∨ 6 ≤ (r ++ L :: q).headD 0 := by
    cases r with
    | nil => right; simp only [List.nil_append, List.headD_cons]; omega
    | cons a r => left; simp only [List.length_cons]; omega
  have hT := C.type
  have hN := C.le
  have hn := hl.1
  have ho := B.o_lt
  have hrp := pre.pos
  -- the cost of the old plan bounds its length
  have cheap' : (B.n : ℤ) - B.o ≤ advance B.gt (B.turned.p B.n) - advance B.gt (B.turned.p B.a) := by
    have h1 := Gen.old_ge F ⟨true, r ++ L :: q, 0⟩ (N := N) hT (lengths_two hL)
    have h2 := dirs_length (r ++ L :: q) 0
    rw [hn] at h2
    simp only at h1
    rw [← h2] at h1
    rw [turned_adv, turned_adv]
    have := Gen.slack F (k := 0) h1 cheap
    omega
  have one0 : T = 1 → N = 0 → (r ++ L :: q).headD 0 ≠ 1 ∨ Beg.lone ⟨true, r ++ L :: q, 0⟩ = true := by
    intro t1 n0
    obtain ⟨hr₀, C⟩ : r₀ < B.o - B.a ∧ Class B.back r₀ T N := by
      rcases C with C | ⟨c1, -, -, c4⟩
      · exact C
      · omega
    have r0 : r₀ = 0 := by have := C.N; omega
    subst r0
    have a0 : B.back 0 = 1 := by
      have := C.T
      rw [t1] at this
      by_contra c
      rw [if_neg c] at this; omega
    exact ((far 0 hr₀).two (by rw [a0]; rfl)).1 rfl
  obtain ⟨y, hy, hyo, ⟨y1, y2, y3, y4⟩, max⟩ := extreme str
  have hs0 : cS r (B.turned.p B.o) ≤ 6 := by
    rw [B.turned_front]
    have := (pre.node 0 (by omega)).2
    rwa [node_zero] at this
  have hyo : y < B.o := by
    rcases Nat.lt_or_ge y B.o with c | c
    · exact c
    · rw [show y = B.o by omega] at y3; omega
  have cf := chain_far hl hL hao far
  have xs := cS_sum r (B.turned.p y)
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = cY r (B.turned.p y) := ⟨(cY r (B.turned.p y)).toNat, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = cS r (B.turned.p y) := ⟨(cS r (B.turned.p y)).toNat, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ, L = s + u := ⟨L - s, by omega⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, s = b + D := ⟨s - b, by omega⟩
  have hP : B.turned.p y + ku u (er r) + ku b (er r - 1) = orgR r + ku L (er r) := by
    have k1 := c_ku r (B.turned.p y) u b
    have k2 := coords (r := r) L
    apply point_eq (e := er r)
    · have : cX r (B.turned.p y + ku u (er r) + ku b (er r - 1)) = cX r (orgR r + ku L (er r)) := by rw [k1.1, k2.1]; omega
      unfold cX at this; omega
    · have : cY r (B.turned.p y + ku u (er r) + ku b (er r - 1)) = cY r (orgR r + ku L (er r)) := by rw [k1.2.2, k2.2.2]; omega
      unfold cY at this; omega
  cases q with
  | nil =>
    have hg : B.gt = er r := by have := gt_eq hl hL; rw [this]; unfold er; simp
    have hpn : B.turned.p B.n = orgR r + ku L (er r) := by
      rw [plan_end hl, lastNode_eq]
      have := dirs_form r L 0
      simp only [tl, if_true, List.replicate_zero, List.append_nil] at this
      rw [this, List.length_append, List.length_replicate, node_rep_end le_rfl, ← org_node]
    have hv : 8 ≤ u + b := by
      have h1 := cf.1 y hyo
      have h2 := (coords (r := r) L).1
      rw [hg, hpn] at h1
      unfold cX at h2 xs; omega
    have fit := fit_last (P := B.turned.p y) hrp (show 1 ≤ L by omega) (show 1 ≤ u + b by omega) (by push_cast; omega) (by omega)
    have nN : ∀ t, t ≤ u + b → node (B.turned.p y) (List.replicate (u + b) (er r)) t = B.turned.p y + ku t (er r) := fun t ht => node_replicate _ _ _ _ ht
    have cN : ∀ t : ℕ, cX r (B.turned.p y + ku t (er r)) = cX r (B.turned.p y) + t ∧ cS r (B.turned.p y + ku t (er r)) = cS r (B.turned.p y) + t ∧ cY r (B.turned.p y + ku t (er r)) = cY r (B.turned.p y) := by
      intro t
      have := c_ku r (B.turned.p y) t 0
      rw [ku_zero] at this
      refine ⟨by omega, this.2.1, by omega⟩
    have side := leaves hl hL hao far tf cheap' (la := true) (F := dirs 0 (r ++ [L])) (ds := List.replicate (u + b) (er r)) (List.prefix_refl _) (by simp) hy hyo fit
      (by have h2 := dirs_length (r ++ [L]) 0; rw [h2]; simp; omega) (by
        intro t t1 t2 i i1 i2 heq
        rw [List.length_replicate] at t2
        rw [nN t t2] at heq
        have k := cN t
        rw [← heq] at k
        rcases Nat.lt_or_ge i B.o with c | c
        · have h1 := cf.1 i c
          have h2 := (coords (r := r) L).1
          have h3 : cX r (B.turned.p i) + 8 ≤ L := by rw [hg, hpn] at h1; unfold cX at h2 ⊢; omega
          have := max i i1 i2 ⟨by omega, by omega, by omega, by omega⟩
          omega
        · rw [show i = B.o by omega] at k; omega) (by
        intro t ht
        rw [List.length_replicate] at ht
        refine ⟨y, by omega, ?_⟩
        rw [nN t ht, hg]
        have := (cN t).1
        unfold cX at this; omega) (fun h => by simp at h)
    refine ⟨r.length + 1, by omega, by simp, Or.inr wide, ?_⟩
    rw [show decide (r.length + 1 = (r ++ [L]).length) = true by simp, List.take_of_length_le (by simp)]
    refine assembleG F (d := er r) (R := [u + b]) (ds := List.replicate (u + b) (er r)) (c := Gen.firstCost ℓ 0 true (u + b)) pre hy hyo.le hT hN (by simp [dirs]) (by simp; omega) (by simp) fit side.2
      (fun t ht => Or.inl (getD_replicate' _ (by simpa using ht))) y3 (Gen.newCost_B _) (fun _ => Gen.old_last F hT hN (show L = u + b + D by omega) (by omega) (by omega)) one0
  | cons M q =>
    obtain ⟨M2, M7⟩ := rest_last (lengths_drop hL)
    obtain ⟨la, hla⟩ : ∃ la : Bool, la = decide (q = []) := ⟨_, rfl⟩
    have split : r ++ L :: M :: q = (r ++ [L, M]) ++ q := by simp
    have pf : dirs 0 (r ++ L :: M :: q) = dirs 0 (r ++ [L, M]) ++ dirs (0 - ((r ++ [L, M]).length : ℤ)) q := by rw [split, dirs_append]
    have hF : dirs 0 (r ++ [L, M]) <+: dirs 0 (r ++ L :: M :: q) := ⟨_, pf.symm⟩
    have hFl : (dirs 0 (r ++ [L, M])).length = (dirs 0 r).length + L + M := by rw [dirs_length, dirs_length]; simp; omega
    have hF0 : 0 < (dirs 0 (r ++ [L, M])).length := by omega
    have form : dirs 0 (r ++ [L, M]) = dirs 0 r ++ (List.replicate L (er r) ++ List.replicate M (er r - 1)) := by
      have := dirs_form r L M
      unfold tl at this
      rwa [if_neg (by omega)] at this
    have hlt : (dirs 0 r).length + L + M ≤ B.n - B.o ∧ (la = false → (dirs 0 r).length + L + M < B.n - B.o) := by
      have h1 : (dirs 0 (r ++ L :: M :: q)).length = (dirs 0 (r ++ [L, M])).length + q.sum := by rw [pf, List.length_append, dirs_length (l := q)]
      refine ⟨by omega, fun h => ?_⟩
      have hq : q ≠ [] := by rw [h] at hla; simpa using hla.symm
      obtain ⟨x, q', rfl⟩ := List.exists_cons_of_ne_nil hq
      have := (lengths_pos hL).2 x (by simp)
      simp only [List.sum_cons] at h1
      omega
    -- the nodes of the old plan on the next ray
    have eF : ∀ k, k ≤ M → B.turned.p (B.o + ((dirs 0 r).length + L + k)) = orgR r + ku L (er r) + ku k (er r - 1) := by
      intro k hk
      have : B.turned.p (B.o + ((dirs 0 r).length + L + k)) = node (0, 0) (dirs 0 (r ++ [L, M])) ((dirs 0 r).length + L + k) := (setting hl hF hF0).node_F _ (by omega)
      rw [form, node_c hk, ← org_node] at this
      exact this
    have eN : ∀ k, k ≤ M → B.turned.p y + ku u (er r) + ku (b + k) (er r - 1) = B.turned.p (B.o + ((dirs 0 r).length + L + k)) := by
      intro k hk
      rw [eF k hk, ← hP, ku_add]
    have fit := fit_first la hrp (show 1 ≤ L by omega) (show 1 ≤ M by omega) hP
    have cA : ∀ t : ℕ, cS r (B.turned.p y + ku t (er r)) = cS r (B.turned.p y) + t ∧ cY r (B.turned.p y + ku t (er r)) = cY r (B.turned.p y) := by
      intro t
      have := c_ku r (B.turned.p y) t 0
      rw [ku_zero] at this
      exact ⟨this.2.1, by omega⟩
    have cB := fun k : ℕ => c_ku r (B.turned.p y) u k
    obtain ⟨s1, s2, s3, s4⟩ := signs B.gt (er r)
    have aA : ∀ t : ℕ, advance B.gt (B.turned.p y + ku t (er r)) = advance B.gt (B.turned.p y) + t * adv B.gt (ux (er r)) (uy (er r)) := fun t => advance_ku _ _ _ _
    have aB : ∀ k : ℕ, advance B.gt (B.turned.p y + ku u (er r) + ku k (er r - 1)) = advance B.gt (B.turned.p y) + u * adv B.gt (ux (er r)) (uy (er r)) + k * adv B.gt (ux (er r - 1)) (uy (er r - 1)) :=
      fun k => by rw [advance_ku, advance_ku]
    have e0 := eN 0 (by omega)
    rw [Nat.add_zero, Nat.add_zero] at e0
    have a0 := aB b
    rw [e0] at a0
    generalize adv B.gt (ux (er r)) (uy (er r)) = α at *
    generalize adv B.gt (ux (er r - 1)) (uy (er r - 1)) = β at *
    have side := leaves hl hL hao far tf cheap' (la := la) (F := dirs 0 (r ++ [L, M])) (ds := List.replicate u (er r) ++ List.replicate (b + M) (er r - 1)) hF (by
        split_ifs with h
        · rw [h] at hla
          have : q = [] := by simpa using hla.symm
          rw [this]
        · have := hlt.2 (by simpa using h); omega) hy hyo fit (by rw [two_len]; omega) (by
        intro t t1 t2 i i1 i2 heq
        rw [two_len] at t2
        rcases Nat.lt_or_ge u t with c | c
        · obtain ⟨k, rfl⟩ : ∃ k, t = u + k := ⟨t - u, by omega⟩
          rw [two_b (by omega)] at heq
          rcases Nat.lt_or_ge k b with c' | c'
          · have k1 := cB k
            rw [← heq] at k1
            have := max i i1 i2 ⟨by omega, by omega, by omega, by omega⟩
            omega
          · obtain ⟨j, rfl⟩ : ∃ j, k = b + j := ⟨k - b, by omega⟩
            rw [eN j (by omega)] at heq
            have := B.turned.index_eq (by omega) (by omega) heq
            omega
        · rw [two_a c] at heq
          have k1 := cA t
          rw [← heq] at k1
          have := max i i1 i2 ⟨by omega, by omega, by omega, by omega⟩
          omega) (by
        intro t t2
        rw [two_len] at t2
        rcases Nat.lt_or_ge u t with c | c
        · obtain ⟨k, rfl⟩ : ∃ k, t = u + k := ⟨t - u, by omega⟩
          rw [two_b (by omega)]
          rcases Nat.lt_or_ge k b with c' | c'
          · rw [aB k]
            rcases s2 with h | h | h
            · exact ⟨B.o + ((dirs 0 r).length + L), by omega, le_of_eq (by rw [a0, h]; ring)⟩
            · refine ⟨y, by omega, ?_⟩
              rcases s1 with h' | h' | h' <;> rw [h, h'] <;> first | omega | (exfalso; have := s3 h'; omega)
            · refine ⟨B.o + ((dirs 0 r).length + L), by omega, ?_⟩
              rw [a0, h]; omega
          · obtain ⟨j, rfl⟩ : ∃ j, k = b + j := ⟨k - b, by omega⟩
            rw [eN j (by omega)]
            exact ⟨_, by omega, le_rfl⟩
        · rw [two_a c, aA t]
          rcases s1 with h | h | h
          · exact ⟨y, by omega, by rw [h]; omega⟩
          · exact ⟨y, by omega, by rw [h]; omega⟩
          · refine ⟨B.o + ((dirs 0 r).length + L), by omega, ?_⟩
            have := s3 h
            rw [a0, h]
            rcases s2 with h' | h' | h' <;> rw [h'] at this ⊢ <;> omega) (by
        intro lf t t2
        rw [two_len] at t2
        have hlt := hlt.2 lf
        have T1 : ∀ i, i < B.n → advance B.gt (B.turned.p i) < advance B.gt (B.turned.p B.n) := by
          intro i hi
          rw [turned_adv, turned_adv]; have := B.target i hi; omega
        have Ty := T1 y (by omega)
        have T0 := T1 (B.o + ((dirs 0 r).length + L)) (by omega)
        rcases Nat.lt_or_ge u t with c | c
        · obtain ⟨k, rfl⟩ : ∃ k, t = u + k := ⟨t - u, by omega⟩
          rw [two_b (by omega)]
          rcases Nat.lt_or_ge k b with c' | c'
          · rw [aB k]
            rw [a0] at T0
            rcases s2 with h | h | h
            · rw [h] at T0 ⊢; omega
            · rw [h] at T0 ⊢; omega
            · rcases s1 with h' | h' | h'
              · rw [h, h']; omega
              · have := s4 h'; omega
              · rw [h, h']; omega
          · obtain ⟨j, rfl⟩ : ∃ j, k = b + j := ⟨k - b, by omega⟩
            rw [eN j (by omega)]
            exact T1 _ (by omega)
        · rw [two_a c, aA t]
          rw [a0] at T0
          rcases s1 with h | h | h
          · rw [h]; omega
          · have := s4 h
            rw [h] at T0 ⊢
            rcases s2 with h' | h' | h' <;> rw [h'] at this T0 <;> omega
          · rw [h]; omega)
    refine ⟨r.length + 2, by omega, by simp, Or.inr (Or.inl (by omega)), ?_⟩
    have e1 : decide (r.length + 2 = (r ++ L :: M :: q).length) = la := by rw [hla]; cases q <;> simp
    have e2 : (r ++ L :: M :: q).take (r.length + 2) = r ++ [L, M] := by rw [split]; exact List.take_left' (by simp)
    rw [e1, e2]
    refine assembleG F (d := if u = 0 then er r - 1 else er r) (R := if u = 0 then [b + M] else [u, b + M]) (ds := List.replicate u (er r) ++ List.replicate (b + M) (er r - 1)) (c := Gen.newA ℓ la u b M) pre hy hyo.le hT hN ?_ ?_ ?_ fit side.2
      (fun t ht => two_dir ht) y3 (Gen.newCost_A la u b M) (fun hu' => Gen.old_first F hT hN (show L = u + b + D by omega) (by omega) (by omega) M2 (fun h => M7 (by rw [h] at hla; simpa using hla.symm)) (by omega) (by omega) hu') ?_
    · split_ifs with h
      · subst h; simp [dirs]
      · simp [dirs]
    · split_ifs <;> simp <;> omega
    · intro q' hq'
      split_ifs at hq' <;> simp at hq'
      omega
    · intro t1 n0
      left
      cases r with
      | nil => simp; omega
      | cons x r =>
        rcases one0 t1 n0 with h | h
        · simpa using h
        · exfalso; unfold Beg.lone at h; simp at h

end KagomeFront.Board

namespace KagomeFront.Pic.Gen

open Cost

variable {ℓ : Line}

section
variable {A A' : ℕ → ℤ} {b : Beg}

theorem plan_congr {m T N i c kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (h : ∀ i, i < m → A i = A' i) (p : Plan ℓ b A m T N i c kd P d R) : Plan ℓ b A' m T N i c kd P d R := by
  refine ⟨p.fits, p.first, p.two, p.cost_eq, p.long, ?_, p.alive⟩
  rcases p.start with ⟨s1, j, j1, j2, j3⟩ | ⟨s1, j, j1, j2, j3, j4, j5⟩ | ⟨s1, s2, s3, s4, s5, s6⟩
  · refine Or.inl ⟨s1, j, j1, ?_, ?_⟩
    · rw [← nd_congr (fun i hi => h i (by omega))]; exact j2
    · rw [← out_congr (fun i hi => h i (by omega))]; exact j3
  · refine Or.inr (Or.inl ⟨s1, j, j1, ?_, ?_, ?_, fun c => j5 (known_congr (fun i hi => (h i hi).symm) c)⟩)
    · rw [← h j j1, ← out_congr (fun i hi => h i (by omega))]; exact j2
    · rw [← h j j1]; exact j3
    · rw [← h j j1, ← nd_congr (fun i hi => h i (by omega))]; exact j4
  · exact Or.inr (Or.inr ⟨s1, s2, s3, s4, by rw [← nd_congr (fun i hi => h i (by omega))]; exact s5, s6⟩)

theorem solved_congr {m T N : ℕ} (h : ∀ i, i < m → A i = A' i) (s : Solved ℓ b A m T N) : Solved ℓ b A' m T N := by
  rcases s with s | ⟨cs, l1, l2, l3⟩
  · exact Or.inl s
  · exact Or.inr ⟨cs, l1, fun i hi => by obtain ⟨kd, P, d, R, p⟩ := l2 i hi; exact ⟨kd, P, d, R, plan_congr h p⟩, l3⟩

/-- a decided beginning serves for every class of a board, also for a chain without a corner: put a corner of the type `T` behind its end, which is out of sight -/
theorem _root_.KagomeFront.Board.Cls.useG {B : Board} {r T N : ℕ} (C : B.Cls r T N) (far : B.a + 34 ≤ B.o) {Q : (ℕ → ℤ) → ℕ → Prop} (cong : ∀ (A A' : ℕ → ℤ) (m : ℕ), (∀ i, i ≤ m → A i = A' i) → Q A m → Q A' m)
    (leg : ∀ j, j < 34 → Q B.back j)
    (d : ∀ A : ℕ → ℤ, (∀ j, j < 34 → (∀ i, i ≤ j → b.near (nd A i)) → Q A j) → ∀ r T N, Class A r T N → ∃ m, m ≤ 34 ∧ (∀ i, i ≤ m → b.near (nd A i)) ∧ Solved ℓ b A m T N) :
    ∃ m, m ≤ 34 ∧ (∀ i, i ≤ m → b.near (nd B.back i)) ∧ Solved ℓ b B.back m T N := by
  rcases C with ⟨-, C⟩ | ⟨c1, c2, c3, c4⟩
  · exact d B.back (fun j hj _ => leg j hj) r T N C
  · obtain ⟨A, hA⟩ : ∃ A : ℕ → ℤ, ∀ j, A j = if j < r then B.back j else if T = 1 then 1 else -1 := ⟨_, fun _ => rfl⟩
    have e : ∀ j, j < 34 → B.back j = A j := fun j hj => by rw [hA, if_pos (by omega)]
    have ar : A r = if T = 1 then 1 else -1 := by rw [hA, if_neg (lt_irrefl r)]
    obtain ⟨m, m1, m2, m3⟩ := d A (fun j hj _ => cong B.back A j (fun i hi => e i (by omega)) (leg j hj)) r T N
      { straight := fun j hj => by rw [hA, if_pos hj]; exact c2 j hj
        corner := by rw [ar]; split_ifs <;> norm_num
        N := c4
        T := by
          rw [ar]
          by_cases t : T = 1
          · rw [if_pos t, if_pos rfl]; exact t
          · rw [if_neg t, if_neg (by norm_num)]; omega }
    refine ⟨m, m1, fun i hi => ?_, solved_congr (fun i hi => (e i (by omega)).symm) m3⟩
    rw [nd_congr (A' := A) (fun j hj => e j (by omega))]; exact m2 i hi
end

section
variable {la : Bool} {r : List ℕ} {L₀ M₀ i₁ i₂ : ℕ}

theorem old_up (F : ℓ.Full) (h9 : 9 ≤ L₀) (hM : 1 ≤ i₂ → 6 ≤ M₀) {T N : ℕ} (hT : T = 0 ∨ T = 1) :
    oldCost ℓ (TrueB la r (L₀ + 2 * i₁) (tl (M₀ + 2 * i₂))) T N = oldCost ℓ (LongB la r L₀ (tl M₀)) T N + (i₁ + i₂) * ℓ.h := by
  have h1 := old_long F.toGood (LongB la r L₀ (tl M₀)) r.length i₁ T N 0 (by simp) (by simp; omega) hT
  simp only [raise_mid] at h1
  rcases Nat.eq_zero_or_pos i₂ with h0 | h0
  · subst h0; simp only [Nat.mul_zero, Nat.add_zero]; exact h1
  · have M6 := hM h0
    have t1 : tl M₀ = [M₀] := if_neg (by omega)
    have t2 : tl (M₀ + 2 * i₂) = [M₀ + 2 * i₂] := if_neg (by omega)
    have len : (r ++ [L₀ + 2 * i₁]).length = r.length + 1 := by simp
    have h2 := old_long F.toGood (TrueB la r (L₀ + 2 * i₁) (tl M₀)) (r.length + 1) i₂ T N 0 (by rw [t1]; simp) (by
      change 6 ≤ (r ++ (L₀ + 2 * i₁) :: tl M₀).getD (r.length + 1) 0
      rw [t1, show r ++ (L₀ + 2 * i₁) :: [M₀] = (r ++ [L₀ + 2 * i₁]) ++ [M₀] by simp, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by omega)]
      simp; omega) hT
    have e : raise (r.length + 1) (2 * i₂) (r ++ (L₀ + 2 * i₁) :: tl M₀) = r ++ (L₀ + 2 * i₁) :: tl (M₀ + 2 * i₂) := by
      rw [t1, t2, show r ++ (L₀ + 2 * i₁) :: [M₀] = (r ++ [L₀ + 2 * i₁]) ++ [M₀] by simp, ← len, raise_mid]; simp
    simp only [e] at h2
    rw [h2, h1]; ring

/-! The costs of the new plans of one test are bounded, for every line: by (8.1) itself, every probability being at least `10^-24` (`zip_get` has no number of a line) -/

theorem probs_small (G : ℓ.Good) (K : ℕ) : (∀ p ∈ probs (losses ℓ K), 0 < p) ∧ (probs (losses ℓ K)).sum ≤ 10 ^ 24 ∧ full (losses ℓ K) ≤ 10 ^ 24 := by
  have key : ∀ K < 4, (losses ℓ K).length ≤ 6 → (∀ p ∈ probs (losses ℓ K), 0 < p) ∧ (probs (losses ℓ K)).sum ≤ 10 ^ 24 ∧ full (losses ℓ K) ≤ 10 ^ 24 := fun K hK l6 => by
    obtain ⟨h1, -, h3⟩ := G.fair K hK
    have h4 : 10000 ^ (losses ℓ K).length ≤ 10 ^ 24 := (Nat.pow_le_pow_right (by norm_num) l6).trans (by norm_num)
    exact ⟨h3, (Nat.le_add_right _ _).trans (h1.le.trans h4), (Nat.le_add_left _ _).trans (h1.le.trans h4)⟩
  rcases K with _ | _ | _ | K
  · exact key 0 (by omega) (by simp [losses])
  · exact key 1 (by omega) (by simp [losses])
  · exact key 2 (by omega) (by simp [losses])
  · exact key 3 (by omega) (by simp [losses])

theorem mem_le_sum : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum
  | [], x, h => by simp at h
  | a :: l, x, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := mem_le_sum l x h; omega

theorem H_small (w : List ℕ) (K t n k : ℕ) : H w K t n k ≤ w.sum := by
  unfold H
  generalize 24 * K + 12 * t + 3 * min n 3 + min k 4 / 2 = i
  rcases Nat.lt_or_ge i w.length with h | h
  · rw [List.getD_eq_getElem _ _ h]; exact mem_le_sum _ _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]; omega

/-- bound for the costs of all new plans of the test `b` (only its existence is used) -/
def cap (ℓ : Line) (b : Beg) : ℕ := (∑ i ∈ Finset.range 8, oldCost ℓ b (i / 4) (i % 4) + ℓ.w.sum) * 10 ^ 24

theorem Solved.cap (F : ℓ.Full) {b : Beg} {A : ℕ → ℤ} {m T N : ℕ} (hT : T = 0 ∨ T = 1) (hN : N ≤ 3) (h : Solved ℓ b A m T N) : SolvedR ℓ (cap ℓ b) b A m T N := by
  rcases h with h | ⟨cs, h1, h2, h3⟩
  · exact Or.inl h
  · refine Or.inr ⟨cs, h1, h2, fun i hi => ?_, h3⟩
    obtain ⟨p0, p1, p2⟩ := probs_small F.toGood (unitK b N)
    have z := zip_get ℓ.allow _ cs h1 p0 i hi
    have o : oldCost ℓ b T N ≤ ∑ i ∈ Finset.range 8, oldCost ℓ b (i / 4) (i % 4) := by
      have := Finset.single_le_sum (f := fun i => oldCost ℓ b (i / 4) (i % 4)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show 4 * T + N < 8 by omega))
      simpa [show (4 * T + N) / 4 = T by omega, show (4 * T + N) % 4 = N by omega] using this
    have a1 := Nat.mul_le_mul o p1
    have a2 := Nat.mul_le_mul p2 (H_small ℓ.w (unitK b N) T N (if b.lone then 4 else b.l.headD 0 - 1))
    unfold Gen.cap
    rw [Nat.add_mul, Nat.mul_comm ℓ.w.sum]
    omega

/-- **Lemma 8.4, every line**: (8.1) for the lengths in the test gives (8.1) for the true lengths. -/
theorem solved_up (F : ℓ.Full) {C : ℕ} (pre : Pre r) (h9 : 9 ≤ L₀) (hM : 1 ≤ i₂ → 6 ≤ M₀) {A : ℕ → ℤ} {m T N : ℕ} (hT : T = 0 ∨ T = 1) (hN : N ≤ 3)
    (lines : ∀ j, j < m → A j ≠ out A j → nd A j + u (A j) ∉ (LongB la r L₀ (tl M₀)).known) (h : SolvedR ℓ C (LongB la r L₀ (tl M₀)) A m T N) :
    SolvedR ℓ C (TrueB la r (L₀ + 2 * i₁) (tl (M₀ + 2 * i₂))) A m T N := by
  classical
  have eK := unitK_up (la := la) (r := r) (i₁ := i₁) (i₂ := i₂) h9 hM N
  unfold SolvedR at h ⊢
  simp only at h ⊢
  rw [eK]
  rcases h with h | ⟨cs, l1, l2, l4, l3⟩
  · exact Or.inl h
  · right
    have pl := probs_len (ℓ := ℓ) (unitK (LongB la r L₀ (tl M₀)) N)
    generalize hps : probs (losses ℓ (unitK (LongB la r L₀ (tl M₀)) N)) = ps at *
    have ex : ∀ i, ∃ c', i < ps.length → c' ≤ cs.getD i 0 + (i₁ + i₂) * ℓ.h ∧ ∃ kd P d R, Plan ℓ (TrueB la r (L₀ + 2 * i₁) (tl (M₀ + 2 * i₂))) A m T N i c' kd P d R := by
      intro i
      by_cases hi : i < ps.length
      · obtain ⟨kd, P, d, R, p⟩ := l2 i hi
        obtain ⟨c', R', c1, c2⟩ := plan_up F pre h9 hM hN (by omega) lines p
        exact ⟨c', fun _ => ⟨c1, kd, P, d, R', c2⟩⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose f hf using ex
    have g : ∀ i, i < ps.length → ((List.range ps.length).map f).getD i 0 = f i := fun i hi => by rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp
    refine ⟨(List.range ps.length).map f, by simp, fun i hi => by rw [g i hi]; exact (hf i hi).2, fun i hi => by
      rw [g i hi, old_up F h9 hM hT]; have := (hf i hi).1; have := l4 i hi; omega, ?_⟩
    have eH : H ℓ.w (unitK (LongB la r L₀ (tl M₀)) N) T N (if (TrueB la r (L₀ + 2 * i₁) (tl (M₀ + 2 * i₂))).lone then 4 else (r ++ (L₀ + 2 * i₁) :: tl (M₀ + 2 * i₂)).headD 0 - 1) =
        H ℓ.w (unitK (LongB la r L₀ (tl M₀)) N) T N (if (LongB la r L₀ (tl M₀)).lone then 4 else (r ++ L₀ :: tl M₀).headD 0 - 1) := by
      refine H_cap _ _ rfl ?_
      rw [lone_up hM]
      split_ifs
      · rfl
      · exact (head_up h9).2
    rw [eH]
    exact long_sum l1 (by simp) (fun k hk => by rw [g k hk]; exact (hf k hk).1) (old_up F h9 hM hT) l3
end

/-- `BeginningsT` with the condition that Lemma R needs: at least two rays, or a first ray of at least six edges -/
def BeginningsK (ℓ : Line) : Prop := ∃ J₀ : ℕ, ∀ (B : Board) (l : List ℕ), B.Rays l → B.TipsFree → Lengths l → B.a + 34 ≤ B.o → (∀ j, j < 34 → Legal ⟨true, l, 0⟩ B.back j) →
  (∀ j, j < B.o - B.a → Far ⟨true, l, 0⟩ B.back j) → ∀ r T N, B.Cls r T N →
    ((oldCost ℓ ⟨true, l, 0⟩ T N + J₀ : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) →
    ∃ k, 1 ≤ k ∧ k ≤ l.length ∧ (k = l.length ∨ 2 ≤ k ∨ 6 ≤ l.headD 0) ∧ ∃ m, m ≤ B.o - B.a ∧ SolvedR ℓ J₀ ⟨decide (k = l.length), l.take k, 0⟩ B.back m T N

/-- **Lemmas 8.3, 8.4 and 8.5 together (every line)**, and no new plan is dearer than the old one by more than a constant. -/
theorem beginnings_of (F : ℓ.Full) (S : List Beg) (cover : covAll S = true) (dec : ∀ b ∈ S, Decided ℓ b) (ne : ∀ b ∈ S, b.l ≠ []) (pr : ∀ b ∈ S, b.lg ≠ 0 → Pre (b.l.take (b.lg - 1)))
    (nc : ∀ (r : List ℕ) (L' M' : ℕ), (⟨true, r ++ [L', M'], r.length + 1⟩ : Beg) ∈ S → NoCut.Decided ℓ ⟨true, r ++ [L', M' + 2], r.length + 1⟩)
    (two : ∀ b ∈ S, 2 ≤ b.l.length ∨ 6 ≤ b.l.headD 0) : BeginningsK ℓ := by
  obtain ⟨J₁, bd⟩ := list_bound (fun b => cap ℓ b + cap ℓ (plus b)) S
  have cb : ∀ b ∈ S, cap ℓ b ≤ 14 * ℓ.eta + J₁ := fun b hb => by have := bd b hb; omega
  refine ⟨14 * ℓ.eta + J₁, fun B l hl tf hL hao leg far r₀ T N C cheap => ?_⟩
  have cheap14 : ((oldCost ℓ ⟨true, l, 0⟩ T N + 14 * ℓ.eta : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) := by push_cast at cheap ⊢; omega
  have hT := C.type
  have hN := C.le
  have proper : ∀ p : List ℕ, p <+: l → p ≠ l → ∃ x z, l = p ++ x :: z := by
    rintro p ⟨w, rfl⟩ h
    have : w ≠ [] := by rintro rfl; simp at h
    obtain ⟨x, z, rfl⟩ := List.exists_cons_of_ne_nil this
    exact ⟨x, z, rfl⟩
  rcases covAll_sound cover hL with ⟨b, hb, st⟩ | ⟨p, p1, p2, p3⟩
  · rcases st with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨r, L, L', q', h1, h2, h3, h4, h0, h5⟩
    · -- the plan is in the list
      have e : b = ⟨true, l, 0⟩ := by cases b; simp_all
      have d := dec b hb
      rw [e] at d
      obtain ⟨m, m1, -, m3⟩ := C.useG hao (Q := Legal ⟨true, l, 0⟩) (fun _ _ _ => legal_congr) leg d
      refine ⟨l.length, List.length_pos_iff.2 (lengths_pos hL).1, le_rfl, Or.inl rfl, m, by omega, ?_⟩
      rw [List.take_length, decide_eq_true rfl]; exact (m3.cap F hT hN).mono (by rw [← e]; exact cb b hb)
    · -- a beginning of the plan is in the list
      obtain ⟨x, z, hz⟩ := proper b.l h3 h4
      have hp := ne b hb
      have hx := (Board.rest_last (rest_of hp (by rw [← hz]; exact hL))).1
      have e : b = ⟨false, b.l, 0⟩ := by cases b; simp_all
      have d := dec b hb
      rw [e] at d
      obtain ⟨m, m1, -, m3⟩ := C.useG hao (Q := Legal ⟨false, b.l, 0⟩) (fun _ _ _ => legal_congr) (fun j hj => legal_prefix (z := z) hx hp (by rw [← hz]; exact leg j hj)) d
      have hlen : b.l.length < l.length := by rw [hz]; simp
      refine ⟨b.l.length, List.length_pos_iff.2 hp, hlen.le, Or.inr ((two b hb).imp_right fun h => by rw [hz, head_left hp]; exact h), m, by omega, ?_⟩
      rw [decide_eq_false (by omega), show l.take b.l.length = b.l by conv_lhs => rw [hz, List.take_left]]
      exact (m3.cap F hT hN).mono (by rw [← e]; exact cb b hb)
    · -- a long ray
      have h1 : b.lg = r.length + 1 := by rw [h1]; simp; omega
      subst h2
      have pre : Pre r := by
        have := pr b hb (by omega)
        rw [h1, Nat.add_sub_cancel] at this
        rcases h5 with ⟨h5, -⟩ | ⟨M, M', q'', -, h5, -⟩ <;> rw [h5, List.take_left] at this <;> exact this
      by_cases str : ∃ i, B.a ≤ i ∧ i ≤ B.o ∧ Board.InStrip r L (B.turned.p i)
      · obtain ⟨k, k1, k2, kw, k3⟩ := Board.channelG F pre (by omega) hl tf hL (by omega) far C cheap14 str
        exact ⟨k, k1, k2, kw, _, le_rfl, k3.mono (Nat.zero_le _)⟩
      · have no : ∀ j, j < 34 → ¬ Board.InStrip r L (nd B.back (j + 1)) := fun j hj k => str ⟨B.o - (j + 1), by omega, by omega, by rw [← Board.nd_turned B _ (by omega)]; exact k⟩
        obtain ⟨i₁, hi₁⟩ : ∃ i₁, L = L' + 2 * i₁ := ⟨(L - L') / 2, by omega⟩
        rcases h5 with ⟨h5, h6⟩ | ⟨M, M', q'', h5, h6, h7, h8⟩
        · -- decided by the long ray alone
          have e : b = LongB b.last r L' (tl 0) := by cases b; simp_all [tl]
          have d := dec b hb
          rw [e] at d
          have leg0 : ∀ j, j < 34 → NoCut.Legal (LongB b.last r L' (tl 0)) B.back j := fun j hj =>
            legal_long h0 h3 (fun k => by rw [h6.1 k]; simp [tl]) (leg j hj) (no j hj)
          obtain ⟨m, m1, m2, m3⟩ := C.useG hao (Q := Legal (LongB b.last r L' (tl 0))) (fun _ _ _ => legal_congr) (fun j hj => legal_cut (fun _ k => absurd rfl k) (leg j hj) (leg0 j hj)) d
          have up := solved_up F (i₁ := i₁) (i₂ := 0) pre h0 (by omega) hT hN (lines_of m1 (fun j hj _ => leg0 j hj) m2) (m3.cap F hT hN)
          have wide : 2 ≤ r.length + 1 ∨ 6 ≤ (r ++ L :: q').headD 0 := by
            have tw := two b hb
            rw [h5] at tw
            rcases r with _ | ⟨a, r⟩
            · right
              simp only [List.nil_append, List.length_singleton, List.headD_cons] at tw ⊢
              omega
            · left; simp only [List.length_cons]; omega
          refine ⟨r.length + 1, by omega, by simp, Or.inr wide, m, by omega, ?_⟩
          have e1 : decide (r.length + 1 = (r ++ L :: q').length) = b.last := by
            cases hla : b.last with
            | true => rw [h6.1 hla]; simp
            | false =>
              have : q' ≠ [] := fun h => by rw [h6.2 h] at hla; simp at hla
              obtain ⟨x, z, rfl⟩ := List.exists_cons_of_ne_nil this
              simp
          have e2 : (r ++ L :: q').take (r.length + 1) = r ++ (L' + 2 * i₁) :: tl (0 + 2 * 0) := by
            rw [show r ++ L :: q' = (r ++ [L]) ++ q' by simp, List.take_left' (by simp), hi₁]; simp [tl]
          rw [e1, e2]; exact up.mono (by rw [← e]; exact cb b hb)
        · -- decided with the ray behind it
          subst h5
          have M2 := (Board.rest_last (Board.lengths_drop hL)).1
          have M0 : M' ≠ 0 := by rcases h7 with h | h <;> omega
          have t1 : tl M' = [M'] := if_neg M0
          have e : b = LongB b.last r L' (tl M') := by cases b; simp_all
          have fin : ∀ (M₀ i₂ m : ℕ), M = M₀ + 2 * i₂ → M₀ ≠ 0 → m ≤ 34 → SolvedR ℓ (14 * ℓ.eta + J₁) (TrueB b.last r (L' + 2 * i₁) (tl (M₀ + 2 * i₂))) B.back m T N →
              ∃ k, 1 ≤ k ∧ k ≤ (r ++ L :: M :: q'').length ∧ (k = (r ++ L :: M :: q'').length ∨ 2 ≤ k ∨ 6 ≤ (r ++ L :: M :: q'').headD 0) ∧ ∃ m, m ≤ B.o - B.a ∧ SolvedR ℓ (14 * ℓ.eta + J₁) ⟨decide (k = (r ++ L :: M :: q'').length), (r ++ L :: M :: q'').take k, 0⟩ B.back m T N := by
            intro M₀ i₂ m hM hM0 hm up
            refine ⟨r.length + 2, by omega, by simp, Or.inr (Or.inl (by omega)), m, by omega, ?_⟩
            have e1 : decide (r.length + 2 = (r ++ L :: M :: q'').length) = b.last := by
              cases hla : b.last with
              | true => rw [h8.1 hla]; simp
              | false =>
                have : q'' ≠ [] := fun h => by rw [h8.2 h] at hla; simp at hla
                obtain ⟨x, z, rfl⟩ := List.exists_cons_of_ne_nil this
                simp
            have e2 : (r ++ L :: M :: q'').take (r.length + 2) = r ++ (L' + 2 * i₁) :: tl (M₀ + 2 * i₂) := by
              rw [show r ++ L :: M :: q'' = (r ++ [L, M]) ++ q'' by simp, List.take_left' (by simp), hi₁, hM]; unfold tl; rw [if_neg (by omega)]
            rw [e1, e2]; exact up
          have lng : ∀ M₀, M₀ ≠ 0 → b.last = true → (r ++ L :: M :: q'').length = (r ++ L' :: tl M₀).length := fun M₀ hM0 k => by rw [h8.1 k]; unfold tl; rw [if_neg hM0]; simp
          by_cases cut : b.last = true ∧ M ≠ M'
          · -- the last ray is longer than in the list: the trees without the target line
            obtain ⟨c1, c2⟩ := cut
            obtain ⟨c3, c4, c5⟩ := h7.resolve_left c2
            have be : b = (⟨true, r ++ [L', M'], r.length + 1⟩ : Beg) := by rw [e, c1, t1]
            have cp : cap ℓ (LongB true r L' (tl (M' + 2))) ≤ 14 * ℓ.eta + J₁ := by
              have z := bd b hb
              rw [show plus b = LongB true r L' (tl (M' + 2)) by rw [be, show tl (M' + 2) = [M' + 2] from if_neg (by omega)]; simp [plus]] at z
              omega
            have d := nc r L' M' (by
              have : (⟨true, r ++ [L', M'], r.length + 1⟩ : Beg) = b := by rw [e, c1, t1]
              rw [this]; exact hb)
            have t2 : tl (M' + 2) = [M' + 2] := if_neg (by omega)
            obtain ⟨i₂, hi₂⟩ : ∃ i₂, M = M' + 2 + 2 * i₂ := ⟨(M - (M' + 2)) / 2, by omega⟩
            rw [← t2] at d
            have leg0 : ∀ j, j < 34 → NoCut.Legal (LongB true r L' (tl (M' + 2))) B.back j := fun j hj =>
              legal_long h0 h3 (fun _ => lng (M' + 2) (by omega) c1) (leg j hj) (no j hj)
            obtain ⟨m, m1, m2, m3⟩ := C.useG hao (Q := NoCut.Legal (LongB true r L' (tl (M' + 2)))) (fun _ _ _ => NoCut.legal_congr) leg0 d
            have up := solved_up F (i₁ := i₁) (i₂ := i₂) pre h0 (by omega) hT hN (lines_of m1 (fun j hj _ => leg0 j hj) m2) (m3.cap F hT hN)
            exact fin (M' + 2) i₂ m hi₂ (by omega) m1 (by rw [c1]; exact up.mono cp)
          · have d := dec b hb
            rw [e] at d
            obtain ⟨i₂, hi₂⟩ : ∃ i₂, M = M' + 2 * i₂ := ⟨(M - M') / 2, by omega⟩
            have leg0 : ∀ j, j < 34 → NoCut.Legal (LongB b.last r L' (tl M')) B.back j := fun j hj => legal_long h0 h3 (lng M' M0) (leg j hj) (no j hj)
            obtain ⟨m, m1, m2, m3⟩ := C.useG hao (Q := Legal (LongB b.last r L' (tl M'))) (fun _ _ _ => legal_congr) (fun j hj => legal_cut (fun k _ => by
              have : M = M' := by by_contra c; exact cut ⟨k, c⟩
              rw [this, h8.1 k]) (leg j hj) (leg0 j hj)) d
            have up := solved_up F (i₁ := i₁) (i₂ := i₂) pre h0 (by omega) hT hN (lines_of m1 (fun j hj _ => leg0 j hj) m2) (m3.cap F hT hN)
            exact fin M' i₂ m hi₂ M0 m1 (up.mono (by rw [← e]; exact cb b hb))
  · -- the plan does not meet itself
    exfalso
    rw [List.nil_append] at p3
    by_cases hp : p = []
    · subst hp; exact absurd p3 (by decide)
    · obtain ⟨x, z, hz⟩ := proper p p1 p2
      subst hz
      have hx := (Board.rest_last (rest_of hp hL)).1
      rw [Board.not_simple hx hl tf] at p3
      simp at p3

end KagomeFront.Pic.Gen
