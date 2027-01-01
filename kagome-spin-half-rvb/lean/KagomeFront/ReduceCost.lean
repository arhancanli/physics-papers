/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.ReducePlan

/-! # The costs in Lemma 8.3 (line A)

`channel_first`, `channel_last`: the new plan in a channel is cheaper than the old one by more than the allowance `E`, for all lengths (kernel for short lengths, period `2` for the others).
`old_ge`: a plan costs at least `η` per edge, up to a constant. -/

namespace KagomeFront.Pic

open Cost

/-! ## Costs from below -/

theorem per_ge {f : ℕ → ℕ} (hf : ∀ L, 6 ≤ L → f (L + 2) = f L + 1232354) : ∀ L, 616177 * L ≤ f L + 7 * 616177
  | L => by
    rcases Nat.lt_or_ge L 8 with h | h
    · omega
    · obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
      have := per_ge hf m
      rw [hf m (by omega)]; omega

theorem mid_base : ∀ m < 8, 2 ≤ m → 616177 * m ≤ X wA false 1 m := by decide +kernel

theorem mid_ge : ∀ m, 2 ≤ m → 616177 * m ≤ X wA false 1 m
  | m => fun h2 => by
    rcases Nat.lt_or_ge m 8 with h | h
    · exact mid_base m h h2
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      have := mid_ge k (by omega)
      rw [per perA false 1 (by omega)]; omega

theorem restCost_ge (last : Bool) : ∀ Ls : List ℕ, (∀ x ∈ Ls, 2 ≤ x) → 616177 * Ls.sum ≤ restCost last 0 Ls + 7 * 616177
  | [], _ => by simp
  | L :: R, h => by
    have h1 := h L (by simp)
    by_cases hR : R = []
    · subst hR
      rw [rest_one, b0, run_false]
      have := per_ge (f := X wA last 1) (fun L hL => per perA last 1 hL) L
      simpa using this
    · rw [rest_cons hR, b0, run_false, Nat.zero_sub, List.sum_cons]
      have h2 := restCost_ge last R (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have h3 := mid_ge L h1
      omega

theorem old_ge (b : Beg) {T N : ℕ} (hT : T = 0 ∨ T = 1) (h : ∀ x ∈ b.l.tail, 2 ≤ x) : 616177 * b.l.sum ≤ oldCost b T N + 14 * 616177 := by
  obtain ⟨last, l, lg⟩ := b
  cases l with
  | nil => simp
  | cons L Ls =>
    have h1 := restCost_ge last Ls h
    unfold oldCost
    simp only [List.sum_cons]
    split_ifs with c1 c2 c3
    · have := per_ge (f := lray wA T) (fun L hL => lray_two hT hL) L; omega
    · have : 616177 * L ≤ ltail wA T L N + 7 * 616177 := per_ge (f := fun L => ltail wA T L N) (fun L hL => ltail_per perA hT (by omega) (by omega)) L
      omega
    · have := per_ge (f := ray wA T) (fun L hL => ray_per perA hT hL) L; omega
    · have := per_ge (f := tip wA T N) (fun L hL => tip_per perA hT (by omega) hL) L; omega

theorem rest_app (last : Bool) {S : List ℕ} (hS : S ≠ []) : ∀ r : List ℕ, restCost last 0 S ≤ restCost last 0 (r ++ S)
  | [] => le_rfl
  | x :: r => by
    rw [List.cons_append, rest_cons (by simp [hS]), Nat.zero_sub]
    have := rest_app last hS r
    omega

/-! ## The channel -/

/-- cost of the new plan: `u` edges parallel to the long ray, then the next ray, `b` edges longer than in the old plan -/
def newA (la : Bool) (u b M : ℕ) : ℕ := if u = 0 then X wA la 0 (b + M) else X wA false 0 u + X wA la 1 (b + M)

def six : List (Fin 6) := [0, 1, 2, 3, 4, 5]
theorem mem_six : ∀ x : Fin 6, x ∈ six := by decide
theorem mem_two (la : Bool) : la ∈ [false, true] := by cases la <;> simp

/-- the short lengths -/
def okA (la : Bool) (u b M D : ℕ) : Bool := decide (1 ≤ b ∧ 2 ≤ M ∧ (la = false ∨ 7 ≤ M) ∧ 3 ≤ D ∧ 7 ≤ u + b + D)

theorem allA1 : ([false, true].all fun la => six.all fun x => (List.range 8).all fun u => (List.range 5).all fun b => (List.range 10).all fun M => (List.range 8).all fun D =>
    !(okA la u b M D) || decide (newA la u b M + allow ≤ X wA false x (u + b + D) + X wA la 1 M)) = true := by decide +kernel

theorem allA2 : ([false, true].all fun la => (List.range 2).all fun T => (List.range 8).all fun u => (List.range 5).all fun b => (List.range 10).all fun M => (List.range 8).all fun D =>
    !(okA la u b M D) || (!(decide ((u + b + D) % 2 = 1)) || decide (newA la u b M + allow ≤ tip wA T 1 (u + b + D) + X wA la 1 M))) = true := by decide +kernel

theorem boxA1 (la : Bool) (x : Fin 6) {u b M D : ℕ} (hu : u < 8) (hb : b < 5) (hM : M < 10) (hD : D < 8) (h : okA la u b M D = true) :
    newA la u b M + allow ≤ X wA false x (u + b + D) + X wA la 1 M := by
  have k := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 allA1 la (mem_two la)) x (mem_six x)) u (List.mem_range.2 hu)) b
    (List.mem_range.2 hb)) M (List.mem_range.2 hM)) D (List.mem_range.2 hD)
  simp only [h, Bool.not_true, Bool.false_or, decide_eq_true_eq] at k
  exact k

theorem boxA2 (la : Bool) {T u b M D : ℕ} (hT : T < 2) (hu : u < 8) (hb : b < 5) (hM : M < 10) (hD : D < 8) (h : okA la u b M D = true) (hp : (u + b + D) % 2 = 1) :
    newA la u b M + allow ≤ tip wA T 1 (u + b + D) + X wA la 1 M := by
  have k := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 allA2 la (mem_two la)) T (List.mem_range.2 hT)) u (List.mem_range.2 hu)) b
    (List.mem_range.2 hb)) M (List.mem_range.2 hM)) D (List.mem_range.2 hD)
  simp only [h, hp, Bool.not_true, Bool.false_or, decide_true, decide_eq_true_eq] at k
  exact k

theorem channel_first (la : Bool) : ∀ (n u b M D : ℕ), u + M + D ≤ n → b < 5 → 1 ≤ b → 2 ≤ M → (la = true → 7 ≤ M) → 3 ≤ D → 7 ≤ u + b + D →
    (∀ x : Fin 6, newA la u b M + allow ≤ X wA false x (u + b + D) + X wA la 1 M) ∧ ∀ T < 2, (u + b + D) % 2 = 1 → newA la u b M + allow ≤ tip wA T 1 (u + b + D) + X wA la 1 M
  | 0, u, b, M, D => fun h _ _ _ _ _ _ => by omega
  | n + 1, u, b, M, D => fun h hb hb' hM hl hD hL => by
    have tT : ∀ T < 2, T = 0 ∨ T = 1 := fun T hT => by omega
    rcases Nat.lt_or_ge u 8 with cu | cu
    · rcases Nat.lt_or_ge M 10 with cM | cM
      · rcases Nat.lt_or_ge D 8 with cD | cD
        · have ok : okA la u b M D = true := by
            unfold okA
            rw [decide_eq_true_eq]
            refine ⟨hb', hM, ?_, hD, hL⟩
            cases la
            · exact Or.inl rfl
            · exact Or.inr (hl rfl)
          exact ⟨fun x => boxA1 la x cu hb cM cD ok, fun T hT hp => boxA2 la hT cu hb cM cD ok hp⟩
        · obtain ⟨D, rfl⟩ : ∃ k, D = k + 2 := ⟨D - 2, by omega⟩
          obtain ⟨h1, h2⟩ := channel_first la n u b M D (by omega) hb hb' hM hl (by omega) (by omega)
          rw [show u + b + (D + 2) = u + b + D + 2 by ring]
          refine ⟨fun x => ?_, fun T hT hp => ?_⟩
          · have := h1 x; rw [per perA false x (by omega)]; omega
          · have := h2 T hT (by omega); rw [tip_per perA (tT T hT) le_rfl (by omega)]; omega
      · obtain ⟨M, rfl⟩ : ∃ k, M = k + 2 := ⟨M - 2, by omega⟩
        obtain ⟨h1, h2⟩ := channel_first la n u b M D (by omega) hb hb' (by omega) (by omega) hD hL
        have e : newA la u b (M + 2) = newA la u b M + 1232354 := by
          unfold newA
          rw [show b + (M + 2) = b + M + 2 by ring]
          split_ifs
          · rw [per perA la 0 (by omega)]
          · rw [per perA la 1 (by omega)]; omega
        rw [e, per perA la 1 (by omega)]
        refine ⟨fun x => ?_, fun T hT hp => ?_⟩
        · have := h1 x; omega
        · have := h2 T hT hp; omega
    · obtain ⟨u, rfl⟩ : ∃ k, u = k + 2 := ⟨u - 2, by omega⟩
      obtain ⟨h1, h2⟩ := channel_first la n u b M D (by omega) hb hb' hM hl hD (by omega)
      have e : newA la (u + 2) b M = newA la u b M + 1232354 := by
        unfold newA
        rw [if_neg (by omega), if_neg (by omega), per perA false 0 (by omega)]; omega
      rw [e, show u + 2 + b + D = u + b + D + 2 by ring]
      refine ⟨fun x => ?_, fun T hT hp => ?_⟩
      · have := h1 x; rw [per perA false x (by omega)]; omega
      · have := h2 T hT (by omega); rw [tip_per perA (tT T hT) le_rfl (by omega)]; omega

theorem boxB1 : ∀ (x : Fin 6), ∀ v < 9, ∀ D < 8, 7 ≤ v → 3 ≤ D → X wA true 0 v + allow ≤ X wA true x (v + D) := by decide +kernel
theorem boxB2 : ∀ T < 2, ∀ v < 9, ∀ D < 8, 7 ≤ v → 3 ≤ D → X wA true 0 v + allow ≤ ltail wA T (v + D) 1 := by decide +kernel

theorem channel_last : ∀ (n v D : ℕ), v + D ≤ n → 7 ≤ v → 3 ≤ D → (∀ x : Fin 6, X wA true 0 v + allow ≤ X wA true x (v + D)) ∧ ∀ T < 2, X wA true 0 v + allow ≤ ltail wA T (v + D) 1
  | 0, v, D => fun h _ _ => by omega
  | n + 1, v, D => fun h hv hD => by
    have tT : ∀ T < 2, T = 0 ∨ T = 1 := fun T hT => by omega
    rcases Nat.lt_or_ge v 9 with cv | cv
    · rcases Nat.lt_or_ge D 8 with cD | cD
      · exact ⟨fun x => boxB1 x v cv D cD hv hD, fun T hT => boxB2 T hT v cv D cD hv hD⟩
      · obtain ⟨D, rfl⟩ : ∃ k, D = k + 2 := ⟨D - 2, by omega⟩
        obtain ⟨h1, h2⟩ := channel_last n v D (by omega) hv (by omega)
        rw [show v + (D + 2) = v + D + 2 by ring]
        refine ⟨fun x => ?_, fun T hT => ?_⟩
        · have := h1 x; rw [per perA true x (by omega)]; omega
        · have := h2 T hT; rw [ltail_per perA (tT T hT) (by omega) le_rfl]; omega
    · obtain ⟨v, rfl⟩ : ∃ k, v = k + 2 := ⟨v - 2, by omega⟩
      obtain ⟨h1, h2⟩ := channel_last n v D (by omega) (by omega) hD
      rw [show v + 2 + D = v + D + 2 by ring, per perA true 0 (by omega)]
      refine ⟨fun x => ?_, fun T hT => ?_⟩
      · have := h1 x; rw [per perA true x (by omega)]; omega
      · have := h2 T hT; rw [ltail_per perA (tT T hT) (by omega) le_rfl]; omega

theorem unitK_one {b : Beg} (h : b.lone = false) (h' : b.l.headD 0 % 2 ≠ 1) : unitK b 1 = 3 := by
  unfold unitK
  rw [h]
  simp only [Bool.false_eq_true, if_false, Nat.one_ne_zero]
  rw [if_neg h']

/-- the old plan with a long ray and a next ray -/
theorem old_first {la : Bool} {r : List ℕ} {u b M D L T N : ℕ} (hT : T = 0 ∨ T = 1) (hN : N ≤ 3) (hL : L = u + b + D) (hb : b < 5) (hb' : 1 ≤ b) (hM : 2 ≤ M) (hl : la = true → 7 ≤ M) (hD : 3 ≤ D)
    (h7 : 7 ≤ L) (hu : ¬ (unitK ⟨la, r ++ [L, M], 0⟩ N = 3 ∧ N = 1)) : newA la u b M + allow ≤ oldCost ⟨la, r ++ [L, M], 0⟩ T N := by
  subst hL
  obtain ⟨h1, h2⟩ := channel_first la _ u b M D le_rfl hb hb' hM hl hD h7
  cases r with
  | nil =>
    have e : Beg.lone ⟨la, [] ++ [u + b + D, M], 0⟩ = false := by unfold Beg.lone; simp
    have r1 : restCost la 0 [M] = X wA la 1 M := by rw [rest_one, b0, run_false]
    unfold oldCost
    rw [e]
    simp only [List.nil_append, Bool.false_eq_true, if_false, r1]
    rcases hT with rfl | rfl <;> rcases (show N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 3 by omega) with rfl | rfl | rfl | rfl
    · exact h1 0
    · refine h2 0 (by omega) ?_
      by_contra c
      exact hu ⟨unitK_one e (by simpa using c), rfl⟩
    · exact h1 2
    · exact h1 3
    · exact h1 1
    · refine h2 1 (by omega) ?_
      by_contra c
      exact hu ⟨unitK_one e (by simpa using c), rfl⟩
    · exact h1 4
    · exact h1 5
  | cons x r =>
    have r1 : restCost la 0 [u + b + D, M] = X wA false 1 (u + b + D) + X wA la 1 M := by rw [rest_cons (by simp), Nat.zero_sub, rest_one, b0, run_false, run_false]
    have r2 := rest_app la (S := [u + b + D, M]) (by simp) r
    have := h1 1
    unfold oldCost
    simp only [List.cons_append]
    omega

/-- the old plan with a long ray that is the last one -/
theorem old_last {r : List ℕ} {v D L T N : ℕ} (hT : T = 0 ∨ T = 1) (hN : N ≤ 3) (hL : L = v + D) (hv : 7 ≤ v) (hD : 3 ≤ D) : X wA true 0 v + allow ≤ oldCost ⟨true, r ++ [L], 0⟩ T N := by
  subst hL
  obtain ⟨h1, h2⟩ := channel_last _ v D le_rfl hv hD
  cases r with
  | nil =>
    have e : Beg.lone ⟨true, [] ++ [v + D], 0⟩ = true := by unfold Beg.lone; simp
    unfold oldCost
    rw [e]
    simp only [List.nil_append, if_true]
    refine le_trans ?_ (Nat.le_add_right _ _)
    rcases hT with rfl | rfl <;> rcases (show N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 3 by omega) with rfl | rfl | rfl | rfl
    · exact h1 0
    · exact h2 0 (by omega)
    · exact h1 2
    · exact h1 3
    · exact h1 1
    · exact h2 1 (by omega)
    · exact h1 4
    · exact h1 5
  | cons x r =>
    have r1 : restCost true 0 [v + D] = X wA true 1 (v + D) := by rw [rest_one, b0, run_false]
    have r2 := rest_app true (S := [v + D]) (by simp) r
    have := h1 1
    unfold oldCost
    simp only [List.cons_append]
    omega

/-! ## One plan for all steps of the unit -/

theorem allU : ((List.range 4).all fun K => (List.range 2).all fun T => (List.range 4).all fun N => (List.range 5).all fun k =>
    !(decide ((N = 0 ↔ K < 2) ∧ ¬ (K = 3 ∧ N = 1) ∧ ¬ (K = 1 ∧ T = 1 ∧ k < 2))) || decide (1000 * edgesK K ≤ H wA K T N k)) = true := by decide +kernel

theorem unit_ge (K : ℕ) (hK : K < 4) (T : ℕ) (hT : T < 2) (N : ℕ) (hN : N < 4) (k : ℕ) (hk : k < 5) (h1 : N = 0 ↔ K < 2) (h2 : ¬ (K = 3 ∧ N = 1)) (h3 : ¬ (K = 1 ∧ T = 1 ∧ k < 2)) : 1000 * edgesK K ≤ H wA K T N k := by
  have a := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 allU K (List.mem_range.2 hK)) T (List.mem_range.2 hT)) N (List.mem_range.2 hN)) k (List.mem_range.2 hk)
  have b : decide ((N = 0 ↔ K < 2) ∧ ¬ (K = 3 ∧ N = 1) ∧ ¬ (K = 1 ∧ T = 1 ∧ k < 2)) = true := decide_eq_true ⟨h1, h2, h3⟩
  simp only [b, Bool.not_true, Bool.false_or, decide_eq_true_eq] at a
  exact a

theorem sum_const (c : ℕ) : ∀ ps : List ℕ, (List.zipWith (fun p x => p * (x + allow)) ps (List.replicate ps.length c)).sum = (c + allow) * ps.sum
  | [] => by simp
  | p :: ps => by simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.sum_cons, sum_const c ps]; ring

theorem unitK_cases (b : Beg) (N : ℕ) : unitK b N < 4 ∧ (N = 0 ↔ unitK b N < 2) := by
  unfold unitK; split_ifs <;> simp_all

/-- `Solved`, and no new plan is dearer than the old one by more than `C`: the cost rises by at most `C + E` (`Rule.Fall`, second clause) -/
def SolvedR (C : ℕ) (b : Beg) (A : ℕ → ℤ) (m T N : ℕ) : Prop :=
  let K := unitK b N
  let ps := probs (losses K)
  (K = 3 ∧ N = 1) ∨ ∃ cs : List ℕ, cs.length = ps.length ∧ (∀ i, i < ps.length → ∃ kd P d R, Plan b A m T N i (cs.getD i 0) kd P d R) ∧
    (∀ i, i < ps.length → cs.getD i 0 ≤ oldCost b T N + C) ∧
    (List.zipWith (fun p c => p * (c + allow)) ps cs).sum + full (losses K) * (1000 * edgesK K) ≤
      oldCost b T N * ps.sum + full (losses K) * H wA K T N (if b.lone then 4 else b.l.headD 0 - 1)

theorem SolvedR.solved {C : ℕ} {b : Beg} {A : ℕ → ℤ} {m T N : ℕ} (h : SolvedR C b A m T N) : Solved b A m T N := by
  rcases h with h | ⟨cs, h1, h2, -, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨cs, h1, h2, h3⟩

theorem SolvedR.mono {C C' : ℕ} {b : Beg} {A : ℕ → ℤ} {m T N : ℕ} (h : SolvedR C b A m T N) (hC : C ≤ C') : SolvedR C' b A m T N := by
  rcases h with h | ⟨cs, h1, h2, h4, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨cs, h1, h2, fun i hi => (h4 i hi).trans (Nat.add_le_add_left hC _), h3⟩

/-- if one plan is good after every loss and cheaper than the old one by `E`, the inequality (8.1) holds -/
theorem solved_const {b : Beg} {A : ℕ → ℤ} {m T N c kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (hT : T = 0 ∨ T = 1) (hN : N ≤ 3) (h : ∀ i, i < 6 → Plan b A m T N i c kd P d R)
    (hc : ¬ (unitK b N = 3 ∧ N = 1) → c + allow ≤ oldCost b T N) (one : T = 1 → N = 0 → b.l.headD 0 ≠ 1 ∨ b.lone = true) : SolvedR 0 b A m T N := by
  unfold SolvedR
  simp only
  by_cases hu : unitK b N = 3 ∧ N = 1
  · exact Or.inl hu
  · refine Or.inr ⟨List.replicate (probs (losses (unitK b N))).length c, by simp, fun i hi => ⟨kd, P, d, R, ?_⟩, fun i hi => ?_, ?_⟩
    · have := probs_len (unitK b N)
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_replicate]
      exact h i (by omega)
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_replicate]
      have := hc hu; omega
    · rw [sum_const]
      obtain ⟨u1, u2⟩ := unitK_cases b N
      have u3 : ¬ (unitK b N = 1 ∧ T = 1 ∧ min (if b.lone then 4 else b.l.headD 0 - 1) 4 < 2) := by
        rintro ⟨a1, a2, a3⟩
        have n0 : N = 0 := u2.2 (by omega)
        have o := one a2 n0
        unfold unitK at a1
        by_cases hl : b.lone = true
        · rw [if_pos hl] at a3; omega
        · rw [if_neg hl, if_pos n0] at a1
          rw [if_neg hl] at a3
          have o := o.resolve_right hl
          split_ifs at a1
          omega
      generalize (if b.lone then 4 else b.l.headD 0 - 1) = k at u3 ⊢
      have h1 := unit_ge (unitK b N) u1 T (by omega) N (by omega) (min k 4) (by omega) u2 hu u3
      rw [H_cap (unitK b N) T (n' := N) (k' := k) rfl (by omega)] at h1
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (hc hu)) (Nat.mul_le_mul_left _ h1)

end KagomeFront.Pic
