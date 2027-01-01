/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.Long
import KagomeFront.LineB.Sound
import KagomeFront.ReduceCost

/-! # What a plan costs at least, and the cheap plans in a channel, for every line

`Line.Full`: the finite facts of Lemma 8.3 about the numbers of a line (the allowance of the table belongs to the cost of the new plan). -/

namespace KagomeFront.Pic.Gen

open Cost

/-- cost of the new plan: `u` edges parallel to the long ray, then the next ray, `b` edges longer than in the old plan -/
def newA (ℓ : Line) (la : Bool) (u b M : ℕ) : ℕ := if u = 0 then firstCost ℓ 0 la (b + M) else firstCost ℓ 0 false u + X ℓ.w la 1 (b + M)

/-- `η` of the paper, in units of `1/1000` (`616.177`, `152.669`, `118.881` for the lines A, B, C) -/
def Line.eta (ℓ : Line) : ℕ := ℓ.h / 2

/-- the finite facts about the numbers of a line that Lemma 8.3 uses, together with those of Lemma 8.4 -/
structure Line.Full (ℓ : Line) : Prop extends ℓ.Good where
  pos : 0 < ℓ.eta
  mid : ∀ m < 8, 2 ≤ m → ℓ.eta * m ≤ X ℓ.w false 1 m
  a1 : ([false, true].all fun la => six.all fun x => (List.range 8).all fun u => (List.range 5).all fun b => (List.range 10).all fun M => (List.range 8).all fun D =>
    !(okA la u b M D) || decide (newA ℓ la u b M + ℓ.allow ≤ X ℓ.w false x (u + b + D) + X ℓ.w la 1 M)) = true
  a2 : ([false, true].all fun la => (List.range 2).all fun T => (List.range 8).all fun u => (List.range 5).all fun b => (List.range 10).all fun M => (List.range 8).all fun D =>
    !(okA la u b M D) || (!(decide ((u + b + D) % 2 = 1)) || decide (newA ℓ la u b M + ℓ.allow ≤ tip ℓ.w T 1 (u + b + D) + X ℓ.w la 1 M))) = true
  b1 : ∀ (x : Fin 6), ∀ v < 9, ∀ D < 8, 7 ≤ v → 3 ≤ D → firstCost ℓ 0 true v + ℓ.allow ≤ X ℓ.w true x (v + D)
  b2 : ∀ T < 2, ∀ v < 9, ∀ D < 8, 7 ≤ v → 3 ≤ D → firstCost ℓ 0 true v + ℓ.allow ≤ ltail ℓ.w T (v + D) 1
  unit : ((List.range 4).all fun K => (List.range 2).all fun T => (List.range 4).all fun N => (List.range 5).all fun k =>
    !(decide ((N = 0 ↔ K < 2) ∧ ¬ (K = 3 ∧ N = 1) ∧ ¬ (K = 1 ∧ T = 1 ∧ k < 2))) || decide (1000 * edgesK K ≤ H ℓ.w K T N k)) = true

theorem fullA : lineA.Full := { goodA with pos := by decide, mid := by decide +kernel, a1 := by decide +kernel, a2 := by decide +kernel, b1 := by decide +kernel, b2 := by decide +kernel, unit := by decide +kernel }
theorem fullB : lineB.Full := { goodB with pos := by decide, mid := by decide +kernel, a1 := by decide +kernel, a2 := by decide +kernel, b1 := by decide +kernel, b2 := by decide +kernel, unit := by decide +kernel }
theorem fullC : lineC.Full := { goodC with pos := by decide, mid := by decide +kernel, a1 := by decide +kernel, a2 := by decide +kernel, b1 := by decide +kernel, b2 := by decide +kernel, unit := by decide +kernel }

variable {ℓ : Line}

theorem Line.Full.two (F : ℓ.Full) : ℓ.h = 2 * ℓ.eta := by have := F.even; unfold Line.eta; omega

theorem first_two (G : ℓ.Good) (kd : ℕ) (l : Bool) {L : ℕ} (hL : 6 ≤ L) : firstCost ℓ kd l (L + 2) = firstCost ℓ kd l L + ℓ.h := by
  have := first_long G kd l hL 1
  simpa using this

/-! ## Costs from below -/

theorem per_ge (F : ℓ.Full) {f : ℕ → ℕ} (hf : ∀ L, 6 ≤ L → f (L + 2) = f L + ℓ.h) (L : ℕ) : ℓ.eta * L ≤ f L + 7 * ℓ.eta := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    rcases Nat.lt_or_ge L 8 with h | h
    · have := Nat.mul_le_mul_left ℓ.eta (show L ≤ 7 by omega); omega
    · obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
      have := ih m (by omega)
      have := F.two
      rw [hf m (by omega), Nat.mul_add]; omega

theorem mid_ge (F : ℓ.Full) : ∀ m, 2 ≤ m → ℓ.eta * m ≤ X ℓ.w false 1 m
  | m => fun h2 => by
    rcases Nat.lt_or_ge m 8 with h | h
    · exact F.mid m h h2
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      have := mid_ge F k (by omega)
      have := F.two
      rw [per F.per false 1 (by omega), Nat.mul_add]; omega

theorem restCost_ge (F : ℓ.Full) (last : Bool) : ∀ Ls : List ℕ, (∀ x ∈ Ls, 2 ≤ x) → ℓ.eta * Ls.sum ≤ restCost ℓ last 0 Ls + 7 * ℓ.eta
  | [], _ => by simp
  | L :: R, h => by
    have h1 := h L (by simp)
    by_cases hR : R = []
    · subst hR
      rw [rest_one, b0, run_false, show [L].sum = L by simp]
      exact per_ge F (f := X ℓ.w last 1) (fun L hL => per F.per last 1 hL) L
    · rw [rest_cons hR, b0, run_false, Nat.zero_sub, List.sum_cons, Nat.mul_add]
      have h2 := restCost_ge F last R (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have h3 := mid_ge F L h1
      omega

theorem old_ge (F : ℓ.Full) (b : Beg) {T N : ℕ} (hT : T = 0 ∨ T = 1) (h : ∀ x ∈ b.l.tail, 2 ≤ x) : ℓ.eta * b.l.sum ≤ oldCost ℓ b T N + 14 * ℓ.eta := by
  obtain ⟨last, l, lg⟩ := b
  cases l with
  | nil => simp
  | cons L Ls =>
    have h1 := restCost_ge F last Ls h
    unfold oldCost
    simp only [List.sum_cons, Nat.mul_add]
    split_ifs with c1 c2 c3
    · have := per_ge F (f := lray ℓ.w T) (fun L hL => lray_two F.toGood hT hL) L; omega
    · have : ℓ.eta * L ≤ ltail ℓ.w T L N + 7 * ℓ.eta := per_ge F (f := fun L => ltail ℓ.w T L N) (fun L hL => ltail_per F.per hT (by omega) (by omega)) L
      omega
    · have := per_ge F (f := ray ℓ.w T) (fun L hL => ray_per F.per hT hL) L; omega
    · have := per_ge F (f := tip ℓ.w T N) (fun L hL => tip_per F.per hT (by omega) hL) L; omega

/-- the bound of the cost gives a bound of the length: here `η` leaves the proof, the geometry does not depend on the line -/
theorem slack (F : ℓ.Full) {c s k : ℕ} {a : ℤ} (h1 : ℓ.eta * s ≤ c + 14 * ℓ.eta) (h : ((c + (14 + k) * ℓ.eta : ℕ) : ℤ) ≤ ℓ.eta * a) : (s : ℤ) + k ≤ a := by
  have h0 : (0 : ℤ) < ℓ.eta := by exact_mod_cast F.pos
  have h1' : (ℓ.eta : ℤ) * s ≤ c + 14 * ℓ.eta := by exact_mod_cast h1
  push_cast at h
  have : (ℓ.eta : ℤ) * (s + k) ≤ ℓ.eta * a := by nlinarith
  exact le_of_mul_le_mul_left this h0

theorem rest_app (last : Bool) {S : List ℕ} (hS : S ≠ []) : ∀ r : List ℕ, restCost ℓ last 0 S ≤ restCost ℓ last 0 (r ++ S)
  | [] => le_rfl
  | x :: r => by
    rw [List.cons_append, rest_cons (by simp [hS]), Nat.zero_sub]
    have := rest_app last hS r
    omega

/-! ## The channel -/

theorem boxA1 (F : ℓ.Full) (la : Bool) (x : Fin 6) {u b M D : ℕ} (hu : u < 8) (hb : b < 5) (hM : M < 10) (hD : D < 8) (h : okA la u b M D = true) :
    newA ℓ la u b M + ℓ.allow ≤ X ℓ.w false x (u + b + D) + X ℓ.w la 1 M := by
  have k := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 F.a1 la (mem_two la)) x (mem_six x)) u (List.mem_range.2 hu)) b
    (List.mem_range.2 hb)) M (List.mem_range.2 hM)) D (List.mem_range.2 hD)
  simp only [h, Bool.not_true, Bool.false_or, decide_eq_true_eq] at k
  exact k

theorem boxA2 (F : ℓ.Full) (la : Bool) {T u b M D : ℕ} (hT : T < 2) (hu : u < 8) (hb : b < 5) (hM : M < 10) (hD : D < 8) (h : okA la u b M D = true) (hp : (u + b + D) % 2 = 1) :
    newA ℓ la u b M + ℓ.allow ≤ tip ℓ.w T 1 (u + b + D) + X ℓ.w la 1 M := by
  have k := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 F.a2 la (mem_two la)) T (List.mem_range.2 hT)) u (List.mem_range.2 hu)) b
    (List.mem_range.2 hb)) M (List.mem_range.2 hM)) D (List.mem_range.2 hD)
  simp only [h, hp, Bool.not_true, Bool.false_or, decide_true, decide_eq_true_eq] at k
  exact k

theorem channel_first (F : ℓ.Full) (la : Bool) : ∀ (n u b M D : ℕ), u + M + D ≤ n → b < 5 → 1 ≤ b → 2 ≤ M → (la = true → 7 ≤ M) → 3 ≤ D → 7 ≤ u + b + D →
    (∀ x : Fin 6, newA ℓ la u b M + ℓ.allow ≤ X ℓ.w false x (u + b + D) + X ℓ.w la 1 M) ∧ ∀ T < 2, (u + b + D) % 2 = 1 → newA ℓ la u b M + ℓ.allow ≤ tip ℓ.w T 1 (u + b + D) + X ℓ.w la 1 M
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
          exact ⟨fun x => boxA1 F la x cu hb cM cD ok, fun T hT hp => boxA2 F la hT cu hb cM cD ok hp⟩
        · obtain ⟨D, rfl⟩ : ∃ k, D = k + 2 := ⟨D - 2, by omega⟩
          obtain ⟨h1, h2⟩ := channel_first F la n u b M D (by omega) hb hb' hM hl (by omega) (by omega)
          rw [show u + b + (D + 2) = u + b + D + 2 by ring]
          refine ⟨fun x => ?_, fun T hT hp => ?_⟩
          · have := h1 x; rw [per F.per false x (by omega)]; omega
          · have := h2 T hT (by omega); rw [tip_per F.per (tT T hT) le_rfl (by omega)]; omega
      · obtain ⟨M, rfl⟩ : ∃ k, M = k + 2 := ⟨M - 2, by omega⟩
        obtain ⟨h1, h2⟩ := channel_first F la n u b M D (by omega) hb hb' (by omega) (by omega) hD hL
        have e : newA ℓ la u b (M + 2) = newA ℓ la u b M + ℓ.h := by
          unfold newA
          rw [show b + (M + 2) = b + M + 2 by ring]
          split_ifs
          · rw [first_two F.toGood 0 la (by omega)]
          · rw [per F.per la 1 (by omega)]; omega
        rw [e, per F.per la 1 (by omega)]
        refine ⟨fun x => ?_, fun T hT hp => ?_⟩
        · have := h1 x; omega
        · have := h2 T hT hp; omega
    · obtain ⟨u, rfl⟩ : ∃ k, u = k + 2 := ⟨u - 2, by omega⟩
      obtain ⟨h1, h2⟩ := channel_first F la n u b M D (by omega) hb hb' hM hl hD (by omega)
      have e : newA ℓ la (u + 2) b M = newA ℓ la u b M + ℓ.h := by
        unfold newA
        rw [if_neg (by omega), if_neg (by omega), first_two F.toGood 0 false (by omega)]; omega
      rw [e, show u + 2 + b + D = u + b + D + 2 by ring]
      refine ⟨fun x => ?_, fun T hT hp => ?_⟩
      · have := h1 x; rw [per F.per false x (by omega)]; omega
      · have := h2 T hT (by omega); rw [tip_per F.per (tT T hT) le_rfl (by omega)]; omega

theorem channel_last (F : ℓ.Full) : ∀ (n v D : ℕ), v + D ≤ n → 7 ≤ v → 3 ≤ D → (∀ x : Fin 6, firstCost ℓ 0 true v + ℓ.allow ≤ X ℓ.w true x (v + D)) ∧ ∀ T < 2, firstCost ℓ 0 true v + ℓ.allow ≤ ltail ℓ.w T (v + D) 1
  | 0, v, D => fun h _ _ => by omega
  | n + 1, v, D => fun h hv hD => by
    have tT : ∀ T < 2, T = 0 ∨ T = 1 := fun T hT => by omega
    rcases Nat.lt_or_ge v 9 with cv | cv
    · rcases Nat.lt_or_ge D 8 with cD | cD
      · exact ⟨fun x => F.b1 x v cv D cD hv hD, fun T hT => F.b2 T hT v cv D cD hv hD⟩
      · obtain ⟨D, rfl⟩ : ∃ k, D = k + 2 := ⟨D - 2, by omega⟩
        obtain ⟨h1, h2⟩ := channel_last F n v D (by omega) hv (by omega)
        rw [show v + (D + 2) = v + D + 2 by ring]
        refine ⟨fun x => ?_, fun T hT => ?_⟩
        · have := h1 x; rw [per F.per true x (by omega)]; omega
        · have := h2 T hT; rw [ltail_per F.per (tT T hT) (by omega) le_rfl]; omega
    · obtain ⟨v, rfl⟩ : ∃ k, v = k + 2 := ⟨v - 2, by omega⟩
      obtain ⟨h1, h2⟩ := channel_last F n v D (by omega) (by omega) hD
      rw [show v + 2 + D = v + D + 2 by ring, first_two F.toGood 0 true (by omega)]
      refine ⟨fun x => ?_, fun T hT => ?_⟩
      · have := h1 x; rw [per F.per true x (by omega)]; omega
      · have := h2 T hT; rw [ltail_per F.per (tT T hT) (by omega) le_rfl]; omega

/-- the old plan with a long ray and a next ray -/
theorem old_first (F : ℓ.Full) {la : Bool} {r : List ℕ} {u b M D L T N : ℕ} (hT : T = 0 ∨ T = 1) (hN : N ≤ 3) (hL : L = u + b + D) (hb : b < 5) (hb' : 1 ≤ b) (hM : 2 ≤ M) (hl : la = true → 7 ≤ M) (hD : 3 ≤ D)
    (h7 : 7 ≤ L) (hu : ¬ (unitK ⟨la, r ++ [L, M], 0⟩ N = 3 ∧ N = 1)) : newA ℓ la u b M + ℓ.allow ≤ oldCost ℓ ⟨la, r ++ [L, M], 0⟩ T N := by
  subst hL
  obtain ⟨h1, h2⟩ := channel_first F la _ u b M D le_rfl hb hb' hM hl hD h7
  cases r with
  | nil =>
    have e : Beg.lone ⟨la, [] ++ [u + b + D, M], 0⟩ = false := by unfold Beg.lone; simp
    have r1 : restCost ℓ la 0 [M] = X ℓ.w la 1 M := by rw [rest_one, b0, run_false]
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
    have r1 : restCost ℓ la 0 [u + b + D, M] = X ℓ.w false 1 (u + b + D) + X ℓ.w la 1 M := by rw [rest_cons (by simp), Nat.zero_sub, rest_one, b0, run_false, run_false]
    have r2 := rest_app (ℓ := ℓ) la (S := [u + b + D, M]) (by simp) r
    have := h1 1
    unfold oldCost
    simp only [List.cons_append]
    omega

/-- the old plan with a long ray that is the last one -/
theorem old_last (F : ℓ.Full) {r : List ℕ} {v D L T N : ℕ} (hT : T = 0 ∨ T = 1) (hN : N ≤ 3) (hL : L = v + D) (hv : 7 ≤ v) (hD : 3 ≤ D) : firstCost ℓ 0 true v + ℓ.allow ≤ oldCost ℓ ⟨true, r ++ [L], 0⟩ T N := by
  subst hL
  obtain ⟨h1, h2⟩ := channel_last F _ v D le_rfl hv hD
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
    have r1 : restCost ℓ true 0 [v + D] = X ℓ.w true 1 (v + D) := by rw [rest_one, b0, run_false]
    have r2 := rest_app (ℓ := ℓ) true (S := [v + D]) (by simp) r
    have := h1 1
    unfold oldCost
    simp only [List.cons_append]
    omega

/-! ## One plan for all steps of the unit -/

theorem unit_ge (F : ℓ.Full) (K : ℕ) (hK : K < 4) (T : ℕ) (hT : T < 2) (N : ℕ) (hN : N < 4) (k : ℕ) (hk : k < 5) (h1 : N = 0 ↔ K < 2) (h2 : ¬ (K = 3 ∧ N = 1)) (h3 : ¬ (K = 1 ∧ T = 1 ∧ k < 2)) : 1000 * edgesK K ≤ H ℓ.w K T N k := by
  have a := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 F.unit K (List.mem_range.2 hK)) T (List.mem_range.2 hT)) N (List.mem_range.2 hN)) k (List.mem_range.2 hk)
  have b : decide ((N = 0 ↔ K < 2) ∧ ¬ (K = 3 ∧ N = 1) ∧ ¬ (K = 1 ∧ T = 1 ∧ k < 2)) = true := decide_eq_true ⟨h1, h2, h3⟩
  simp only [b, Bool.not_true, Bool.false_or, decide_eq_true_eq] at a
  exact a

theorem sum_const (E c : ℕ) : ∀ ps : List ℕ, (List.zipWith (fun p x => p * (x + E)) ps (List.replicate ps.length c)).sum = (c + E) * ps.sum
  | [] => by simp
  | p :: ps => by simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.sum_cons, sum_const E c ps]; ring

/-- `Solved`, and no new plan is dearer than the old one by more than `C`: the cost rises by at most `C + E` (`Rule.Fall`, second clause) -/
def SolvedR (ℓ : Line) (C : ℕ) (b : Beg) (A : ℕ → ℤ) (m T N : ℕ) : Prop :=
  let K := unitK b N
  let ps := probs (losses ℓ K)
  (K = 3 ∧ N = 1) ∨ ∃ cs : List ℕ, cs.length = ps.length ∧ (∀ i, i < ps.length → ∃ kd P d R, Plan ℓ b A m T N i (cs.getD i 0) kd P d R) ∧
    (∀ i, i < ps.length → cs.getD i 0 ≤ oldCost ℓ b T N + C) ∧
    (List.zipWith (fun p c => p * (c + ℓ.allow)) ps cs).sum + full (losses ℓ K) * (1000 * edgesK K) ≤
      oldCost ℓ b T N * ps.sum + full (losses ℓ K) * H ℓ.w K T N (if b.lone then 4 else b.l.headD 0 - 1)

theorem SolvedR.solved {C : ℕ} {b : Beg} {A : ℕ → ℤ} {m T N : ℕ} (h : SolvedR ℓ C b A m T N) : Solved ℓ b A m T N := by
  rcases h with h | ⟨cs, h1, h2, -, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨cs, h1, h2, h3⟩

theorem SolvedR.mono {C C' : ℕ} {b : Beg} {A : ℕ → ℤ} {m T N : ℕ} (h : SolvedR ℓ C b A m T N) (hC : C ≤ C') : SolvedR ℓ C' b A m T N := by
  rcases h with h | ⟨cs, h1, h2, h4, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨cs, h1, h2, fun i hi => (h4 i hi).trans (Nat.add_le_add_left hC _), h3⟩

/-- if one plan is good after every loss and cheaper than the old one by `E`, the inequality (8.1) holds -/
theorem solved_const (F : ℓ.Full) {b : Beg} {A : ℕ → ℤ} {m T N c kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (hT : T = 0 ∨ T = 1) (hN : N ≤ 3) (h : ∀ i, i < 6 → Plan ℓ b A m T N i c kd P d R)
    (hc : ¬ (unitK b N = 3 ∧ N = 1) → c + ℓ.allow ≤ oldCost ℓ b T N) (one : T = 1 → N = 0 → b.l.headD 0 ≠ 1 ∨ b.lone = true) : SolvedR ℓ 0 b A m T N := by
  unfold SolvedR
  simp only
  by_cases hu : unitK b N = 3 ∧ N = 1
  · exact Or.inl hu
  · refine Or.inr ⟨List.replicate (probs (losses ℓ (unitK b N))).length c, by simp, fun i hi => ⟨kd, P, d, R, ?_⟩, fun i hi => ?_, ?_⟩
    · have := probs_len (ℓ := ℓ) (unitK b N)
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
      have h1 := unit_ge F (unitK b N) u1 T (by omega) N (by omega) (min k 4) (by omega) u2 hu u3
      rw [H_cap (unitK b N) T (n' := N) (k' := k) rfl (by omega)] at h1
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (hc hu)) (Nat.mul_le_mul_left _ h1)

theorem newCost_A (la : Bool) (u b M : ℕ) : newCost ℓ 0 la 0 (if u = 0 then [b + M] else [u, b + M]) = newA ℓ la u b M := by
  unfold newA
  split_ifs with h
  · rw [new_cons, b0, run_false]; simp [firstCost, restCost]
  · rw [new_cons, b0, run_false, Nat.zero_sub, rest_one, b0, run_false]; simp [firstCost]

theorem newCost_B (v : ℕ) : newCost ℓ 0 true 0 [v] = firstCost ℓ 0 true v := by rw [new_cons, b0, run_false]; simp [firstCost, restCost]

end KagomeFront.Pic.Gen
