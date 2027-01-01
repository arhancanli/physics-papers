/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.Legal
import KagomeFront.LineB.Meet
import KagomeFront.WholeNext

/-! # Lemma 8.2 with Lemmas 7.3 and 7.4 between boards, for every line

`legalise_wholeG`: every plan of `Board.PlanWG` leads to a new board; `unit_wholeG`: one unit, from `BeginningsK`.  `UnitG`: the statement. -/

namespace KagomeFront

open Cost Pic

variable {ℓ : Gen.Line}

/-- the price of the new plan followed by the rest: the allowance is paid once, for the first run -/
theorem join_costG {kd y q₀ : ℕ} {r X : List ℕ} (hX : X ≠ []) (c : Gen.newCost ℓ kd false 0 (q₀ :: r) = y) (z : Fin 6) (hz : kd ≠ 1 ∧ z = 0 ∨ kd = 1 ∧ 2 ≤ z.val) :
    Priced.planP ℓ.w (Gen.price ℓ) z q₀ (r ++ X) ≤ y + Gen.restCost ℓ true 0 X + ℓ.allow := by
  have hr : (r ++ X).isEmpty = false := by simp [hX]
  have c' : Gen.firstCost ℓ kd false q₀ + Gen.restCost ℓ false 0 r = y := by
    rw [← c, Gen.new_cons, b0, Gen.run_false, Bool.false_and, Nat.zero_sub]
  have e : Gen.firstCost ℓ kd (r ++ X).isEmpty q₀ + Gen.restCost ℓ true 0 (r ++ X) = y + Gen.restCost ℓ true 0 X := by
    rw [hr, Gen.rest_split true hX r, ← c', Nat.add_assoc]
  rcases hz with ⟨h, rfl⟩ | ⟨rfl, h⟩
  · exact price_left h e
  · exact price_tip z h e

/-- where the joined path starts, and its price -/
theorem Board.join_beginsG (Fl : ℓ.Full) {B : Board} {l : List ℕ} {b : Beg} {m T N i y kd v b₀ : ℕ} {P : ℤ × ℤ} {d d' : ℤ} {R X l' : List ℕ} {F : List ℤ} {Dead : ℤ × ℤ → Prop} (S : Setting B.n B.a B.o B.gt F) (hS : S.Γ = B.turned)
    (ao : B.a < B.o) (hm : m ≤ B.o - B.a) (i6 : i < 6) (p : Gen.Plan ℓ b B.back m T N i y kd P d R) (hb : b.last = false) (hl : b.lg = 0) (hX : X ≠ []) (hXX : ∀ x ∈ X, 2 ≤ x)
    (dd : ∀ q, Dead q → Pic.dead (if T = 1 then N else 3) i q = true)
    (hv : v < (dirs d R).length) (con : 0 < v → ∃ k, B.a ≤ k ∧ k ≤ B.o ∧ B.turned.p k = node P (dirs d R) v)
    {pre : List ℕ} {q : ℕ} (e : R = pre ++ q :: l') (b1 : 1 ≤ b₀) (b2 : b₀ ≤ q) (b3 : pre.sum + q = v + b₀) (hd : d' = d - (pre.length : ℕ)) :
    ∃ ex, S.Begins Dead (node P (dirs d R) v) d' ex ∧ (ex = 0 → Priced.Rel ℓ.w (Gen.price ℓ) (y + Gen.restCost ℓ true 0 X + ℓ.allow) 0 0 (b₀ :: (l' ++ X))) ∧
      (ex = 1 → ∀ z : Fin 6, 2 ≤ z.val → Priced.planP ℓ.w (Gen.price ℓ) z b₀ (l' ++ X) ≤ y + Gen.restCost ℓ true 0 X + ℓ.allow) := by
  have on := B.o_lt
  obtain ⟨q₀, r₀, hR⟩ : ∃ q₀ r₀, R = q₀ :: r₀ := by
    cases R with
    | nil => exact absurd p.first (by simp)
    | cons q r => exact ⟨q, r, rfl⟩
  have q1 : 1 ≤ q₀ := by have := p.first; rw [hR] at this; exact this
  have cost : Gen.newCost ℓ kd false 0 (q₀ :: r₀) = y := by
    have c := p.cost_eq
    have pl : b.place d = 0 := by unfold Beg.place; rw [if_pos hl]
    rwa [pl, hb, hR] at c
  have big : ∀ x ∈ r₀ ++ X, 2 ≤ x := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact p.two x (by rw [hR]; exact hx)
    · exact hXX x hx
  have el : q₀ :: (r₀ ++ X) = pre ++ q :: (l' ++ X) := by rw [← List.cons_append, ← hR, e, List.append_assoc, List.cons_append]
  rcases Nat.eq_zero_or_pos v with v0 | v0
  · clear con
    have p0 : pre = [] := by
      cases pre with
      | nil => rfl
      | cons p' pre =>
        exfalso
        have : p' = q₀ := by rw [e] at hR; exact (List.cons.inj hR).1
        rw [List.sum_cons] at b3; omega
    subst p0
    rw [List.nil_append] at el
    obtain ⟨e1, e2⟩ := List.cons.inj el
    rw [List.sum_nil] at b3
    have eb : b₀ = q₀ := by omega
    rw [← e2, v0, node_zero, eb]
    have dq : d' = d := by rw [hd]; simp
    have start : ∀ j, j ≤ m → P = nd B.back j → ∃ k, B.a ≤ k ∧ k ≤ B.o ∧ S.Γ.p k = P := fun j j1 j2 => ⟨B.o - j, by omega, by omega, by rw [hS, j2, Board.nd_turned B j (by omega)]⟩
    have zero : kd ≠ 1 → Priced.Rel ℓ.w (Gen.price ℓ) (y + Gen.restCost ℓ true 0 X + ℓ.allow) 0 0 (q₀ :: (r₀ ++ X)) := fun h => Priced.Rel.start 0 (join_costG hX cost 0 (Or.inl ⟨h, rfl⟩)) q1 (by simp) big
    rcases p.start with ⟨h, j, j1, j2, -⟩ | ⟨h, j, j1, j2, j3, j4, j5⟩ | ⟨h, -, -, h1, h2, -⟩
    · exact ⟨0, Or.inl ⟨rfl, start j j1 j2⟩, fun _ => zero (by omega), fun h => absurd h (by omega)⟩
    · have ho : j < B.o := by omega
      have e1 : B.turned.D (B.o - (j + 1) + 1) = out B.back j := by rw [show B.o - (j + 1) + 1 = B.o - j by omega, Board.out_turned B (by omega)]
      have e2 : B.turned.D (B.o - (j + 1)) = B.back j := (Board.back_turned B ho).symm
      refine ⟨1, Or.inr ⟨rfl, fun h' => ?_, B.o - (j + 1), by omega, by omega, ?_, ?_, ?_, fun k' k1 k2 k3 h' => ?_⟩, fun h => absurd h (by omega), fun _ z hz => join_costG hX cost z (Or.inr ⟨h, hz⟩)⟩
      · have := p.alive.2 (by omega)
        rw [dd _ h'] at this; exact absurd this (by decide)
      · rw [hS, e1, e2]; omega
      · rw [hS, e2, dq]; exact j3
      · rw [hS, Board.fin_back B ho]; exact j4
      · rw [hS] at k3 h'
        refine j5 (Or.inr (Or.inr ⟨B.o - (k' + 1), by omega, fun e => ?_, ?_⟩))
        · rw [Board.back_turned B (by omega), Board.out_turned B (by omega), show B.o - (B.o - (k' + 1) + 1) = k' by omega, show B.o - (B.o - (k' + 1)) = k' + 1 by omega] at e
          omega
        · rw [← Board.fin_back B (by omega), show B.o - (B.o - (k' + 1) + 1) = k' by omega, ← dq]; exact h'
    · exact ⟨0, Or.inl ⟨rfl, start N h1 h2⟩, fun _ => zero (by omega), fun h => absurd h (by omega)⟩
  · obtain ⟨k₀, kk⟩ := con v0
    clear con
    have cut : pre = [] → b₀ + 1 + 0 ≤ q := fun h => by rw [h, List.sum_nil] at b3; omega
    refine ⟨0, Or.inl ⟨rfl, by rw [hS]; exact ⟨k₀, kk⟩⟩, fun _ => ?_, fun h => absurd h (by omega)⟩
    by_cases hk : kd = 1
    · have H : Priced.Rel ℓ.w (Gen.price ℓ) (y + Gen.restCost ℓ true 0 X + ℓ.allow) 2 0 (q₀ :: (r₀ ++ X)) := Priced.Rel.start 0 (join_costG hX cost 2 (Or.inr ⟨hk, by decide⟩)) q1 (fun h => absurd h (by decide)) big
      exact Priced.Rel.cut Fl.loop H el b1 cut b2
    · have H : Priced.Rel ℓ.w (Gen.price ℓ) (y + Gen.restCost ℓ true 0 X + ℓ.allow) 0 0 (q₀ :: (r₀ ++ X)) := Priced.Rel.start 0 (join_costG hX cost 0 (Or.inl ⟨hk, rfl⟩)) q1 (by simp) big
      exact Priced.Rel.cut Fl.loop H el b1 cut b2

theorem Board.next_of_turnedG {B : Board} (F : B.Fine) {i σ c : ℕ} (i6 : i < 6) {D : ℤ × ℤ → Prop} (L : Lost B.turned B.gt B.a (B.o + i / 3) D) (H : Done1 B.turned B.gt B.a (B.o + i / 3) D σ ℓ.w c) : B.NextG ℓ c := by
  have C' : Carried (fun q => turnV (-(B.Γ.D B.o)) (q - 0) + B.Γ.p B.o) (- -(B.Γ.D B.o)) B.turned B.Γ :=
    ⟨fun j => by change B.Γ.p j = turnV (-(B.Γ.D B.o)) (turnV (B.Γ.D B.o) (B.Γ.p j - B.Γ.p B.o) - 0) + B.Γ.p B.o; rw [sub_zero, turnV_back, sub_add_cancel],
      fun j => by change B.Γ.D j = B.Γ.D j - B.Γ.D B.o + - -(B.Γ.D B.o); ring⟩
  have hD : ∀ q, (fun q => D (turnV (B.Γ.D B.o) (q - B.Γ.p B.o))) (turnV (-(B.Γ.D B.o)) (q - 0) + B.Γ.p B.o) ↔ D q := fun q => by
    change D (turnV (B.Γ.D B.o) (turnV (-(B.Γ.D B.o)) (q - 0) + B.Γ.p B.o - B.Γ.p B.o)) ↔ _
    rw [add_sub_cancel_right, sub_zero, turnV_back']
  have H' := Done1.carry (Dead' := fun q => D (turnV (B.Γ.D B.o) (q - B.Γ.p B.o))) H (motion (-(B.Γ.D B.o)) 0 (B.Γ.p B.o)) C' hD
  have L' := Lost.carry (Dead' := fun q => D (turnV (B.Γ.D B.o) (q - B.Γ.p B.o))) L (motion (-(B.Γ.D B.o)) 0 (B.Γ.p B.o)) C' hD
  rw [show B.gt + - -(B.Γ.D B.o) = B.g by unfold Board.gt; ring] at H' L'
  exact F.doneG L' (by omega) H'

theorem Board.join_nextG (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) {B : Board} {l : List ℕ} {r T N J₀ : ℕ} (F : B.Fine) (room : 9 ≤ B.rr) (h : B.GoodL ℓ l r T N J₀) (hJ : 26 * ℓ.eta ≤ J₀) {k m i y kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (i6 : i < 6)
    (k1 : 1 ≤ k) (kl : k < l.length) (hm : m ≤ B.o - B.a) (p : Gen.Plan ℓ ⟨false, l.take k, 0⟩ B.back m T N i y kd P d R)
    (us : ∀ q ∈ (nodes (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k))).tail ++ tips (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k) ++ [-(l.length : ℤ)]),
      ¬ DeadW B.back (B.o - B.a) r (l.headD 0) i q)
    (cheap' : ((y + Gen.restCost ℓ true 0 (l.drop k) + 26 * ℓ.eta : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a))) : B.NextG ℓ (y + Gen.restCost ℓ true 0 (l.drop k) + ℓ.allow) := by
  have hl := h.rays
  have hL := h.lengths
  have ao := F.a_lt
  have on := B.o_lt
  have K := h.cls.kind
  obtain ⟨hT, hN⟩ := K.small
  have c4 : (if T = 1 then N else 3) < 4 := by split_ifs <;> omega
  have old : ((Gen.oldCost ℓ ⟨true, l, 0⟩ T N + 20 * ℓ.eta : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) :=
    le_trans (Int.ofNat_le.2 (Nat.add_le_add_left (le_trans (Nat.mul_le_mul_right _ (by norm_num)) hJ) _)) h.cheap
  have dd : ∀ q, DeadW B.back (B.o - B.a) r (l.headD 0) i q → Pic.dead (if T = 1 then N else 3) i q = true := fun q hq => deadW_dead h.cls h.far i6 hq
  obtain ⟨L₁, L₀⟩ := Board.lost_whole (r := r) (K := l.headD 0) i6 hT hN dd (Board.lost_ofG Fl F i6 room hl (Board.lengths_two hL) K old) ao
  obtain ⟨ltk, s1, s2, sn, two⟩ := Board.parts hl hL k1 kl
  have a4 : (R.sum : ℤ) + (l.drop k).sum + 5 ≤ advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a) := by
    have a2 := p.cost_eq
    have pl : Beg.place ⟨false, l.take k, 0⟩ d = 0 := rfl
    rw [pl] at a2
    exact Gen.short_arith Fl (Gen.new_big Fl kd false p.two) a2 (Gen.restCost_ge Fl true (l.drop k) two) cheap'
  have hX : l.drop k ≠ [] := by rw [← List.length_pos_iff, List.length_drop]; omega
  have l0 : 0 < (dirs 0 l).length := by have := hl.1; omega
  obtain ⟨S, hS⟩ : ∃ S : Setting B.n B.a B.o B.gt (dirs 0 l), S.Γ = B.turned := ⟨Board.setting hl (List.prefix_refl _) l0, rfl⟩
  obtain ⟨v, hv, con, fit⟩ := Board.join_fitsR (h.room Fl hJ) k1 kl hm p.toPic a4
  have con' : 0 < v → ∃ k, B.a ≤ k ∧ k ≤ B.o ∧ B.turned.p k = node P (dirs d R) v := fun v0 => by
    rcases con with ⟨A, a1, a2, a3, -⟩ | ⟨v1, -⟩
    · exact ⟨A + 1, a1, a2, a3⟩
    · omega
  clear con
  have al : ∀ t, 1 ≤ t → t ≤ ((dirs d R).drop v ++ dirs (-k) (l.drop k)).length → ¬ DeadW B.back (B.o - B.a) r (l.headD 0) i (node (node P (dirs d R) v) ((dirs d R).drop v ++ dirs (-k) (l.drop k)) t) :=
    fun t t1 t2 => Board.join_aliveR (h.room Fl hJ) i6 p.toPic us hv t1 t2
  -- the joined path as a list of rays
  obtain ⟨pre, q, l', b₀, e, b1, b2, b3, e5⟩ := drop_dirs (l := R) (d := d) (s := v) (by rwa [dirs_sum] at hv)
  obtain ⟨ex, st, c0, c1⟩ := Board.join_beginsG Fl (l := l) S hS ao hm i6 p rfl rfl hX two dd hv con' e b1 b2 b3 rfl
  clear con'
  have R0 : R ≠ [] := by rw [e]; simp
  have pos := lengths_pos hL
  have posR := pos_of_two p.first p.two
  have dk := join_dir (a := l.take k) p.fits (by rw [← List.length_pos_iff, ltk]; omega) R0 (fun x hx => pos.2 x (List.mem_of_mem_take hx)) posR
  rw [ltk] at dk
  have joined : (dirs d R).drop v ++ dirs (-k) (l.drop k) = dirs (d - (pre.length : ℕ)) (b₀ :: (l' ++ l.drop k)) := by
    have e6 : d - (pre.length : ℕ) - ((b₀ :: l').length : ℕ) = -(k : ℤ) := by
      rw [← dk, e, List.length_append, List.length_cons, List.length_cons]; push_cast; ring
    rw [e5, ← List.cons_append, dirs_append, e6]
  rw [joined] at fit al
  have big : ∀ x ∈ l' ++ l.drop k, 2 ≤ x := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact p.two x (tail_split e x hx)
    · exact two x hx
  -- the dead nodes next to the front
  have F0 : B.turned.p B.o = (0, 0) := B.turned_front
  have D0 : B.turned.D B.o = 0 := sub_self _
  have rim : S.Rim (DeadW B.back (B.o - B.a) r (l.headD 0) i) (node P (dirs d R) v) := by
    unfold Setting.Rim
    rw [hS]
    by_cases hP : node P (dirs d R) v = (0, 0)
    · left
      have v0 : v = 0 := by
        by_contra v0
        have := p.alive.1 _ (List.mem_append_left _ (node_tail _ P v (by omega) hv.le))
        rw [hP, dead_front _ c4 i i6] at this; exact absurd this (by decide)
      rw [v0, node_zero] at hP
      obtain ⟨r1, r2⟩ := Board.rim_front K ao i6 hm p.toPic hP
      exact ⟨r1, fun e he => r2 e (dd _ he)⟩
    · exact Or.inr ⟨by rw [F0]; exact deadW_zone (dead_front 3 (by omega) i i6) (by decide) (by decide) (by decide) (by dsimp only; omega), fun h => hP (h.symm.trans F0)⟩
  have tip1 : i / 3 = 1 → DeadW B.back (B.o - B.a) r (l.headD 0) i (S.Γ.fin B.o) := fun h3 => by
    unfold Walk.fin
    rw [hS, B.turned.step B.o on, F0, D0]
    exact deadW_zone ((dead_ahead 3 (by omega) i i6).2.2 (by omega)) (by decide) (by decide) (by decide) (by rw [h3]; decide)
  -- the joined path is short
  have short : ((b₀ + (l' ++ l.drop k).sum : ℕ) : ℤ) + 1 + advance B.gt (S.Γ.p B.a) + ((0 + 1 : ℕ) : ℤ) < advance B.gt (S.Γ.p B.n) := by
    have a5 : b₀ + l'.sum ≤ R.sum := by rw [e, List.sum_append, List.sum_cons]; omega
    have a6 : ((b₀ + (l' ++ l.drop k).sum : ℕ) : ℤ) ≤ (R.sum : ℤ) + (l.drop k).sum := by
      rw [List.sum_append, ← Nat.cast_add]; exact Int.ofNat_le.2 (by omega)
    rw [hS, Board.turned_adv, Board.turned_adv]
    rw [show ((0 + 1 : ℕ) : ℤ) = 1 from rfl]
    linarith
  rw [← hS] at L₁ L₀
  have res := S.done_relP (κ := i / 3) (σ := 0) (by omega) L₀ L₁ tip1 (by have := hl.1; omega) (fun k' k1 k2 k3 j hj => by rw [hS] at k3 ⊢; exact Board.ends_turned F k1 (by omega) k3 j hj)
    fit b1 big st rim short (fun t t1 t2 => al t t1 (by rw [dirs_sum, List.sum_cons]; exact t2)) Fl.loop Mo c0 c1
  rw [hS] at L₁ res
  exact Board.next_of_turnedG F i6 L₁ res

/-- **Lemma 8.2 with Lemmas 7.3 and 7.4, between boards, for every line** (`46 η` of reserve) -/
theorem legalise_wholeG (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) (B : Board) (l : List ℕ) (r T N i x : ℕ) (F : B.Fine) (room : 9 ≤ B.rr) (h : B.GoodL ℓ l r T N (46 * ℓ.eta)) (i6 : i < 6)
    (cheap' : ((x + 46 * ℓ.eta : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a))) (p : B.PlanWG ℓ l r T N i x) : B.NextG ℓ (x + ℓ.allow) := by
  have m1 : ∀ z : ℕ, ((z + 20 * ℓ.eta : ℕ) : ℤ) ≤ ((z + 46 * ℓ.eta : ℕ) : ℤ) := fun z => Int.ofNat_le.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by norm_num)) _)
  have m2 : ∀ z : ℕ, ((z + 26 * ℓ.eta : ℕ) : ℤ) ≤ ((z + 46 * ℓ.eta : ℕ) : ℤ) := fun z => Int.ofNat_le.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by norm_num)) _)
  rcases p with ⟨m, kd, P, d, R, hm, p⟩ | ⟨k, m, y, kd, P, d, R, k1, kl, -, hm, p, rfl, us⟩
  · exact legaliseG Fl Mo B l T N i x { fine := F, room := room, plan := h.rays, pos := (lengths_pos h.lengths).2, pos' := Board.lengths_two h.lengths, cheap := (m1 _).trans h.cheap, cheap' := (m1 _).trans cheap', step := i6, picture := ⟨m, kd, P, d, R, h.cls.kind, hm, p⟩ }
  · exact Board.join_nextG Fl Mo F room h (Nat.mul_le_mul_right _ (by norm_num)) i6 k1 kl hm p us ((m2 _).trans cheap')

theorem probs_sixG (K : ℕ) : (probs (Gen.losses ℓ K)).length ≤ 6 := by
  rcases K with _ | _ | _ | K <;> simp [Gen.losses, probs]

/-- **One unit of a line**: after the loss of any step of the unit there is a new board with a plan of the cost that (8.1) asks for.  `cs`: the costs of the new plans before the constant allowance. -/
def UnitG (ℓ : Gen.Line) : Prop := ∃ J C : ℕ, ∀ (B : Board) (l : List ℕ) (r T N : ℕ), B.Fine → 9 ≤ B.rr → B.GoodL ℓ l r T N J →
  let K := unitK ⟨true, l, 0⟩ N
  let ps := probs (Gen.losses ℓ K)
  (K = 3 ∧ N = 1) ∨ ∃ cs : List ℕ, cs.length = ps.length ∧
    (∀ i, i < ps.length → ((cs.getD i 0 + J : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) → B.NextG ℓ (cs.getD i 0 + ℓ.allow)) ∧
    (∀ i, i < ps.length → cs.getD i 0 ≤ Gen.oldCost ℓ ⟨true, l, 0⟩ T N + C) ∧
    (List.zipWith (fun p c => p * (c + ℓ.allow)) ps cs).sum + full (Gen.losses ℓ K) * (1000 * edgesK K) ≤
      Gen.oldCost ℓ ⟨true, l, 0⟩ T N * ps.sum + full (Gen.losses ℓ K) * H ℓ.w K T N (if Beg.lone ⟨true, l, 0⟩ then 4 else l.headD 0 - 1)

theorem unit_wholeG (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) (hb : Gen.BeginningsK ℓ) : UnitG ℓ := by
  obtain ⟨J₁, C, W⟩ := Gen.whole_w Fl hb
  refine ⟨J₁ + 46 * ℓ.eta, C, fun B l r T N F room h => ?_⟩
  intro K ps
  rcases W B l r T N (h.mono (Nat.le_add_right _ _)) with s | ⟨cs, c1, c2, c4, c3⟩
  · exact Or.inl s
  · refine Or.inr ⟨cs, c1, fun i hi ch => ?_, c4, c3⟩
    have i6 : i < 6 := lt_of_lt_of_le hi (probs_sixG _)
    exact legalise_wholeG Fl Mo B l r T N i _ F room (h.mono (Nat.le_add_left _ _)) i6 (le_trans (Int.ofNat_le.2 (Nat.add_le_add_left (Nat.le_add_left _ _) _)) ch) (c2 i hi)

end KagomeFront
