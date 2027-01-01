/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.Law
import KagomeFront.LineB.Won
import KagomeFront.LineB.Next
import KagomeFront.LineB.Good

/-! # One unit as a step of the walk, for every line

`Board.fallG`: the real `Fall` between boards.  `unit_stateF`: a cost with `Fare` and `FallF` gives `UnitF`, the statement about one unit in `steps_of_leftF`. -/

namespace KagomeFront

open Pic Cost

open Finset

variable {ℓ : Gen.Line}

/-- the cost of a line as a function of the plan -/
abbrev costG (ℓ : Gen.Line) : List ℕ → ℕ → ℕ → ℕ := fun l T N => Gen.oldCost ℓ ⟨true, l, 0⟩ T N

/-- the steps, the smallest probability and the mean gain of the units `K_0, ..., K_3`: a unit earns at least `800` thousandths on average -/
def Pic.Gen.Line.Num (ℓ : Gen.Line) : Prop := ∀ K : ℕ, 10000 ^ (Gen.losses ℓ K).length ≤ 10 ^ 24 ∧ 800 * 10000 ^ (Gen.losses ℓ K).length ≤ full (Gen.losses ℓ K) * (1000 * edgesK K) ∧ (probs (Gen.losses ℓ K)).length ≤ 6

theorem probs_sumG (G : ℓ.Good) (K : ℕ) : (probs (Gen.losses ℓ K)).sum + full (Gen.losses ℓ K) = 10000 ^ (Gen.losses ℓ K).length ∧ 0 < full (Gen.losses ℓ K) ∧ ∀ p ∈ probs (Gen.losses ℓ K), 0 < p := by
  rcases K with _ | _ | _ | K
  · exact G.fair 0 (by omega)
  · exact G.fair 1 (by omega)
  · exact G.fair 2 (by omega)
  · exact G.fair 3 (by omega)

/-- the cost of a result -/
def Board.Result.costG {B : Board} (ℓ : Gen.Line) (R : B.Result) : ℕ := Gen.oldCost ℓ ⟨true, R.l, 0⟩ R.T R.N
def Board.Result.fare {B : Board} (f : List ℕ → ℕ → ℕ → ℕ) (R : B.Result) : ℕ := f R.l R.T R.N

/-- **`Board.fall` for every line**: (8.1) with Lemmas 7.2 to 7.4 and 8.2 to 8.5 as one step of a walk between boards.  Index `6`: the unit is completed. -/
theorem Board.fallG (Fl : ℓ.Full) (Nu : ℓ.Num) (hu : UnitG ℓ) : ∃ J₀ J₁ : ℕ, ∀ (B : Board) (l : List ℕ) (T N : ℕ), B.Sound l T N → 9 ≤ B.rr → (∀ j, j < 34 → B.g - 1 ≤ B.Γ.D (B.o - 1 - j)) →
    ((Gen.oldCost ℓ ⟨true, l, 0⟩ T N + J₀ : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) →
    ∃ (p : Fin 7 → ℝ) (R : Fin 7 → B.Result), (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, p i = 0 ∨ 1 / 10 ^ 24 ≤ p i) ∧ (∀ i, (R i).costG ℓ ≤ Gen.oldCost ℓ ⟨true, l, 0⟩ T N + J₁) ∧
      ∑ i, p i * (((R i).costG ℓ : ℝ) - (Gen.oldCost ℓ ⟨true, l, 0⟩ T N : ℕ)) ≤ -800 ∧
      1 / 10 ^ 24 ≤ p 6 ∧ ∃ (m : ℕ) (h : B.o + m < B.n), 1 ≤ m ∧ m ≤ 2 ∧ (R 6).t = B.go m h ∧ (N ≠ 0 → l.tail = [] → m = 2) := by
  obtain ⟨J, C, U⟩ := hu
  refine ⟨J + 64 * ℓ.eta + C, C + ℓ.allow, fun B l T N S rm low cheap => ?_⟩
  obtain ⟨r, G⟩ := Board.Fine.goodG Fl (J := J + 64 * ℓ.eta) (by omega) S.fine rm S.rays S.pos S.pos' S.kind low (by push_cast at cheap ⊢; omega)
  obtain ⟨m, h, l', T', N', m1, m2, S', hc, two⟩ := S.successG rm
  have even : ¬ (unitK ⟨true, l, 0⟩ N = 3 ∧ N = 1) := by
    rintro ⟨a, rfl⟩
    rcases l with _ | ⟨L, _ | ⟨L', q⟩⟩
    · have q := S.rays.1
      have on := B.o_lt
      rw [dirs_sum, List.sum_nil] at q
      omega
    · rw [Board.unit_one] at a; simp at a
    · have o := S.odd rfl (by simp)
      have o : L % 2 = 1 := o
      rw [Board.unit_more, if_neg (by omega), if_pos o] at a; omega
  have u := (U B l r T N S.fine rm (G.mono (by omega))).resolve_left even
  obtain ⟨cs, c1, c2, c4, c3⟩ := u
  obtain ⟨s1, s2, s3⟩ := probs_sumG Fl.toGood (unitK ⟨true, l, 0⟩ N)
  obtain ⟨n1, n2, n3⟩ := Nu (unitK ⟨true, l, 0⟩ N)
  generalize probs (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)) = ps at c1 c2 c3 c4 s1 s3 n3
  generalize full (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)) = F at c3 s1 s2 n2
  generalize hZ : 10000 ^ (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length = Z at s1 n1 n2
  have Z0 : 0 < Z := by rw [← hZ]; positivity
  -- the boards
  let R₀ : B.Result := ⟨B.go m h, l', T', N', Or.inl (Board.go_ahead m1 m2 h), rfl, S'⟩
  have ex : ∀ i, ∃ R : B.Result, i < ps.length → R.costG ℓ ≤ cs.getD i 0 + ℓ.allow := fun i => by
    by_cases hi : i < ps.length
    · have b := c4 i hi
      obtain ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6⟩ := c2 i hi (by push_cast at cheap ⊢; omega)
      exact ⟨⟨t, l₁, T₁, N₁, Or.inr w, g, ⟨Ft, a1, a2, a3, a4, fun k => absurd k a5⟩⟩, fun _ => a6⟩
    · exact ⟨R₀, fun k => absurd k hi⟩
  choose Rf hR using ex
  have cost₀ : R₀.costG ℓ + H ℓ.w (unitK ⟨true, l, 0⟩ N) T N (if Beg.lone ⟨true, l, 0⟩ then 4 else l.headD 0 - 1) = Gen.oldCost ℓ ⟨true, l, 0⟩ T N := hc
  let p : ℕ → ℝ := fun i => if i = 6 then (F : ℝ) / Z else ((ps.getD i 0 : ℕ) : ℝ) / Z
  let R : ℕ → B.Result := fun i => if i < ps.length then Rf i else R₀
  have z : (0 : ℝ) < Z := by exact_mod_cast Z0
  have zb : (Z : ℝ) ≤ 10 ^ 24 := by exact_mod_cast n1
  have big : ∀ x : ℕ, 0 < x → 1 / 10 ^ 24 ≤ (x : ℝ) / Z := fun x hx => by
    have : (1 : ℝ) ≤ x := by exact_mod_cast hx
    exact div_le_div₀ (by linarith) this z zb
  have p6 : p 6 = (F : ℝ) / Z := if_pos rfl
  have pi : ∀ i, i < 6 → p i = ((ps.getD i 0 : ℕ) : ℝ) / Z := fun i hi => if_neg (by omega)
  have R6 : R 6 = R₀ := if_neg (by omega)
  have sm := sum_range_getD ps 6 n3
  refine ⟨fun i => p i, fun i => R i, fun i => ?_, ?_, fun i => ?_, fun i => ?_, ?_, ?_, m, h, m1, m2, ?_, two⟩
  · change 0 ≤ p i
    simp only [p]; split_ifs <;> positivity
  · rw [Fin.sum_univ_eq_sum_range p 7, Finset.sum_range_succ, p6, Finset.sum_congr rfl (fun i hi => pi i (Finset.mem_range.1 hi)), ← Finset.sum_div, ← add_div, div_eq_one_iff_eq z.ne']
    rw [← s1, ← sm]; push_cast; rfl
  · change p i = 0 ∨ 1 / 10 ^ 24 ≤ p i
    simp only [p]
    split_ifs with c
    · exact Or.inr (big F s2)
    · rcases Nat.lt_or_ge (i : ℕ) ps.length with c' | c'
      · right
        rw [List.getD_eq_getElem _ _ c']
        exact big _ (s3 _ (List.getElem_mem c'))
      · left; rw [List.getD_eq_default _ _ c']; simp
  · change (R i).costG ℓ ≤ _
    simp only [R]
    split_ifs with c
    · have := hR i c; have := c4 i c; omega
    · omega
  · have key := unit_mean (P := fun i => ps.getD i 0) (v := fun i => (R i).costG ℓ) (c := fun i => cs.getD i 0) (E := ℓ.allow) (W := R₀.costG ℓ) Z0 (by rw [sm]; exact s1) (fun i _ hp => by
      have c : i < ps.length := by
        by_contra c
        exact hp (List.getD_eq_default _ _ (by omega))
      change (R i).costG ℓ ≤ _
      simp only [R, if_pos c]
      exact hR i c) (zip_range ℓ.allow ps cs 6 c1 n3) cost₀ (by rw [sm]; exact c3) n2
    have e : ∑ i : Fin 7, p i * (((R i).costG ℓ : ℝ) - (Gen.oldCost ℓ ⟨true, l, 0⟩ T N : ℕ)) = ∑ i ∈ range 7, p i * (((R i).costG ℓ : ℝ) - (Gen.oldCost ℓ ⟨true, l, 0⟩ T N : ℕ)) :=
      Fin.sum_univ_eq_sum_range (fun i => p i * (((R i).costG ℓ : ℝ) - (Gen.oldCost ℓ ⟨true, l, 0⟩ T N : ℕ))) 7
    change ∑ i : Fin 7, p i * (((R i).costG ℓ : ℝ) - (Gen.oldCost ℓ ⟨true, l, 0⟩ T N : ℕ)) ≤ -800
    rw [e, Finset.sum_range_succ, p6, R6]
    refine le_trans (le_of_eq ?_) key
    congr 1
  · change 1 / 10 ^ 24 ≤ p 6
    rw [p6]; exact big F s2
  · change (R 6).t = _
    rw [R6]

/-- the statement of `Board.fall` for a cost `f` -/
def FallF (f : List ℕ → ℕ → ℕ → ℕ) (η : ℕ) : Prop := ∃ J₀ J₁ : ℕ, ∀ (B : Board) (l : List ℕ) (T N : ℕ), B.Sound l T N → 9 ≤ B.rr → (∀ j, j < 34 → B.g - 1 ≤ B.Γ.D (B.o - 1 - j)) →
    ((f l T N + J₀ : ℕ) : ℤ) ≤ η * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) →
    ∃ (p : Fin 7 → ℝ) (R : Fin 7 → B.Result), (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, p i = 0 ∨ 1 / 10 ^ 24 ≤ p i) ∧ (∀ i, (R i).fare f ≤ f l T N + J₁) ∧
      ∑ i, p i * (((R i).fare f : ℝ) - (f l T N : ℕ)) ≤ -800 ∧
      1 / 10 ^ 24 ≤ p 6 ∧ ∃ (m : ℕ) (h : B.o + m < B.n), 1 ≤ m ∧ m ≤ 2 ∧ (R 6).t = B.go m h ∧ (N ≠ 0 → l.tail = [] → m = 2)

theorem fallF_G (Fl : ℓ.Full) (Nu : ℓ.Num) (hu : UnitG ℓ) : FallF (costG ℓ) ℓ.eta := Board.fallG Fl Nu hu

/-- line A -/
theorem fallF_A (hb : BeginningsK) : FallF costA 616177 := by
  obtain ⟨J₀, J₁, U⟩ := Board.fall hb
  exact ⟨J₀, J₁, fun B l T N S rm low ch => U B l T N S rm low (by push_cast at ch ⊢; exact ch)⟩

variable {c : Params} {K Kf : ℝ}

open Classical in
/-- a result of the unit as a state of the walk -/
theorem next_stateF {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} (P : Fare f η) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (hK₂ : 0 ≤ c.K₂) (s : State c K Kf (lawF f c.n)) (h5 : s.ph ≤ 5) (st : ¬ s.start) (front : ∀ j, |av j (s.B.Γ.p s.B.o)| ≤ c.n / 2) (R : s.B.Result) :
    ∃ t : State c K Kf (lawF f c.n), UnitMove s t ∧ t.V = (R.fare f : ℝ) ∧ t.B = R.t ∧ (s.late → R.t.Ready → t.turn) := by
  obtain ⟨E, Ba, Sm, -, -⟩ := s.legal.2 st (by omega)
  obtain ⟨t, l, T, N, way, hg, S⟩ := R
  obtain ⟨y, M⟩ : ∃ y, (Ahead s.B t ∧ y = s.B.o) ∨ RenewAt s.B t y := by
    rcases way with A | ⟨y, A⟩
    · exact ⟨_, Or.inl ⟨A, rfl⟩⟩
    · exact ⟨y, Or.inr A⟩
  have ta : t.a = s.B.a := by
    rcases M with ⟨A, -⟩ | A
    · exact A.a
    · exact A.a
  have pa := move_base way
  let tag' : ℕ → ℕ := fun i => if i ≤ y ∧ i ≤ s.B.o then s.tag i else s.ph
  have g1 : ∀ i, i ≤ y → i ≤ s.B.o → tag' i = s.tag i := fun i a b => if_pos ⟨a, b⟩
  have g2 : ∀ i, y < i ∨ s.B.o < i → tag' i = s.ph := fun i a => if_neg (by omega)
  have gs : s.B.g = (s.ph : ℤ) := by rw [s.dir_eq, if_pos h5]
  have E' := E.unit (Or.inl gs) hg M g1 g2
  let late' : Prop := s.late ∨ 2 * av (t.g - 1) (t.Γ.p t.o) ≤ av t.g (t.Γ.p t.o)
  refine ⟨{ ph := s.ph, clock := s.clock + 1, start := False, late := late', turn := late' ∧ s.ph ≤ 5 ∧ t.Ready, V := ((f l T N : ℕ) : ℝ), B := t, tag := tag',
            dir_eq := by rw [hg]; exact s.dir_eq, below := fun h => by rw [pa]; exact s.below h, above := fun h h' => by rw [pa]; exact s.above h h',
            cost_ge := fun _ _ => ?_, cost_last := fun _ _ h => ?_, late_of := fun _ _ h => Or.inr h, turn_late := fun h => h.1, tag_le := fun i i1 i2 => ?_, tag_mono := fun i j i1 i2 i3 => ?_,
            mark := (), legal := ⟨fun h j => by rw [pa]; exact s.legal.1 (Or.inr (h.resolve_left id)) j, fun _ _ => ⟨E', Ba.unit way, Sm.unit way front, Iff.rfl, l, T, N, S, rfl⟩⟩, fresh := fun _ _ h => absurd h (Nat.succ_ne_zero _) }, ?_, rfl, rfl, fun h h' => ⟨Or.inl h, h5, h'⟩⟩
  · have a := P.real_ge S; rw [hη]; linarith
  · have a := P.real_last S h; rw [hη]; linarith
  · change tag' i ≤ s.ph
    simp only [tag']
    split_ifs with q
    · exact s.tag_le i (by omega) q.2
    · exact le_rfl
  · change tag' i ≤ tag' j
    simp only [tag']
    split_ifs with q q' q'
    · exact s.tag_mono i j (by omega) i2 q'.2
    · exact s.tag_le i (by omega) q.2
    · omega
    · exact le_rfl
  · refine ⟨by omega, rfl, fun h => h, rfl, way, unit_tag M g1 g2, fun h => ?_, fun h => Or.inl h⟩
    rcases h with h | h
    · exact Or.inl h
    · right
      have h : 2 * av (t.g - 1) (t.Γ.p t.o) ≤ av t.g (t.Γ.p t.o) := h
      rw [hg] at h
      change 2 * av (s.B.g - 1) (t.Γ.p t.o) ≤ av s.B.g (t.Γ.p t.o) + c.K₂
      linarith

/-- **`At.unit` for every line.** -/
theorem unit_stateF {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} (P : Fare f η) (hb : FallF f η) : ∃ J₀ J₁ : ℕ, ∀ (c : Params) (K Kf : ℝ), Room c K Kf → c.η = η → 14 * (η : ℝ) ≤ K → 0 ≤ c.K₂ → (J₀ : ℝ) ≤ c.J + c.K₁ + c.K₃ → (J₁ : ℝ) ≤ c.J → c.p₀ ≤ 1 / 10 ^ 24 → c.q ≤ 800 →
    73 * 1048576 ≤ c.n → UnitF f c K Kf := by
  classical
  obtain ⟨J₀, J₁, U⟩ := hb
  refine ⟨J₀ + 64 * η, J₁, fun c K Kf Rm hη hK hK₂ hJ₀ hJ₁ hp hq hn C s h5 st tu sf RS => ?_⟩
  obtain ⟨E, -, -, -, l, T, N, S, hV⟩ := s.legal.2 st (by omega)
  have rm : 9 ≤ s.B.rr := by
    have h : (9 : ℝ) ≤ ((s.B.rr : ℤ) : ℝ) := sf.2.2 h5
    exact_mod_cast h
  have dg : (ruleOf C).dir s = s.B.g := s.dir_eq.symm
  have cheap : ((f l T N + (J₀ + 64 * η) : ℕ) : ℤ) ≤ η * (advance s.B.g (s.B.Γ.p s.B.n) - advance s.B.g (s.B.Γ.p s.B.a)) := by
    have h := sf.1
    unfold Rule.X Rule.depth at h
    rw [dg, hη] at h
    have h : s.V - η * ((s.B.rr : ℤ) : ℝ) + c.J + c.K₁ + c.K₃ < η * (((advance s.B.g (s.B.Γ.p s.B.n) : ℤ) : ℝ) - ((s.B.rr : ℤ) : ℝ) - ((advance s.B.g (s.B.Γ.p s.B.a) : ℤ) : ℝ)) := h
    rw [hV] at h
    push_cast at hJ₀
    have : (((f l T N + (J₀ + 64 * η) : ℕ) : ℤ) : ℝ) ≤ ((η * (advance s.B.g (s.B.Γ.p s.B.n) - advance s.B.g (s.B.Γ.p s.B.a)) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have far : s.B.a + 34 ≤ s.B.o := P.chain34 S (J := J₀ + 64 * η) (by omega) cheap
  obtain ⟨p, R, p0, p1, p2, r1, r2, p6, m, h, m1, m2, R6, two⟩ := U s.B l T N S rm (low_of Rm hn RS E h5 far) (by push_cast at cheap ⊢; omega)
  choose nx n1 n2 n3 n4 using fun i => next_stateF P hη hK hK₂ s h5 st sf.2.1 (R i)
  let D : Coins (State c K Kf (lawF f c.n)) (Fin 7) := ⟨fun _ => p, fun _ => nx, fun _ => p0, fun _ => p1⟩
  have one : ∀ P : State c K Kf (lawF f c.n) → Prop, P (nx 6) → c.p₀ ≤ (ruleOf D).chance P s := fun P hP => by
    unfold Coins.chance
    have q := Finset.single_le_sum (f := fun i => if P (nx i) then p i else 0) (fun i _ => by split_ifs; exacts [p0 i, le_rfl]) (Finset.mem_univ (6 : Fin 7))
    simp only [if_pos hP] at q
    exact (hp.trans p6).trans q
  have rdy := Board.go_ready h m1 m2
  refine ⟨D, ⟨fun i => ?_, fun i => ?_, ?_⟩, n1, fun lt => ⟨fun hh => ?_, fun _ => ?_⟩⟩
  · rcases p2 i with e | e
    · exact Or.inl e
    · exact Or.inr (hp.trans e)
  · change (nx i).V - s.V ≤ c.J
    rw [n2, hV]
    have : ((R i).fare f : ℝ) ≤ (f l T N : ℕ) + J₁ := by exact_mod_cast r1 i
    linarith
  · change ∑ i, p i * ((nx i).V - s.V) ≤ -c.q
    simp only [n2, hV]
    linarith
  · -- the front is on the last ray: two edges are cut
    have hh : s.B.Γ.D s.B.o = s.B.g ∧ s.B.Γ.D (s.B.o - 1) = s.B.g := hh
    refine one _ (n4 6 lt ?_)
    rw [R6]
    have m2' : m = 2 := two (fun N0 => ?_) ?_
    · rcases rdy with r | ⟨r, -⟩
      · exact r
      · omega
    · rcases S.kind with ⟨r, -, C'⟩ | ⟨-, -, h3⟩
      · have r0 : r = 0 := by have := C'.N; omega
        subst r0
        exact C'.corner (by change s.B.Γ.D (s.B.o - 1 - 0) - s.B.Γ.D s.B.o = 0; rw [Nat.sub_zero, hh.1, hh.2]; ring)
      · have := S.fine.a_lt; omega
    · have f := dirs_last l 0 (by rintro rfl; have a := S.rays.1; rw [dirs_sum, List.sum_nil] at a; have := s.B.o_lt; omega) S.pos
      rw [S.rays.1] at f
      have on := s.B.o_lt
      have e := S.rays.2 (s.B.n - s.B.o - 1) (by omega)
      rw [show s.B.o + (s.B.n - s.B.o - 1) = s.B.n - 1 by omega, s.B.last (s.B.n - 1) (by omega), f, hh.1] at e
      rw [← List.length_eq_zero_iff, List.length_tail]; omega
  · refine one _ ?_
    rcases rdy with r | ⟨-, r⟩
    · exact Or.inl (n4 6 lt (by rw [R6]; exact r))
    · right; change (nx 6).B.Half; rw [n3, R6]; exact r

end KagomeFront
