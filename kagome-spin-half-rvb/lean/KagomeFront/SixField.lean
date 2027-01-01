/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.KeepLoss
import KagomeFront.QuietField
import KagomeFront.LooksSwap
import KagomeFront.SeesArmBand
import KagomeFront.SeesArmLeft
import KagomeFront.FreshAll

/-! # THE FIELD `six`: a unit in the phases 0 to 5 against the fitting states, for `I = InvW x n`

PAPER (l. 279, 302, 307, 441 to 448, 568).  Let `f` be the front; `front_I` says where it is.
1. Front, next node and end of the line (distance at most 2 from `f`) are SEATS: they and their six neighbours lie in the region, and no edge at them belongs to `K'`.  Phases 0 to 3: every node at distance 5 is strictly right of `K'`; 4: column at most -50;
 5: the raise is not due, so `-2x - y ≥ w + 7` at `f` and `≥ w + 3` at the seats, which are left of `K'`.  Seats give `room`, `opn` (`Board.Fine.fresh`) and the seven windows (`num_end`).
2. A window lies within 11 fine steps of `3 f` (`near_win`): it misses the core, and every step at a coarse node farther than 4 from `f` keeps a triangle outside.  So `K'` (phases 0 to 4) and the memory (4: sectors) are kept; in phase 5 `unit_keep` and `arm_kept` (`memO`).
3. `off`: where the new plan starts.  The NEW STATE `t i` is a premise of the field; its record is the component `State.legal` (Lawful.lean:50) of the type `WalkF`.  At the place of use `t i` comes from `unit_E` (AssembledE.lean:31): `unit_K` proves its part `lawK` from distances alone,
 before `KeepU.loss` is used, and `KeepU` (`keep_I`, KeepLoss.lean) does not name `six`; `runs_W` (CoreStates.lean:158) hands `t` over.  So there is no circle.  Phases 0 to 3: clause `right` of `t i`; 5: `lawK_left` of `t i`; 4: the start is a node or an end of the OLD chain (`ends_geo`), `p_a` has column 0, so `Round` gives tags at least 2.
Only for lines with the numbers of the table `seven` (line A): with .0438 (B) or .0111 (C) in the list `NumC` is not met. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

/-- a node of the region with its six neighbours, no edge of `K₀` at it -/
structure Seat (Ω : Set (ℤ × ℤ)) (K₀ : Set Win.Step) (v : ℤ × ℤ) : Prop where
  here : v ∈ Ω
  fan : ∀ e, e < 6 → v + U e ∈ Ω
  off : ∀ e, e < 6 → ∀ q ∈ fine v e, q ∉ K₀

theorem nr_U (v : ℤ × ℤ) {e : ℕ} (he : e < 6) : Nr 1 (v + U e) v := by
  have h : U e = u (e : ℤ) := by rw [u_dir6, show dir6 (e : ℤ) = e by unfold dir6; omega]
  rw [h]; exact nr_u v e

theorem beg_or (B : Board) (i : ℕ) : B.beg i = B.Γ.p B.o ∨ B.beg i = B.Γ.p (B.o + 1) := by
  by_cases h : i / 3 = 0
  · exact Or.inl (by unfold Board.beg; rw [if_pos h, add_zero])
  · exact Or.inr (by unfold Board.beg; rw [if_neg h, ← B.Γ.step B.o B.o_lt])

/-- a step at a coarse node farther than 4 from the front keeps a triangle outside of the window -/
theorem kept_far {B : Board} {z : Cell} {i : ℕ} {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) {q : Win.Step} (h : q ∈ fine X d) (far : ¬ Nr 4 X (B.Γ.p B.o)) : z.Kept (B.stepAt i) q :=
  keep_of (K₀ := {q}) (fun e he => by
    obtain rfl := Set.mem_singleton_iff.1 he
    obtain ⟨a, b⟩ := fine_at d6 h
    refine ⟨a, fun c => far ?_⟩
    unfold hexa at b c; unfold Nr; simp only at b c; omega) q rfl

/-- **a unit from its three seats** -/
theorem unitW_seats {x : ℕ → ℤ} {N : ℕ} {Ω₀ : Set (ℤ × ℤ)} {f₁ : ℝ} {Z : Set Cell} {A : Past} {B : Board} {K : ℕ} {Rs : Fin 7 → Board} (hF : B.Fine) (kd : K < 2 ↔ B.Γ.D B.o ≠ B.Γ.D (B.o - 1))
    (s0 : Seat Ω₀ (kSteps x N) (B.Γ.p B.o)) (s1 : Seat Ω₀ (kSteps x N) (B.Γ.p (B.o + 1))) (s2 : Seat Ω₀ (kSteps x N) (B.Γ.fin B.o)) (hZ : ∀ u ∈ Z, FitsInZ Ω₀ (kSteps x N) B u ∧ u.Coarse ∧ ∀ q ∈ kSteps x N, q ∈ u.M)
    (co : ∀ T ∈ core, ¬ hexa 11 (T.1.1 - 3 * (B.Γ.p B.o).1, T.1.2 - 3 * (B.Γ.p B.o).2)) (kp : ∀ u ∈ Z, ∀ i, i < 6 → ∀ q ∈ kSteps x N, (u.cuts (B.steps i)).Kept (B.stepAt i) q)
    (loss : ∀ i : Fin 7, (i : ℕ) < (losses K).length → Geo B (Rs i) i) (off : ∀ i : Fin 7, (i : ℕ) < (losses K).length → (Rs i).Off (kSteps x N))
    (arm : ∀ u ∈ Z, ∀ i, i < 6 → ∀ q ∈ armSteps A.p A.e, (u.cuts (B.steps i)).Kept (B.stepAt i) q) : UnitW Ω₀ (kSteps x N) f₁ Z A B ((losses K).map fun f : ℕ => (f : ℝ) / 10000) Rs := by
  have l6 : (losses K).length ≤ 6 := by unfold losses; split <;> simp
  have e : ((losses K).map fun f : ℕ => (f : ℝ) / 10000).length = (losses K).length := List.length_map _
  have o2 : B.o + 1 < B.n := by have := hF.two_edges; omega
  have d6 := dir6_lt (B.Γ.D B.o)
  have sb : ∀ i, Seat Ω₀ (kSteps x N) (B.beg i) := fun i => by rcases beg_or B i with h | h <;> rw [h] <;> assumption
  have W : UnitAway Ω₀ (kSteps x N) B (losses K).length := ⟨⟨s0.here, s0.fan⟩, s1.fan, fun _ => s2.fan, s0.off, fun _ => s1.off, fun _ => B.left_next o2, fun _ ne => B.left_tip le_rfl o2 ne⟩
  refine ⟨by rw [e]; exact l6, fun _ => o2, fun i _ => ⟨(sb i).here, (sb i).fan _ d6⟩, fun u hu i hi => ?_, fun u hu i hi => kp u hu i (by omega), fun u hu i hi => ?_, by rw [e]; exact loss, by rw [e]; exact off, fun u hu i hi => arm u hu i (by omega)⟩
  · rw [e] at hi
    have f : Win.stp (B.stepAt i).1 (B.stepAt i).2 ∈ fine (B.beg i) (dir6 (B.Γ.D B.o)) := mem_fine (Nat.mod_lt i (by decide))
    have F := hF.fresh (K₀ := kSteps x N) (by omega : i < 6) ((sb i).off _ d6 _ f)
    intro h
    rcases (Cell.mem_cuts _ _).1 h with h | ⟨v, v1, v2⟩
    · rcases (hZ u hu).1.only _ _ d6 (sb i).here ((sb i).fan _ d6) _ f h with h | h | h
      exacts [F.chain h, F.line h, F.given h]
    · exact F.tried v v1 v2
  · rw [e] at hi
    obtain ⟨F, cs, inK⟩ := hZ u hu
    obtain ⟨j, l, ej⟩ := num_end (m := windowModel) (fun _ _ j l => ⟨j, l, rfl⟩) F hF cs (whole_k x N) inK (fun _ => o2) W s1.off (fun _ => s2.off) kd i hi
    rw [List.getElem_map]
    exact ⟨fun T hT h => co T hT (near_win h), Or.inl ⟨j, l, ej⟩⟩

theorem ball_near {f v : ℤ × ℤ} {n : ℝ} {R r : ℤ} (h : Nr r v f) (fr : ∀ j, |av j f| ≤ n / 2) (hn : n / 2 + r ≤ R) : v ∈ ball R := by
  have key : ∀ j, advance j f + r ≤ R := fun j => by
    have h := (abs_le.1 (fr j)).2
    unfold av at h
    have : ((advance j f + r : ℤ) : ℝ) ≤ (R : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have a0 : f.1 + r ≤ R := by simpa [advance, adv] using key 0
  have a1 : f.1 + f.2 + r ≤ R := by simpa [advance, adv] using key 1
  have a2 : f.2 + r ≤ R := by simpa [advance, adv] using key 2
  have a3 : -f.1 + r ≤ R := by simpa [advance, adv] using key 3
  have a4 : -f.1 - f.2 + r ≤ R := by simpa [advance, adv] using key 4
  have a5 : -f.2 + r ≤ R := by simpa [advance, adv] using key 5
  unfold Nr at h
  change hexa R v
  unfold hexa; omega

theorem right_ne {x : ℕ → ℤ} {v : ℤ × ℤ} (h : NodeRight x v) (b : ℕ) : v ≠ kn x b := fun e => lt_irrefl (x b) ((h b (by rw [e]; rfl)).trans_eq (by rw [e]; rfl))

section
variable {ℓ : Gen.Line} {J : ℝ} {J₀ : ℕ} {δ c₂ ps pc n : ℝ} {lam : ℕ} {x : ℕ → ℤ} {w : ℤ}

/-- the front is far from the origin -/
theorem front_far (e1 : (1 : ℝ) ≤ ℓ.eta) (hJ : 2 * (ℓ.eta : ℝ) ≤ J) (hn : 30 * 1048576 ≤ n) (k : KLine x w) (s : WalkF ℓ (cstL ℓ J J₀ δ c₂ lam ps pc n) lam x w (InvW x n)) (p5 : s.ph ≤ 5) (ns : ¬ s.start) (ty : s.Typical) :
    7 ≤ (s.B.Γ.p s.B.o).1 ∨ 7 ≤ (s.B.Γ.p s.B.o).2 ∨ 7 ≤ -(s.B.Γ.p s.B.o).1 ∨ 7 ≤ -(s.B.Γ.p s.B.o).2 := by
  rcases Nat.eq_zero_or_pos s.ph with p0 | p1
  · exact Or.inl (col0_I e1 hJ k s p0 ns ty s.B.o le_rfl s.B.o_lt.le)
  have Sec := (ty.2.2 p1).2 p5
  have dd : (ruleOf (Coins.still (WalkF ℓ (cstL ℓ J J₀ δ c₂ lam ps pc n) lam x w (InvW x n)))).dir s = (s.ph : ℤ) := by
    unfold Rule.dir
    change (if s.ph ≤ 5 then (s.ph : ℤ) else 5) = _
    rw [if_pos p5]
  rw [dd] at Sec
  have n7 : (7 : ℝ) ≤ n / 524288 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have A1 : (7 : ℝ) ≤ av ((s.ph : ℤ) - 1) (s.B.Γ.p s.B.o) := n7.trans Sec.1
  have A2 : (7 : ℝ) ≤ av (s.ph : ℤ) (s.B.Γ.p s.B.o) := n7.trans Sec.2
  unfold av at A1 A2
  have A1 : 7 ≤ advance ((s.ph : ℤ) - 1) (s.B.Γ.p s.B.o) := by exact_mod_cast A1
  have A2 : 7 ≤ advance (s.ph : ℤ) (s.B.Γ.p s.B.o) := by exact_mod_cast A2
  clear Sec dd
  generalize s.ph = p at *
  interval_cases p <;> simp [advance, adv] at A1 A2 <;> omega

/-- **the seats of a unit** -/
theorem seat_I (e1 : (1 : ℝ) ≤ ℓ.eta) (hJ : 2 * (ℓ.eta : ℝ) ≤ J) (hn : 30 * 1048576 ≤ n) (k : KLine x w) (s : WalkF ℓ (cstL ℓ J J₀ δ c₂ lam ps pc n) lam x w (InvW x n)) (p5 : s.ph ≤ 5) (ns : ¬ s.start) (ty : s.Typical) (N : ℕ) {v : ℤ × ℤ}
    (h : Nr 2 v (s.B.Γ.p s.B.o)) : Seat (regP (⌈n⌉ + 2) x s) (kSteps x N) v := by
  have F := front_I e1 hJ hn k s p5 ns ty
  have fr : ∀ j, |av j (s.B.Γ.p s.B.o)| ≤ n / 2 := ty.1.2.1
  have hR : n / 2 + ((3 : ℤ) : ℝ) ≤ ((⌈n⌉ + 2 : ℤ) : ℝ) := by push_cast; linarith [Int.le_ceil n]
  have hB : ∀ v, Nr 3 v (s.B.Γ.p s.B.o) → v ∈ ball (⌈n⌉ + 2) := fun v h => ball_near h fr hR
  have n60 : (60 : ℝ) ≤ n / 524288 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have h3 : Nr 3 v (s.B.Γ.p s.B.o) := h.mono (by norm_num)
  have hU : ∀ e, e < 6 → Nr 3 (v + U e) (s.B.Γ.p s.B.o) := fun e he => ((nr_U v he).trans h).mono (by norm_num)
  by_cases p3 : s.ph ≤ 3
  · have P : ∀ v, Nr 3 v (s.B.Γ.p s.B.o) → v ∈ phaseN x s.ph (advance 5 (s.B.Γ.p s.B.n)) := fun v h => by
      rcases Nat.eq_zero_or_pos s.ph with p0 | p1
      · exact Or.inl p0
      · refine Or.inr (Or.inl ⟨p1, p3, fun j _ ej => ?_⟩)
        have q : x j < v.1 - 2 := F.low p3 (v.1 - 2, v.2) (by unfold Nr at h ⊢; dsimp only; omega) j ej
        omega
    exact ⟨⟨hB v h3, P v h3⟩, fun e he => ⟨hB _ (hU e he), P _ (hU e he)⟩, off_line (right_ne (F.low p3 v (h.mono (by norm_num))))⟩
  by_cases p4 : s.ph = 4
  · have a : (60 : ℝ) ≤ av 3 (s.B.Γ.p s.B.o) := n60.trans (F.ph4 p4)
    unfold av at a
    have a : 60 ≤ advance 3 (s.B.Γ.p s.B.o) := by exact_mod_cast a
    have a3 : advance 3 (s.B.Γ.p s.B.o) = -(s.B.Γ.p s.B.o).1 := by simp [advance, adv]
    have L : ∀ v, Nr 3 v (s.B.Γ.p s.B.o) → v.1 ≤ -1 := fun v h => by unfold Nr at h; omega
    have P : ∀ v, Nr 3 v (s.B.Γ.p s.B.o) → v ∈ phaseN x s.ph (advance 5 (s.B.Γ.p s.B.n)) := fun v h => Or.inr (Or.inr (Or.inl ⟨p4, L v h⟩))
    exact ⟨⟨hB v h3, P v h3⟩, fun e he => ⟨hB _ (hU e he), P _ (hU e he)⟩, off_line fun b q => by
      have a := L v h3; have b1 := k.pos b; have b2 : v.1 = x b := congrArg Prod.fst q; omega⟩
  · have p5' : s.ph = 5 := by omega
    obtain ⟨a, b⟩ := F.ph5 p5'
    have a : (60 : ℝ) ≤ av 5 (s.B.Γ.p s.B.o) := n60.trans a
    unfold av at a
    have a : 60 ≤ advance 5 (s.B.Γ.p s.B.o) := by exact_mod_cast a
    rw [advFive] at a
    have L : LeftK x v := fun j hj => k.left_of (by unfold Nr at h; omega) j hj
    obtain ⟨q1, q2⟩ := near_fan k L (by unfold Nr at h; omega)
    exact ⟨⟨hB v h3, Or.inr (Or.inr (Or.inr (Or.inl ⟨p5', Or.inr q1⟩)))⟩, fun e he => ⟨hB _ (hU e he), Or.inr (Or.inr (Or.inr (Or.inl ⟨p5', Or.inr (q2 e he)⟩)))⟩, off_line (left_ne L)⟩

/-- the class `(T, N)` of a board: `N = 0` exactly at a corner -/
theorem corner_sound {B : Board} {l : List ℕ} {T N : ℕ} (S : B.Sound l T N) : N = 0 ↔ B.Γ.D B.o ≠ B.Γ.D (B.o - 1) := by
  have al := S.fine.a_lt
  have b0 : B.back 0 = B.Γ.D (B.o - 1) - B.Γ.D B.o := by unfold Board.back; rw [Nat.sub_zero]
  have K : B.Kind T N := S.kind
  rcases K with ⟨r, hr, C⟩ | ⟨z, -, eN⟩
  · have eN := C.N
    constructor
    · intro h e
      have r0 : r = 0 := by omega
      have c := C.corner
      rw [r0, b0] at c; omega
    · intro h
      have r0 : r = 0 := by
        by_contra q
        have c := C.straight 0 (by omega)
        rw [b0] at c; omega
      rw [eN, r0]; rfl
  · have c := z 0 (by omega)
    rw [b0] at c
    constructor
    · intro h; omega
    · intro h; omega

/-- **the field `six`** -/
theorem six_I {f₁ : ℝ} (hG : ∀ q, Gen.losses ℓ q = losses q)
    (e1 : (1 : ℝ) ≤ ℓ.eta) (hJ : 2 * (ℓ.eta : ℝ) ≤ J) (hn : 30 * 1048576 ≤ n) (k : KLine x w) (s : WalkF ℓ (cstL ℓ J J₀ δ c₂ lam ps pc n) lam x w (InvW x n)) (l : List ℕ) (T N : ℕ) (p5 : s.ph ≤ 5) (ns : ¬ s.start) (So : s.B.Sound l T N)
    (t : Fin 7 → WalkF ℓ (cstL ℓ J J₀ δ c₂ lam ps pc n) lam x w (InvW x n)) (ht : ∀ i : Fin 7, ((i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ∨ i = 6) → TrT ℓ QLow s l N i (t i)) (lo : ¬ s.Low) :
    UnitW (regP (⌈n⌉ + 2) x s) (kSteps x (⌈n⌉₊ + 11)) f₁ (fitW (⌈n⌉ + 2) (kSteps x (⌈n⌉₊ + 11)) s) s.mark.past s.B ((Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).map fun f : ℕ => (f : ℝ) / 10000) fun i => (t i).B := by
  have ty : s.Typical := (ht 6 (Or.inr rfl)).2.2.1
  have hF := So.fine
  have kd : unitK ⟨true, l, 0⟩ N < 2 ↔ s.B.Γ.D s.B.o ≠ s.B.Γ.D (s.B.o - 1) := by
    refine Iff.trans ?_ (corner_sound So)
    first
      | exact (unitK_cases _ N).2.symm
      | exact (Pic.unitK_cases _ N).2.symm
      | (unfold unitK; split_ifs <;> simp_all)
  simp only [hG] at ht ⊢
  generalize unitK ⟨true, l, 0⟩ N = K at ht kd ⊢
  have l6 : (losses K).length ≤ 6 := by unfold losses; split <;> simp
  have F := front_I e1 hJ hn k s p5 ns ty
  have inv : InvW x n s.ph s.mark.past s.B s.mark.lost := s.legal.2.2.1 ns (by omega)
  have Fi := (s.legal.1.2.2.1 ns (by omega)).1
  have fr : ∀ j, |av j (s.B.Γ.p s.B.o)| ≤ n / 2 := ty.1.2.1
  have n60 : (60 : ℝ) ≤ n / 524288 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have n30 : (30 : ℝ) ≤ n / 1048576 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have ol := s.B.o_lt; have al := s.B.a_le
  have N1 : Nr 1 (s.B.Γ.p (s.B.o + 1)) (s.B.Γ.p s.B.o) := (node_nr s.B 1 (by omega)).mono (by norm_num)
  have N2 : Nr 2 (s.B.Γ.fin s.B.o) (s.B.Γ.p s.B.o) := ((nr_u (s.B.Γ.p (s.B.o + 1)) (s.B.Γ.D s.B.o)).trans N1).mono (by norm_num)
  have seat : ∀ {v}, Nr 2 v (s.B.Γ.p s.B.o) → Seat (regP (⌈n⌉ + 2) x s) (kSteps x (⌈n⌉₊ + 11)) v := fun h => seat_I e1 hJ hn k s p5 ns ty _ h
  have hZ : ∀ u ∈ fitW (⌈n⌉ + 2) (kSteps x (⌈n⌉₊ + 11)) s, FitsInZ (regP (⌈n⌉ + 2) x s) (kSteps x (⌈n⌉₊ + 11)) s.B u ∧ u.Coarse ∧ ∀ q ∈ kSteps x (⌈n⌉₊ + 11), q ∈ u.M := fun u hu => by
    obtain ⟨-, a, b, -, h⟩ := hu
    exact ⟨(h.resolve_left lo).1, b, a⟩
  have four : s.ph = 4 → 60 ≤ -(s.B.Γ.p s.B.o).1 ∧ 60 ≤ -(s.B.Γ.p s.B.o).1 - (s.B.Γ.p s.B.o).2 := fun p4 => by
    have a : (60 : ℝ) ≤ av 3 (s.B.Γ.p s.B.o) := n60.trans (F.ph4 p4)
    have b : (60 : ℝ) ≤ av 4 (s.B.Γ.p s.B.o) := n60.trans (F.four p4.ge)
    unfold av at a b
    have a : 60 ≤ advance 3 (s.B.Γ.p s.B.o) := by exact_mod_cast a
    have b : 60 ≤ advance 4 (s.B.Γ.p s.B.o) := by exact_mod_cast b
    have a3 : advance 3 (s.B.Γ.p s.B.o) = -(s.B.Γ.p s.B.o).1 := by simp [advance, adv]
    have a4 : advance 4 (s.B.Γ.p s.B.o) = -(s.B.Γ.p s.B.o).1 - (s.B.Γ.p s.B.o).2 := by simp [advance, adv]
    omega
  have late : s.ph = 5 → ∀ i, LeftK x (s.B.beg i) ∧ (s.B.beg i).2 ≤ -6 ∧ -((⌈n⌉₊ + 11 : ℕ) : ℤ) + 6 ≤ (s.B.beg i).2 := fun q i => by
    obtain ⟨a, b⟩ := F.ph5 q
    have a : (60 : ℝ) ≤ av 5 (s.B.Γ.p s.B.o) := n60.trans a
    have g := (abs_le.1 (fr 5)).2
    unfold av at a g
    have a : 60 ≤ advance 5 (s.B.Γ.p s.B.o) := by exact_mod_cast a
    rw [advFive] at a g
    have big : -((⌈n⌉₊ + 11 : ℕ) : ℤ) + 7 ≤ (s.B.Γ.p s.B.o).2 := by
      have r : (-((⌈n⌉₊ + 11 : ℕ) : ℝ) + 7) ≤ ((s.B.Γ.p s.B.o).2 : ℝ) := by push_cast at g ⊢; linarith [Nat.le_ceil n]
      exact_mod_cast r
    have h : Nr 1 (s.B.beg i) (s.B.Γ.p s.B.o) := by rcases beg_or s.B i with h | h <;> rw [h] <;> [(unfold Nr; omega); exact N1]
    unfold Nr at h
    exact ⟨fun j hj => k.left_of (by omega) j hj, by omega, by omega⟩
  refine unitW_seats hF kd (seat (by unfold Nr; omega)) (seat (N1.mono (by norm_num))) (seat N2) hZ (fun T hT h => ?_) (fun u hu i i6 q hq => ?_) (fun i hi => ?_) (fun i hi => ?_) fun u hu i i6 q hq => ?_
  · have a := front_far e1 hJ hn k s p5 ns ty
    obtain ⟨b1, b2, b3, b4⟩ := core_small T hT
    unfold hexa at h; simp only at h; omega
  · by_cases q5 : s.ph = 5
    · obtain ⟨a, b, d⟩ := late q5 i
      exact unit_keep k (hZ u hu).2.2 a b d q hq
    · obtain ⟨j, d, -, d6, -, hs⟩ := hq
      refine kept_far d6 hs fun h => ?_
      by_cases p3 : s.ph ≤ 3
      · exact right_ne (F.low p3 _ (h.mono (by norm_num))) (j + 1) rfl
      · have a := four (by omega)
        have b := k.pos (j + 1)
        unfold Nr kn at h; simp only at h; omega
  · have ne : i ≠ 6 := fun h => by rw [h] at hi; exact absurd (lt_of_lt_of_le hi l6) (by decide)
    obtain ⟨-, l', -, q⟩ := (ht i (Or.inl hi)).1.2.1 ne
    exact (q inv.low).1
  · have ne : i ≠ 6 := fun h => by rw [h] at hi; exact absurd (lt_of_lt_of_le hi l6) (by decide)
    obtain ⟨⟨-, tr, -⟩, M, -, -⟩ := ht i (Or.inl hi)
    obtain ⟨-, l', -, q⟩ := tr ne
    have G := (q inv.low).1
    have tp : (t i).ph = s.ph := M.ph
    have Ft : (t i).B.Fine := fine_K (t i).toL M.start (show (t i).ph ≤ 6 by omega)
    have en : (t i).B.Ends ((t i).B.Γ.p (t i).B.o) := Or.inl ⟨(t i).B.o, Ft.a_lt, le_rfl, rfl⟩
    suffices h : ∀ b, (t i).B.Γ.p (t i).B.o ≠ kn x b from fun _ q hq => off_line h _ (dir6_lt _) q hq
    by_cases p3 : s.ph ≤ 3
    · have tv : InvW x n (t i).ph (t i).mark.past (t i).B (t i).mark.lost := (t i).legal.2.2.1 M.start (by omega)
      exact right_ne (tv.right (by omega) _ en)
    by_cases q5 : s.ph = 5
    · exact left_ne (lawK_left k (le_refl (w + 6)) (t i).toL M.start (show (t i).ph = 5 by omega) (t i).B.a_le le_rfl)
    · have p4 : s.ph = 4 := by omega
      have R : Round s := (ty.2.2 (by omega)).1
      have node : ∀ m, s.B.a ≤ m → m ≤ s.B.o → 30 ≤ (s.B.Γ.p m).2 ∨ 30 ≤ -(s.B.Γ.p m).1 := fun m m1 m2 => by
        have num : ∀ m, s.B.a ≤ m → m ≤ s.B.o → 30 ≤ advance ((s.tag m : ℤ) - 1) (s.B.Γ.p m) ∧ 30 ≤ advance (s.tag m : ℤ) (s.B.Γ.p m) := fun m m1 m2 => by
          have q := R m m1 m2 (by have := s.tag_le m m1 m2; omega)
          have a := n30.trans q.1; have b := n30.trans q.2
          unfold av at a b
          exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
        have t2 : 2 ≤ s.tag s.B.a := by
          have c0 := (inv.col p4.ge).1
          obtain ⟨a, b⟩ := num s.B.a le_rfl al
          by_contra h
          have h : s.tag s.B.a = 0 ∨ s.tag s.B.a = 1 := by omega
          rcases h with h | h <;> rw [h] at a b <;> simp [advance, adv] at a b <;> omega
        have t3 := s.tag_mono s.B.a m le_rfl m1 m2
        have t4 := s.tag_le m m1 m2
        obtain ⟨a, b⟩ := num m m1 m2
        have h : s.tag m = 2 ∨ s.tag m = 3 ∨ s.tag m = 4 := by omega
        rcases h with h | h | h <;> rw [h] at a b <;> simp [advance, adv] at a b <;> omega
      intro b eb
      have kb : ((t i).B.Γ.p (t i).B.o).1 = x b ∧ ((t i).B.Γ.p (t i).B.o).2 = -(b : ℤ) := ⟨congrArg Prod.fst eb, congrArg Prod.snd eb⟩
      have b0 := k.pos b
      rcases ends_geo G Ft (move_base M.path) en with ⟨m, m1, m2, e⟩ | ⟨m, m1, m2, -, e⟩
      · have a := node m m1.le m2
        rw [e] at kb; omega
      · have a := node (m + 1) (by omega) (by omega)
        have h := nr_u (s.B.Γ.p (m + 1)) (s.B.Γ.D m)
        have e : (t i).B.Γ.p (t i).B.o = s.B.Γ.p (m + 1) + u (s.B.Γ.D m) := e
        rw [e] at kb
        unfold Nr at h; omega
  · obtain ⟨j, d, hj, d6, he, hs⟩ := hq
    by_cases p3 : s.ph ≤ 3
    · have := inv.mem0 p3; omega
    by_cases q5 : s.ph = 5
    · obtain ⟨a, b, c⟩ := late q5 i
      exact arm_kept k (inv.memO (by omega)) (hZ u hu).2.2 a b c q ⟨j, d, hj, d6, he, hs⟩
    · have p4 : s.ph = 4 := by omega
      refine kept_far d6 hs fun h => ?_
      have a := four p4
      have tg := inv.tags p4.ge j hj.le
      obtain ⟨b1, b2⟩ := (Fi.sec j hj.le).2.1 (by omega)
      have c : s.mark.past.t j = 0 ∨ s.mark.past.t j = 1 ∨ s.mark.past.t j = 2 := by omega
      unfold Nr at h
      rcases c with c | c | c <;> rw [c] at b1 b2 <;> simp [advance, adv] at b1 b2 <;> omega

end

end KagomeFront

#print axioms KagomeFront.unitW_seats
#print axioms KagomeFront.six_I
