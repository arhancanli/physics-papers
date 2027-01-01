/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.SeesArmLeft

/-! # No window of a try looks through `K'`

`kf x m`: the column of `K'` in the row `-m` of the lattice of steps.  `LeftTri`: a triangle below the row 0 on the left of `K'`.
* **`win_left`**: if all steps of `K'` are cut, the window of a step that begins strictly on the left of `K'` consists of triangles on the left of `K'`.
* **`unit_keep`**: the field `keep` of `UnitSix` (no step of `K'` is lost), also when the unit ends on `K'`; for every cell that has `K'` cut.
* **`near_fan`**, **`away_six_off`**, `room_six`: with the region `NearK` (rows below 0, left of `K'` or on `K'`) the structure `UnitAway` holds for every unit of phase 6 that does not touch `K'`, and the field `room` for every unit. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win

variable {x : ℕ → ℤ} {w : ℤ}

def kf (x : ℕ → ℤ) (m : ℕ) : ℤ := 3 * x (m / 3) + ((m % 3 : ℕ) : ℤ) * (x (m / 3 + 1) - x (m / 3))

theorem kf_at (x : ℕ → ℤ) (j t : ℕ) (h : t ≤ 3) : kf x (3 * j + t) = 3 * x j + (t : ℤ) * (x (j + 1) - x j) := by
  unfold kf
  rcases Nat.lt_or_ge t 3 with q | q
  · rw [show (3 * j + t) / 3 = j by omega, show (3 * j + t) % 3 = t by omega]
  · obtain rfl : t = 3 := by omega
    rw [show (3 * j + 3) / 3 = j + 1 by omega, show (3 * j + 3) % 3 = 0 by omega]; push_cast; ring

theorem kf_flat {j : ℕ} (h : x (j + 1) = x j) {t m : ℕ} (t3 : t ≤ 3) (e : m = 3 * j + t) : kf x m = 3 * x j := by rw [e, kf_at x j t t3, h]; ring
theorem kf_slope {j : ℕ} (h : x (j + 1) = x j + 1) {t m : ℕ} (t3 : t ≤ 3) (e : m = 3 * j + t) : kf x m = 3 * x j + t := by rw [e, kf_at x j t t3, h]; ring

theorem row_split (m : ℕ) : ∃ j t, t < 3 ∧ m = 3 * j + t := ⟨m / 3, m % 3, Nat.mod_lt _ (by norm_num), by omega⟩

theorem kf_step (k : KLine x w) (m : ℕ) : kf x (m + 1) = kf x m ∨ kf x (m + 1) = kf x m + 1 := by
  obtain ⟨j, t, t3, e⟩ := row_split m
  rcases k.step j with h | h
  · exact Or.inl ((kf_flat h (t := t + 1) (by omega) (by omega)).trans (kf_flat h (by omega) e).symm)
  · right; rw [kf_slope h (t := t + 1) (by omega) (by omega), kf_slope h (by omega) e]; push_cast; ring

theorem org_fst (v : ℤ × ℤ) (e t : ℕ) : (org v e t).1 = 3 * v.1 + (t : ℤ) * (U e).1 := rfl
theorem org_snd (v : ℤ × ℤ) (e t : ℕ) : (org v e t).2 = 3 * v.2 + (t : ℤ) * (U e).2 := rfl

/-- the steps of `K'` between two rows -/
theorem line_step (k : KLine x w) {N m : ℕ} (hm : m < 3 * N) : (kf x (m + 1) = kf x m → (((kf x m, -((m : ℤ) + 1)), 1) : Win.Step) ∈ kSteps x N) ∧
    (kf x (m + 1) = kf x m + 1 → (((kf x m + 1, -((m : ℤ) + 1)), 2) : Win.Step) ∈ kSteps x N) := by
  obtain ⟨j, t, t3, e⟩ := row_split m
  rcases k.step j with h | h
  · have a := kf_flat h (t := t) (by omega) e
    have b := kf_flat h (t := t + 1) (m := m + 1) (by omega) (by omega)
    refine ⟨fun _ => ⟨j, 1, by omega, by norm_num, ?_, fine_iff.2 ⟨2 - t, by omega, ?_⟩⟩, fun q => by omega⟩
    · unfold kn; rw [h]; ext <;> simp [U]
    · refine Prod.ext (Prod.ext ?_ ?_) rfl
      · change kf x m = (org (kn x (j + 1)) 1 (2 - t)).1
        rw [org_fst, a]; simp only [kn, U]; omega
      · change -((m : ℤ) + 1) = (org (kn x (j + 1)) 1 (2 - t)).2
        rw [org_snd]; simp only [kn, U]; push_cast; omega
  · have a := kf_slope h (t := t) (by omega) e
    have b := kf_slope h (t := t + 1) (m := m + 1) (by omega) (by omega)
    refine ⟨fun q => by push_cast at b; omega, fun _ => ⟨j, 2, by omega, by norm_num, ?_, fine_iff.2 ⟨2 - t, by omega, ?_⟩⟩⟩
    · unfold kn; rw [h]; ext <;> simp [U]
    · refine Prod.ext (Prod.ext ?_ ?_) rfl
      · change kf x m + 1 = (org (kn x (j + 1)) 2 (2 - t)).1
        rw [org_fst, a]; simp only [kn, U]; omega
      · change -((m : ℤ) + 1) = (org (kn x (j + 1)) 2 (2 - t)).2
        rw [org_snd]; simp only [kn, U]; push_cast; omega

/-- the triangle lies below the row 0 and on the left of `K'` -/
def LeftTri (x : ℕ → ℤ) (T : Tri) : Prop := T.1.2 < 0 ∧ ∀ m : ℕ, T.1.2 = -((m : ℤ) + 1) → (T.2 = true → T.1.1 + 1 ≤ kf x (m + 1)) ∧ (T.2 = false → T.1.1 ≤ kf x m)
/-- the point lies below the row 0 and strictly on the left of `K'` -/
def LeftPt (x : ℕ → ℤ) (q : ℤ × ℤ) : Prop := q.2 < 0 ∧ ∀ m : ℕ, q.2 = -(m : ℤ) → q.1 < kf x m

/-- one goes from the left to the other side only through a step of `K'` -/
theorem left_pass (k : KLine x w) {N : ℕ} {T T' : Tri} {s : Win.Step} (h : LeftTri x T) (hs : s ∈ sides T) (hs' : s ∈ sides T') (low : T'.1.2 < 0) (big : -(3 * (N : ℤ)) ≤ T'.1.2) (hK : s ∉ kSteps x N) : LeftTri x T' := by
  obtain ⟨⟨a, b⟩, β⟩ := T
  obtain ⟨⟨a', b'⟩, β'⟩ := T'
  obtain ⟨b0, h⟩ := h
  refine ⟨low, fun m hm => ?_⟩
  dsimp only at b0 h low big hm ⊢
  have st := kf_step k m
  have ls := line_step k (N := N) (m := m) (by omega)
  have A1 : b = -((m : ℤ) + 1) → β = true → a + 1 ≤ kf x (m + 1) := fun e hb => (h m e).1 hb
  have A2 : b = -((m : ℤ) + 1) → β = false → a ≤ kf x m := fun e hb => (h m e).2 hb
  have B2 : b = -((m : ℤ) + 2) → β = false → a ≤ kf x (m + 1) := fun e hb => (h (m + 1) (by push_cast; omega)).2 hb
  have C1 : b = -(m : ℤ) → β = true → a + 1 ≤ kf x m := fun e hb => by
    rcases m with _ | m'
    · simp at e; omega
    · exact (h m' (by push_cast at e; omega)).1 hb
  clear h
  cases β <;> cases β' <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hs hs' <;> rcases hs with rfl | rfl | rfl <;> rcases hs' with e | e | e <;>
    (have e1 := congrArg (fun q : Win.Step => q.1.1) e
     have e2 := congrArg (fun q : Win.Step => q.1.2) e
     have e3 := congrArg (fun q : Win.Step => q.2) e
     clear e
     dsimp only at e1 e2 e3
     first
     | (exfalso; omega)
     | exact ⟨fun _ => by have q := A1 (by omega) rfl; omega, fun hh => absurd hh (by decide)⟩
     | exact ⟨fun hh => absurd hh (by decide), fun _ => by have q := A2 (by omega) rfl; omega⟩
     | exact ⟨fun hh => absurd hh (by decide), fun _ => by have q := C1 (by omega) rfl; omega⟩
     | exact ⟨fun hh => absurd hh (by decide), fun _ => by have q := A1 (by omega) rfl; omega⟩
     | exact ⟨fun _ => by have q := B2 (by omega) rfl; omega, fun hh => absurd hh (by decide)⟩
     | exact ⟨fun _ => by have q := A2 (by omega) rfl; omega, fun hh => absurd hh (by decide)⟩
     | exact ⟨fun hh => absurd hh (by decide), fun _ => by
         have q := A1 (by omega) rfl
         by_contra n
         have l := ls.2 (by omega)
         rw [show kf x m = a by omega, show -((m : ℤ) + 1) = b by omega] at l
         exact hK l⟩
     | exact ⟨fun _ => by
         have q := A2 (by omega) rfl
         by_contra n
         have l := ls.1 (by omega)
         rw [show kf x m = a by omega, show -((m : ℤ) + 1) = b by omega] at l
         exact hK l, fun hh => absurd hh (by decide)⟩)

/-- both triangles at a step that begins strictly on the left lie on the left -/
theorem seed_left (k : KLine x w) {p : ℤ × ℤ} {d : ℕ} (d6 : d < 6) (h : LeftPt x p) {T : Tri} (hs : Win.stp p d ∈ sides T) : LeftTri x T := by
  obtain ⟨⟨a, b⟩, β⟩ := T
  obtain ⟨p1, p2⟩ := p
  obtain ⟨p0, h⟩ := h
  dsimp only at p0 h
  interval_cases d <;> cases β <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hs <;> rcases hs with e | e | e <;>
    (have e1 := congrArg (fun q : Win.Step => q.1.1) e
     have e2 := congrArg (fun q : Win.Step => q.1.2) e
     have e3 := congrArg (fun q : Win.Step => q.2) e
     clear e
     simp [Win.stp, Win.go, Win.U] at e1 e2 e3) <;>
    (refine ⟨by dsimp only; omega, fun m hm => ?_⟩
     dsimp only at hm ⊢
     have st := kf_step k m
     have q1 := h m
     have q2 := h (m + 1)
     push_cast at q2
     first
     | exact ⟨fun _ => by have q := q1 (by omega); omega, fun hh => absurd hh (by decide)⟩
     | exact ⟨fun _ => by have q := q2 (by omega); omega, fun hh => absurd hh (by decide)⟩
     | exact ⟨fun hh => absurd hh (by decide), fun _ => by have q := q1 (by omega); omega⟩
     | exact ⟨fun hh => absurd hh (by decide), fun _ => by have q := q2 (by omega); omega⟩)

theorem patch_rows : ∀ d, d < 6 → ∀ T ∈ patch d, -9 ≤ T.1.2 ∧ T.1.2 ≤ 9 := by decide +kernel

/-- **the window does not look through `K'`** -/
theorem win_left (k : KLine x w) {N : ℕ} {M : Set Win.Step} (inK : ∀ q ∈ kSteps x N, q ∈ M) {p : ℤ × ℤ} {d : ℕ} (d6 : d < 6) (low : p.2 ≤ -10) (big : -(3 * (N : ℤ)) ≤ p.2 - 9) (sd : LeftPt x p) {T : Tri} (h : InWin M p d T) : LeftTri x T := by
  induction h with
  | seed T _ hs => exact seed_left k d6 sd hs
  | pass T T' s _ hs nM hs' nr ih =>
    have q := patch_rows d d6 _ nr
    dsimp only at q
    exact left_pass k ih hs hs' (by omega) (by omega) fun h => nM (inK _ h)

theorem U_val {e : ℕ} (e6 : e < 6) : ((U e).1 = 1 ∧ (U e).2 = 0) ∨ ((U e).1 = 0 ∧ (U e).2 = 1) ∨ ((U e).1 = -1 ∧ (U e).2 = 1) ∨ ((U e).1 = -1 ∧ (U e).2 = 0) ∨ ((U e).1 = 0 ∧ (U e).2 = -1) ∨ ((U e).1 = 1 ∧ (U e).2 = -1) := by
  interval_cases e <;> simp [U]

/-- the three steps of an edge that begins strictly on the left of `K'` begin strictly on the left, wherever the edge ends -/
theorem edge_left (k : KLine x w) {v : ℤ × ℤ} {e : ℕ} (e6 : e < 6) (lv : LeftK x v) (v2 : v.2 ≤ -2) {t : ℕ} (t3 : t < 3) : LeftPt x (org v e t) := by
  obtain ⟨i, hi⟩ : ∃ i : ℕ, v.2 = -((i : ℤ) + 1) := ⟨(-v.2 - 1).toNat, by omega⟩
  have l := lv (i + 1) (by rw [hi]; push_cast; ring)
  have h1 : (org v e t).1 = 3 * v.1 + t * (U e).1 := by simp [Win.org, Win.go]
  have h2 : (org v e t).2 = 3 * v.2 + t * (U e).2 := by simp [Win.org, Win.go]
  unfold LeftPt
  rw [h1, h2]
  rcases U_val e6 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> refine ⟨by omega, fun m hm => ?_⟩
  · rcases k.step (i + 1) with s | s
    · have q := kf_flat s (t := 0) (m := m) (by omega) (by omega); omega
    · have q := kf_slope s (t := 0) (m := m) (by omega) (by omega); push_cast at q; omega
  · rcases k.step i with s | s
    · have q := kf_flat s (t := 3 - t) (m := m) (by omega) (by omega); omega
    · have q := kf_slope s (t := 3 - t) (m := m) (by omega) (by omega); omega
  · rcases k.step i with s | s
    · have q := kf_flat s (t := 3 - t) (m := m) (by omega) (by omega); omega
    · have q := kf_slope s (t := 3 - t) (m := m) (by omega) (by omega); omega
  · rcases k.step (i + 1) with s | s
    · have q := kf_flat s (t := 0) (m := m) (by omega) (by omega); omega
    · have q := kf_slope s (t := 0) (m := m) (by omega) (by omega); push_cast at q; omega
  · rcases k.step (i + 1) with s | s
    · have q := kf_flat s (t := t) (m := m) (by omega) (by omega); omega
    · have q := kf_slope s (t := t) (m := m) (by omega) (by omega); omega
  · rcases k.step (i + 1) with s | s
    · have q := kf_flat s (t := t) (m := m) (by omega) (by omega); omega
    · have q := kf_slope s (t := t) (m := m) (by omega) (by omega); omega

/-- every step of `K'` has a triangle that is not on the left -/
theorem line_behind (k : KLine x w) {N : ℕ} {q : Win.Step} (h : q ∈ kSteps x N) : ∃ T, q ∈ sides T ∧ ¬ LeftTri x T := by
  obtain ⟨j, d, -, d6, hj, hq⟩ := h
  obtain ⟨r, r3, rfl⟩ := fine_iff.1 hq
  have j1 := congrArg Prod.fst hj
  have j2 := congrArg Prod.snd hj
  simp only [kn, Prod.fst_add, Prod.snd_add] at j1 j2
  have e1 : (org (kn x (j + 1)) d r).1 = 3 * x (j + 1) + r * (U d).1 := by simp [Win.org, Win.go, kn]
  have e2 : (org (kn x (j + 1)) d r).2 = 3 * (-((j : ℤ) + 1)) + r * (U d).2 := by simp [Win.org, Win.go, kn]
  have d12 : d = 1 ∨ d = 2 := by
    interval_cases d <;> simp [U] at j1 j2 ⊢ <;> rcases k.step j with s | s <;> omega
  rcases d12 with rfl | rfl
  · have s : x (j + 1) = x j := by simp [U] at j1; omega
    refine ⟨(org (kn x (j + 1)) 1 r, true), by simp [Win.stp, sides], fun L => ?_⟩
    have z := (L.2 (3 * j + 2 - r) (by dsimp only; rw [e2]; simp only [U]; omega)).1 rfl
    have q := kf_flat s (t := 3 - r) (m := 3 * j + 2 - r + 1) (by omega) (by omega)
    dsimp only at z
    rw [e1, q] at z; simp only [U] at z; omega
  · have s : x (j + 1) = x j + 1 := by simp [U] at j1; omega
    refine ⟨(org (kn x (j + 1)) 2 r, false), by simp [Win.stp, sides], fun L => ?_⟩
    have z := (L.2 (3 * j + 2 - r) (by dsimp only; rw [e2]; simp only [U]; omega)).2 rfl
    have q := kf_slope s (t := 2 - r) (m := 3 * j + 2 - r) (by omega) (by omega)
    dsimp only at z
    rw [e1, q] at z; simp only [U] at z; omega

/-- **the field `keep`**: no try that begins on the left of `K'` can lose a step of `K'`, for every cell with `K'` cut -/
theorem unit_keep (k : KLine x w) {N : ℕ} {B : Board} {z : Cell} (inK : ∀ q ∈ kSteps x N, q ∈ z.M) {i : ℕ} (lf : LeftK x (B.beg i)) (deep : (B.beg i).2 ≤ -6) (big : -(N : ℤ) + 6 ≤ (B.beg i).2) :
    ∀ q ∈ kSteps x N, (z.cuts (B.steps i)).Kept (B.stepAt i) q := fun q hq => by
  obtain ⟨T, h, n⟩ := line_behind k hq
  have t3 : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
  refine ⟨T, h, fun hT => n ?_⟩
  have o2 : (org (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3)).2 = 3 * (B.beg i).2 + ((i % 3 : ℕ) : ℤ) * (U (dir6 (B.Γ.D B.o))).2 := by simp [Win.org, Win.go]
  refine win_left k (M := (z.cuts (B.steps i)).M) (fun q hq => (Cell.mem_cuts _ _).2 (Or.inl (inK q hq))) (dir6_lt (B.Γ.D B.o)) ?_ ?_ (edge_left k (dir6_lt _) lf (by omega) t3) hT
  · rw [o2]; rcases U_val (dir6_lt (B.Γ.D B.o)) with ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ <;> rw [b] <;> omega
  · rw [o2]; rcases U_val (dir6_lt (B.Γ.D B.o)) with ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ <;> rw [b] <;> omega

/-! ## The region -/

/-- **the region of phase 6**: below the row 0, on the left of `K'` or on `K'` -/
def NearK (x : ℕ → ℤ) : Set (ℤ × ℤ) := {v | v.2 ≤ -1 ∧ (LeftK x v ∨ ∃ b, v = kn x b)}

theorem near_mem {v : ℤ × ℤ} {j : ℕ} (e : v.2 = -((j : ℤ) + 1)) (h : v.1 ≤ x (j + 1)) : v ∈ NearK x := by
  refine ⟨by omega, ?_⟩
  rcases h.lt_or_eq with q | q
  · left; intro j' h'
    obtain rfl : j' = j + 1 := by omega
    exact q
  · right; exact ⟨j + 1, Prod.ext q (by unfold kn; push_cast; exact e)⟩

theorem near_fan (k : KLine x w) {v : ℤ × ℤ} (h : LeftK x v) (d : v.2 ≤ -2) : v ∈ NearK x ∧ ∀ e, e < 6 → v + U e ∈ NearK x := by
  obtain ⟨i, hi⟩ : ∃ i : ℕ, v.2 = -((i : ℤ) + 2) := ⟨(-v.2 - 2).toNat, by omega⟩
  have l := h (i + 1 + 1) (by rw [hi]; push_cast; ring)
  have s1 := k.step (i + 1)
  have s2 := k.step (i + 1 + 1)
  refine ⟨near_mem (j := i + 1) (by push_cast; omega) l.le, fun e e6 => ?_⟩
  rcases U_val e6 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact near_mem (j := i + 1) (by rw [Prod.snd_add, b]; push_cast; omega) (by rw [Prod.fst_add, a]; omega)
  · exact near_mem (j := i) (by rw [Prod.snd_add, b]; omega) (by rw [Prod.fst_add, a]; omega)
  · exact near_mem (j := i) (by rw [Prod.snd_add, b]; omega) (by rw [Prod.fst_add, a]; omega)
  · exact near_mem (j := i + 1) (by rw [Prod.snd_add, b]; push_cast; omega) (by rw [Prod.fst_add, a]; omega)
  · exact near_mem (j := i + 1 + 1) (by rw [Prod.snd_add, b]; push_cast; omega) (by rw [Prod.fst_add, a]; omega)
  · exact near_mem (j := i + 1 + 1) (by rw [Prod.snd_add, b]; push_cast; omega) (by rw [Prod.fst_add, a]; omega)

theorem left_of_near {v : ℤ × ℤ} (h : v ∈ NearK x) (n : ∀ b, v ≠ kn x b) : LeftK x v := h.2.resolve_right fun ⟨b, e⟩ => n b e

/-- the two nodes that a unit reaches are on the left of `K'` or on it -/
theorem next_near (k : KLine x w) {B : Board} (l : LeftK x (B.Γ.p B.o)) (d : (B.Γ.p B.o).2 ≤ -3) : B.Γ.p (B.o + 1) ∈ NearK x ∧ -1 ≤ (B.Γ.p (B.o + 1)).2 - (B.Γ.p B.o).2 ∧ (B.Γ.p (B.o + 1)).2 - (B.Γ.p B.o).2 ≤ 1 := by
  have q := (near_fan k l (by omega)).2 _ (dir6_lt (B.Γ.D B.o))
  rw [← next_eq] at q
  refine ⟨q, ?_⟩
  rw [next_eq, Prod.snd_add]
  rcases U_val (dir6_lt (B.Γ.D B.o)) with ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ <;> rw [b] <;> omega

/-- **`UnitAway` in phase 6 for every unit that does not touch `K'`**, with the region `NearK` -/
theorem away_six_off {c : Params} {K Kf : ℝ} {Λ : Law} {W : ℤ} {I : Inv} (k : KLine x w) {s : State c K Kf (lawI c K Kf Λ x W I)} (p6 : s.ph = 6) (ns : ¬ s.start) (o2 : s.B.o + 1 < s.B.n) (deep : (s.B.Γ.p s.B.o).2 ≤ -5) {N len : ℕ}
    (n1 : ∀ b, s.B.Γ.p (s.B.o + 1) ≠ kn x b) (n2 : 3 < len → ∀ b, s.B.Γ.fin s.B.o ≠ kn x b) : UnitAway (NearK x) (kSteps x N) s.B len := by
  have l := ((s.toL.legal.2.2.2.2.2.1 ns p6).1 s.B.o s.B.a_le le_rfl).1
  have l : LeftK x (s.B.Γ.p s.B.o) := l
  obtain ⟨m1, r1, r2⟩ := next_near k l (by omega)
  have l1 := left_of_near m1 n1
  refine away_unit p6 ns o2 (near_fan k l (by omega)) (near_fan k l1 (by omega)).2 (fun h => ?_) (fun _ => n1)
  have f := (near_fan k l1 (by omega)).2 _ (dir6_lt (s.B.Γ.D s.B.o))
  rw [← fin_eq] at f
  refine (near_fan k (left_of_near f (n2 h)) ?_).2
  rw [fin_eq, Prod.snd_add]
  rcases U_val (dir6_lt (s.B.Γ.D s.B.o)) with ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ <;> rw [b] <;> omega

end KagomeFront

#print axioms KagomeFront.win_left
#print axioms KagomeFront.unit_keep
#print axioms KagomeFront.away_six_off
