import PairOrder.Compare

/-!
# Boxes that double, and the torus

`Box d n` has `2 ^ n` sites; `Box d (n + 1)` is two copies of `Box d n` side by side in direction `n mod d`.
-/

open Finset

namespace PairOrder

section Edges

variable {d : ℕ} {Λ : Type*} {X : Type*} [Add X] [DecidableEq X]

/-- Nearest-neighbour pair function: `γ i` on every edge in direction `i`, zero elsewhere. The sites have
positions `P x`, and `e i` is the unit step in direction `i`. -/
def edges (e : Fin d → X) (P : Λ → X) (γ : Fin d → ℂ) (x y : Λ) : ℂ :=
  ∑ i, if P y = P x + e i ∨ P x = P y + e i then γ i else 0

theorem edges_symm (e : Fin d → X) (P : Λ → X) (γ : Fin d → ℂ) (x y : Λ) :
    edges e P γ x y = edges e P γ y x := by
  unfold edges; exact sum_congr rfl fun i _ => by simp only [or_comm]

theorem sum_ind_le_one [Fintype Λ] {p : Λ → Prop} [DecidablePred p] (h : ∀ a b, p a → p b → a = b) :
    ∑ y, (if p y then (1 : ℝ) else 0) ≤ 1 := by
  rw [sum_boole]
  have : (univ.filter p).card ≤ 1 := card_le_one.mpr fun a ha b hb =>
    h a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
  exact_mod_cast this

theorem sum_edges_le [Fintype Λ] [IsRightCancelAdd X] (e : Fin d → X) {P : Λ → X}
    (hP : Function.Injective P) {γ : Fin d → ℂ} (hγ : ∀ i, ‖γ i‖ ≤ 1) (x : Λ) :
    ∑ y, ‖edges e P γ x y‖ ≤ 2 * d := by
  have h1 : ∀ y, ‖edges e P γ x y‖ ≤ ∑ i, ((if P y = P x + e i then (1 : ℝ) else 0)
      + (if P x = P y + e i then (1 : ℝ) else 0)) := by
    intro y
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    by_cases a : P y = P x + e i
    · rw [if_pos (Or.inl a), if_pos a]
      have := hγ i
      split_ifs <;> linarith
    · by_cases b : P x = P y + e i
      · rw [if_pos (Or.inr b), if_neg a, if_pos b, zero_add]; exact hγ i
      · rw [if_neg (by tauto), if_neg a, if_neg b]; simp
  calc _ ≤ ∑ y, ∑ i, ((if P y = P x + e i then (1 : ℝ) else 0)
        + (if P x = P y + e i then (1 : ℝ) else 0)) := sum_le_sum fun y _ => h1 y
    _ = ∑ i, (∑ y, (if P y = P x + e i then (1 : ℝ) else 0)
        + ∑ y, (if P x = P y + e i then (1 : ℝ) else 0)) := by
        rw [sum_comm]; exact sum_congr rfl fun i _ => sum_add_distrib
    _ ≤ ∑ _i : Fin d, (1 + 1 : ℝ) := by
        refine sum_le_sum fun i _ => add_le_add ?_ ?_
        · exact sum_ind_le_one fun a b ha hb => hP (ha.trans hb.symm)
        · exact sum_ind_le_one fun a b ha hb => hP (add_right_cancel (ha.symm.trans hb))
    _ = 2 * d := by simp; ring

end Edges

variable (d : ℕ) [NeZero d]

/-- The direction of the `n`-th doubling. -/
def dir (n : ℕ) : Fin d := ⟨n % d, Nat.mod_lt _ (NeZero.pos d)⟩

/-- After `n` doublings the side in direction `i` is `2 ^ expo d n i`. -/
def expo (n : ℕ) (i : Fin d) : ℕ := (n + (d - 1 - i)) / d

theorem expo_zero (i : Fin d) : expo d 0 i = 0 := Nat.div_eq_of_lt (by have := i.2; omega)

theorem expo_succ (n : ℕ) (i : Fin d) :
    expo d (n + 1) i = expo d n i + if i = dir d n then 1 else 0 := by
  have hi := i.2
  have hr := Nat.mod_lt n (NeZero.pos d)
  have hn := Nat.div_add_mod n d
  have e : (d ∣ n + (d - 1 - i) + 1) ↔ i = dir d n := by
    have h1 : n + (d - 1 - i) + 1 = d * (n / d) + (n % d + (d - i)) := by omega
    rw [h1, Nat.dvd_add_right (dvd_mul_right d _), Fin.ext_iff]
    change _ ↔ (i : ℕ) = n % d
    constructor
    · rintro ⟨q, hq⟩
      rcases q with _ | _ | q
      · omega
      · omega
      · have : d * (q + 1 + 1) = d * q + d + d := by ring
        omega
    · intro h
      exact ⟨1, by omega⟩
  rw [expo, show n + 1 + (d - 1 - i) = n + (d - 1 - i) + 1 by ring, Nat.succ_div]
  simp only [e]; rfl

theorem expo_dir (n : ℕ) : expo d n (dir d n) = n / d := by
  have hr := Nat.mod_lt n (NeZero.pos d)
  have hn := Nat.div_add_mod n d
  have hc : n / d * d = d * (n / d) := Nat.mul_comm _ _
  refine Nat.div_eq_of_lt_le ?_ ?_
  · rw [hc]; omega
  · rw [Nat.add_mul, one_mul, hc]; change n + (d - 1 - n % d) < _; omega

theorem expo_mul (m : ℕ) (i : Fin d) : expo d (d * m) i = m := by
  rw [expo, Nat.mul_add_div (NeZero.pos d), Nat.div_eq_of_lt (by have := i.2; omega), add_zero]

/-- The box after `n` doublings. -/
abbrev Box (n : ℕ) := (i : Fin d) → Fin (2 ^ expo d n i)

theorem card_box (n : ℕ) : Fintype.card (Box d n) = 2 ^ n := by
  induction n with
  | zero => simp [expo_zero]
  | succ n ih =>
    rw [Fintype.card_pi] at ih ⊢
    simp only [Fintype.card_fin] at ih ⊢
    have : ∀ i, 2 ^ expo d (n + 1) i = 2 ^ expo d n i * if i = dir d n then 2 else 1 := by
      intro i; rw [expo_succ]; split_ifs <;> simp [pow_succ]
    simp only [this, prod_mul_distrib, ih, prod_ite_eq', mem_univ, if_true, pow_succ]

variable {d}

/-- The position of a site. -/
def val {n : ℕ} (x : Box d n) : Fin d → ℕ := fun i => x i

theorem val_injective {n : ℕ} : Function.Injective (val (d := d) (n := n)) :=
  fun _ _ h => funext fun i => Fin.ext (congrFun h i)

/-- The two copies side by side. -/
def glue (n : ℕ) (p : Bool × Box d n) : Box d (n + 1) := fun i =>
  ⟨p.2 i + if p.1 = true ∧ i = dir d n then 2 ^ expo d n i else 0, by
    have := (p.2 i).2
    rw [expo_succ]
    split_ifs with h1 h2 h2
    · rw [pow_succ]; omega
    · exact absurd h1.2 h2
    · rw [pow_succ]; omega
    · simpa using this⟩

theorem val_glue (n : ℕ) (b : Bool) (x : Box d n) (i : Fin d) :
    val (glue n (b, x)) i = val x i + if b = true ∧ i = dir d n then 2 ^ expo d n i else 0 := rfl

theorem val_lt {n : ℕ} (x : Box d n) (i : Fin d) : val x i < 2 ^ expo d n i := (x i).2

theorem glue_injective (n : ℕ) : Function.Injective (glue (d := d) n) := by
  rintro ⟨b, x⟩ ⟨b', y⟩ h
  have h1 : ∀ i, val (glue n (b, x)) i = val (glue n (b', y)) i := fun i => by rw [h]
  have hb : b = b' := by
    have := h1 (dir d n)
    have l1 := val_lt x (dir d n)
    have l2 := val_lt y (dir d n)
    rw [val_glue, val_glue] at this
    cases b <;> cases b' <;> simp at this ⊢ <;> omega
  subst hb
  have : x = y := val_injective (funext fun i => by
    have := h1 i; rw [val_glue, val_glue] at this; exact Nat.add_right_cancel this)
  rw [this]

/-- The doubled box is two copies of the box. -/
noncomputable def glueEquiv (n : ℕ) : Bool × Box d n ≃ Box d (n + 1) :=
  Equiv.ofBijective (glue n) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨glue_injective n, by rw [Fintype.card_prod, Fintype.card_bool, card_box, card_box, pow_succ]; ring⟩)

/-- `x` lies on the last layer in direction `i`, `y` on the first one, straight across. -/
def Wrap {n : ℕ} (i : Fin d) (x y : Box d n) : Prop :=
  val x i + 1 = 2 ^ expo d n i ∧ val y i = 0 ∧ ∀ j, j ≠ i → val x j = val y j

instance {n : ℕ} (i : Fin d) (x y : Box d n) : Decidable (Wrap i x y) := by unfold Wrap; infer_instance

/-- The number of sites on the last layer. -/
theorem sum_wrap_le (n : ℕ) (i : Fin d) :
    ∑ x : Box d n, ∑ y : Box d n, (if Wrap i x y then (1 : ℝ) else 0) ≤ 2 ^ n / 2 ^ expo d n i := by
  have h1 : ∀ x : Box d n, ∑ y : Box d n, (if Wrap i x y then (1 : ℝ) else 0)
      ≤ if val x i + 1 = 2 ^ expo d n i then 1 else 0 := by
    intro x
    split_ifs with h
    · refine sum_ind_le_one fun a b ha hb => val_injective (funext fun j => ?_)
      by_cases hj : j = i
      · rw [hj, ha.2.1, hb.2.1]
      · rw [← ha.2.2 j hj, ← hb.2.2 j hj]
    · refine (sum_eq_zero fun y _ => if_neg fun hw => h hw.1).le
  refine (sum_le_sum fun x _ => h1 x).trans ?_
  rw [sum_boole, le_div_iff₀ (by positivity)]
  have inj : Function.Injective fun p : {x : Box d n // val x i + 1 = 2 ^ expo d n i} × Fin (2 ^ expo d n i) =>
      (Function.update p.1.1 i p.2 : Box d n) := by
    rintro ⟨⟨x, hx⟩, a⟩ ⟨⟨y, hy⟩, b⟩ h
    simp only at h
    have hab : a = b := by have := congrFun h i; simpa using this
    have hxy : x = y := by
      funext j
      by_cases hj : j = i
      · subst hj; exact Fin.ext (by have h1 : val x j = val y j := by omega
                                    exact h1)
      · have := congrFun h j; simpa [hj] using this
    subst hab; subst hxy; rfl
  have h2 := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod, Fintype.card_fin, card_box, Fintype.card_subtype] at h2
  exact_mod_cast h2

/-- The nearest-neighbour pair function on the box. -/
def boxPair (γ : Fin d → ℂ) (n : ℕ) : Box d n → Box d n → ℂ := edges (fun i => Pi.single i 1) val γ

theorem boxPair_same (γ : Fin d → ℂ) (n : ℕ) (b : Bool) (x y : Box d n) :
    boxPair γ (n + 1) (glue n (b, x)) (glue n (b, y)) = boxPair γ n x y := by
  have key : ∀ (x y : Box d n) (i : Fin d), val (glue n (b, y)) = val (glue n (b, x)) + Pi.single i 1
      ↔ val y = val x + Pi.single i 1 := by
    intro x y i
    have e : ∀ z : Box d n, val (glue n (b, z))
        = val z + fun j => if b = true ∧ j = dir d n then 2 ^ expo d n j else 0 := fun z => rfl
    rw [e, e, add_right_comm, add_left_inj]
  unfold boxPair edges
  exact sum_congr rfl fun i _ => by simp only [key]

theorem cross_up {n : ℕ} {x y : Box d n} {j : Fin d}
    (h : val (glue n (true, y)) = val (glue n (false, x)) + Pi.single j 1) :
    j = dir d n ∧ Wrap (dir d n) x y := by
  have h1 : ∀ i, val y i + (if i = dir d n then 2 ^ expo d n i else 0)
      = val x i + if i = j then 1 else 0 := by
    intro i
    have := congrFun h i
    rw [Pi.add_apply, val_glue, val_glue, Pi.single_apply] at this
    simpa using this
  have l1 := val_lt x (dir d n)
  have h2 := h1 (dir d n)
  rw [if_pos rfl] at h2
  have hj : j = dir d n := by
    by_contra hne
    rw [if_neg (Ne.symm hne)] at h2; omega
  subst hj
  rw [if_pos rfl] at h2
  refine ⟨rfl, by omega, by omega, fun i hi => ?_⟩
  have := h1 i
  rw [if_neg hi, if_neg hi] at this; omega

theorem cross_down {n : ℕ} {x y : Box d n} {j : Fin d}
    (h : val (glue n (false, x)) = val (glue n (true, y)) + Pi.single j 1) : False := by
  have := congrFun h (dir d n)
  rw [Pi.add_apply, val_glue, val_glue] at this
  have l1 := val_lt x (dir d n)
  simp at this
  omega

/-- Between the two copies there are only the edges straight across. -/
theorem norm_boxPair_cross {γ : Fin d → ℂ} (hγ : ∀ i, ‖γ i‖ ≤ 1) (n : ℕ) (x y : Box d n) :
    ‖boxPair γ (n + 1) (glue n (false, x)) (glue n (true, y))‖
      ≤ if Wrap (dir d n) x y then 1 else 0 := by
  have h1 : ∀ i, (val (glue n (true, y)) = val (glue n (false, x)) + Pi.single i 1 ∨
      val (glue n (false, x)) = val (glue n (true, y)) + Pi.single i 1) →
      i = dir d n ∧ Wrap (dir d n) x y := by
    rintro i (h | h)
    · exact cross_up h
    · exact (cross_down h).elim
  unfold boxPair edges
  split_ifs with hw
  · refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ i, if i = dir d n then (1 : ℝ) else 0 := by
          refine sum_le_sum fun i _ => ?_
          by_cases h : i = dir d n
          · rw [if_pos h]; split_ifs
            · exact hγ i
            · simp
          · rw [if_neg h, if_neg fun h' => h (h1 i h').1]; simp
      _ = 1 := by simp
  · rw [sum_eq_zero fun i _ => if_neg fun h' => hw (h1 i h').2, norm_zero]

section Torus

variable (d)

/-- The torus with `d` directions and all sides `2 ^ m`. -/
abbrev Torus (d m : ℕ) := Fin d → ZMod (2 ^ m)

/-- The nearest-neighbour pair function on the torus: `γ i` on every edge in direction `i`. -/
def torusPair {d : ℕ} (γ : Fin d → ℂ) (m : ℕ) : Torus d m → Torus d m → ℂ :=
  edges (fun i => Pi.single i 1) id γ

variable {d}

/-- The box with sides `2 ^ m` read as the torus. -/
def roll (m : ℕ) (x : Box d (d * m)) : Torus d m := fun i => (val x i : ZMod (2 ^ m))

theorem val_lt' {m : ℕ} (x : Box d (d * m)) (i : Fin d) : val x i < 2 ^ m := by
  have := val_lt x i; rwa [expo_mul] at this

theorem cast_eq {m a b : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m) (h : (a : ZMod (2 ^ m)) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem roll_injective (m : ℕ) : Function.Injective (roll (d := d) m) := fun x y h =>
  val_injective (funext fun i => cast_eq (val_lt' x i) (val_lt' y i) (congrFun h i))

/-- The torus and the box have the same sites. -/
noncomputable def rollEquiv (m : ℕ) : Box d (d * m) ≃ Torus d m :=
  Equiv.ofBijective (roll m) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨roll_injective m, by rw [card_box, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul, ← pow_mul,
      ← pow_mul, mul_comm]⟩)

theorem roll_adj {m : ℕ} {x y : Box d (d * m)} {i : Fin d} (h : roll m y = roll m x + Pi.single i 1) :
    val y = val x + Pi.single i 1 ∨ Wrap i x y := by
  have hne : ∀ j, j ≠ i → val x j = val y j := by
    intro j hj
    have := congrFun h j
    rw [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero] at this
    exact (cast_eq (val_lt' y j) (val_lt' x j) this).symm
  have hi := congrFun h i
  rw [Pi.add_apply, Pi.single_eq_same] at hi
  have hi' : ((val y i : ℕ) : ZMod (2 ^ m)) = ((val x i + 1 : ℕ) : ZMod (2 ^ m)) := by
    push_cast; exact hi
  have l1 := val_lt' x i
  rcases Nat.lt_or_ge (val x i + 1) (2 ^ m) with h1 | h1
  · left
    have := cast_eq (val_lt' y i) h1 hi'
    funext j
    by_cases hj : j = i
    · subst hj; simpa using this
    · rw [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero, hne j hj]
  · right
    have e : val x i + 1 = 2 ^ m := by omega
    rw [e] at hi'
    have : ((val y i : ℕ) : ZMod (2 ^ m)) = ((0 : ℕ) : ZMod (2 ^ m)) := by
      rw [hi', ZMod.natCast_self, Nat.cast_zero]
    exact ⟨by rw [expo_mul]; exact e, cast_eq (val_lt' y i) (by positivity) this, hne⟩

theorem adj_roll {m : ℕ} {x y : Box d (d * m)} {i : Fin d} (h : val y = val x + Pi.single i 1) :
    roll m y = roll m x + Pi.single i 1 := by
  funext j
  have := congrFun h j
  by_cases hj : j = i
  · subst hj
    rw [Pi.add_apply, Pi.single_eq_same] at this ⊢
    simp only [roll]; rw [this]; push_cast; rfl
  · rw [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero] at this ⊢
    simp only [roll]; rw [this]

/-- Torus and box differ by the edges that close the torus. -/
theorem sum_torus_sub_box_le {γ : Fin d → ℂ} (hγ : ∀ i, ‖γ i‖ ≤ 1) (m : ℕ) :
    ∑ x : Box d (d * m), ∑ y : Box d (d * m),
      ‖torusPair γ m (roll m x) (roll m y) - boxPair γ (d * m) x y‖ ≤ 2 * d * (2 ^ (d * m) / 2 ^ m) := by
  have h1 : ∀ x y : Box d (d * m), ‖torusPair γ m (roll m x) (roll m y) - boxPair γ (d * m) x y‖
      ≤ ∑ i, ((if Wrap i x y then (1 : ℝ) else 0) + (if Wrap i y x then (1 : ℝ) else 0)) := by
    intro x y
    unfold torusPair boxPair edges
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    have p1 : (0 : ℝ) ≤ if Wrap i x y then 1 else 0 := by split_ifs <;> norm_num
    have p2 : (0 : ℝ) ≤ if Wrap i y x then 1 else 0 := by split_ifs <;> norm_num
    simp only [id]
    by_cases hb : val y = val x + Pi.single i 1 ∨ val x = val y + Pi.single i 1
    · rw [if_pos hb, if_pos (hb.imp adj_roll adj_roll), sub_self, norm_zero]; linarith
    · rw [if_neg hb, sub_zero]
      by_cases ht : roll m y = roll m x + Pi.single i 1 ∨ roll m x = roll m y + Pi.single i 1
      · rw [if_pos ht]
        rcases ht with h | h
        · have := (roll_adj h).resolve_left fun h' => hb (Or.inl h')
          rw [if_pos this]; linarith [hγ i]
        · have := (roll_adj h).resolve_left fun h' => hb (Or.inr h')
          rw [if_pos this]; linarith [hγ i]
      · rw [if_neg ht, norm_zero]; linarith
  have h2 : ∀ i : Fin d, ∑ x : Box d (d * m), ∑ y : Box d (d * m), (if Wrap i x y then (1 : ℝ) else 0)
      ≤ 2 ^ (d * m) / 2 ^ m := by
    intro i; have := sum_wrap_le (d * m) i; rwa [expo_mul] at this
  calc _ ≤ ∑ x : Box d (d * m), ∑ y : Box d (d * m), ∑ i : Fin d,
        ((if Wrap i x y then (1 : ℝ) else 0) + (if Wrap i y x then (1 : ℝ) else 0)) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => h1 x y
    _ = ∑ i : Fin d, (∑ x : Box d (d * m), ∑ y : Box d (d * m), (if Wrap i x y then (1 : ℝ) else 0)
        + ∑ x : Box d (d * m), ∑ y : Box d (d * m), (if Wrap i y x then (1 : ℝ) else 0)) := by
        simp only [← sum_add_distrib]
        rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    _ ≤ ∑ _i : Fin d, (2 ^ (d * m) / 2 ^ m + 2 ^ (d * m) / 2 ^ m : ℝ) := by
        refine sum_le_sum fun i _ => add_le_add (h2 i) ?_
        rw [sum_comm]; exact h2 i
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Torus

end PairOrder
