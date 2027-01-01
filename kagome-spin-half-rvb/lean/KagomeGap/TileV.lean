import KagomeGap.Glue
import KagomeGap.TileData

/-! **The tile: `V` in closed form.** For given used legs (an even number) there are exactly two coverings; `V` is the sum of two products. -/

namespace KagomeGap.Kagome.Tile
open Finset

abbrev T : Finset Tri := para 1 1
/-- the six triangles round the point 0 -/
def tr : Fin 6 → Tri := ![⟨0, 0, true⟩, ⟨0, 0, false⟩, ⟨-1, 0, true⟩, ⟨0, -1, false⟩, ⟨0, -1, true⟩, ⟨1, -1, false⟩]
/-- six ring sites, six legs -/
def sl : Fin 12 → Site := ![⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨-1, 0, 0⟩, ⟨0, -1, 1⟩, ⟨1, -1, 2⟩,
  ⟨1, 0, 2⟩, ⟨-1, 1, 0⟩, ⟨-1, 0, 1⟩, ⟨0, -1, 2⟩, ⟨0, -1, 0⟩, ⟨1, -1, 1⟩]
def cod : Fin 6 → Fin 3 → Fin 12 := ![![0, 6, 1], ![1, 7, 2], ![3, 2, 8], ![4, 3, 9], ![10, 5, 4], ![11, 0, 5]]

theorem side_cod : ∀ k j i, (tr k).side j = sl i ↔ cod k j = i := by decide +kernel
theorem sl_inj : ∀ i j, sl i = sl j → i = j := by decide +kernel
theorem T_eq : T = univ.image tr := by decide +kernel
theorem sT : sites T = univ.image sl := by decide +kernel
theorem dT : ∀ i, deg T (sl i) = if 6 ≤ i.val then 1 else 2 := by decide +kernel
theorem tr_inj : ∀ i j, tr i = tr j → i = j := by decide +kernel
theorem tr_mem (k : Fin 6) : tr k ∈ T := by rw [T_eq]; exact mem_image_of_mem _ (mem_univ k)

noncomputable def eT : Fin 6 ≃ ↥T := Equiv.ofBijective (fun k => ⟨tr k, tr_mem k⟩) ⟨fun i j h => tr_inj i j (congrArg Subtype.val h), fun ⟨t, ht⟩ => by
  rw [T_eq] at ht
  obtain ⟨k, _, hk⟩ := mem_image.1 ht
  exact ⟨k, Subtype.ext hk⟩⟩
theorem eT_val (k : Fin 6) : (eT k).1 = tr k := rfl

def lhs (d : Fin 6 → Option (Fin 3)) : Fin 12 → ℕ :=
    ![uses (d 0) 0 + uses (d 5) 1, uses (d 0) 2 + uses (d 1) 0, uses (d 1) 2 + uses (d 2) 1, uses (d 2) 0 + uses (d 3) 1,
      uses (d 3) 0 + uses (d 4) 2, uses (d 4) 1 + uses (d 5) 2, uses (d 0) 1, uses (d 1) 1, uses (d 2) 2, uses (d 3) 2, uses (d 4) 0,
      uses (d 5) 0]
theorem sum12 (d : Fin 6 → Option (Fin 3)) (i : Fin 12) : (∑ k, ∑ j, if cod k j = i then uses (d k) j else 0) = lhs d i := by
  unfold lhs
  rw [Fin.sum_univ_six]
  simp only [Fin.sum_univ_three]
  fin_cases i <;> simp [cod]

theorem used12 (c : Choice T) (i : Fin 12) :
    used c (sl i) = ∑ k : Fin 6, ∑ j : Fin 3, if cod k j = i then uses (c (eT k)) j else 0 := by
  rw [used_sum, ← eT.sum_comp]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  exact if_congr (by rw [eT_val]; exact side_cod k j i) rfl rfl

def b (n : Bool) : ℕ := if n then 1 else 0
def rhs (n0 n1 n2 n3 n4 n5 : Bool) : Fin 12 → ℕ := ![1, 1, 1, 1, 1, 1, b n0, b n1, b n2, b n3, b n4, b n5]

theorem want (l : Label) (i : Fin 12) : (if deg T (sl i) = 1 ∧ l (sl i) ≠ none then 0 else 1) =
    rhs (l (sl 6)).isNone (l (sl 7)).isNone (l (sl 8)).isNone (l (sl 9)).isNone (l (sl 10)).isNone (l (sl 11)).isNone i := by
  have k : ∀ o : Option (Fin 2), (if o ≠ none then 0 else 1) = b o.isNone := by decide
  rw [dT]
  fin_cases i
  iterate 6 rfl
  all_goals
    simp only [rhs]
    first
      | exact (if_congr (and_iff_right rfl) rfl rfl).trans (k (l (sl 6)))
      | exact (if_congr (and_iff_right rfl) rfl rfl).trans (k (l (sl 7)))
      | exact (if_congr (and_iff_right rfl) rfl rfl).trans (k (l (sl 8)))
      | exact (if_congr (and_iff_right rfl) rfl rfl).trans (k (l (sl 9)))
      | exact (if_congr (and_iff_right rfl) rfl rfl).trans (k (l (sl 10)))
      | exact (if_congr (and_iff_right rfl) rfl rfl).trans (k (l (sl 11)))

/-- the twelve equations of a covering -/
def Eqs (d0 d1 d2 d3 d4 d5 : Option (Fin 3)) (n0 n1 n2 n3 n4 n5 : Bool) : Prop :=
  uses d0 1 = b n0 ∧ uses d1 1 = b n1 ∧ uses d0 2 + uses d1 0 = 1 ∧ uses d2 2 = b n2 ∧ uses d1 2 + uses d2 1 = 1 ∧ uses d3 2 = b n3 ∧
  uses d2 0 + uses d3 1 = 1 ∧ uses d4 0 = b n4 ∧ uses d3 0 + uses d4 2 = 1 ∧ uses d5 0 = b n5 ∧ uses d4 1 + uses d5 2 = 1 ∧
  uses d0 0 + uses d5 1 = 1

theorem cov_eqs (c : Choice T) (l : Label) : Covers c l ↔ Eqs (c (eT 0)) (c (eT 1)) (c (eT 2)) (c (eT 3)) (c (eT 4)) (c (eT 5))
    (l (sl 6)).isNone (l (sl 7)).isNone (l (sl 8)).isNone (l (sl 9)).isNone (l (sl 10)).isNone (l (sl 11)).isNone := by
  have e : Covers c l ↔ ∀ i : Fin 12, lhs (fun k => c (eT k)) i = rhs (l (sl 6)).isNone (l (sl 7)).isNone (l (sl 8)).isNone (l (sl 9)).isNone (l (sl 10)).isNone
      (l (sl 11)).isNone i := by
    unfold Covers
    rw [sT]
    constructor
    · intro H i
      have := H (sl i) (mem_image_of_mem _ (mem_univ i))
      rw [want, used12, sum12 fun k => c (eT k)] at this; exact this
    · intro H s hs
      obtain ⟨i, _, rfl⟩ := mem_image.1 hs
      rw [want, used12, sum12 fun k => c (eT k)]; exact H i
  rw [e]
  constructor
  · intro H; exact ⟨H 6, H 7, H 1, H 8, H 2, H 9, H 3, H 10, H 4, H 11, H 5, H 0⟩
  · rintro ⟨h6, h7, h1, h8, h2, h9, h3, h10, h4, h11, h5, h0⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
    · exact h11

def LL : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]
/-- the choice of triangle `k` -/
def gg (k : Fin 6) (a n : Bool) : Option (Fin 3) := if n then (if a then some (LL k + 2) else some (LL k)) else if a then some (LL k + 1) else none

/-- one triangle: the arrow at its first ring site and the leg fix the choice -/
theorem st0 : ∀ n a d, uses d 1 = b n → uses d 0 = b a → d = gg 0 a n ∧ uses d 2 + b (nx a n) = 1 := by decide
theorem st1 : ∀ n a d, uses d 1 = b n → uses d 0 = b a → d = gg 1 a n ∧ uses d 2 + b (nx a n) = 1 := by decide
theorem st2 : ∀ n a d, uses d 2 = b n → uses d 1 = b a → d = gg 2 a n ∧ uses d 0 + b (nx a n) = 1 := by decide
theorem st3 : ∀ n a d, uses d 2 = b n → uses d 1 = b a → d = gg 3 a n ∧ uses d 0 + b (nx a n) = 1 := by decide
theorem st4 : ∀ n a d, uses d 0 = b n → uses d 2 = b a → d = gg 4 a n ∧ uses d 1 + b (nx a n) = 1 := by decide
theorem st5 : ∀ n a d, uses d 0 = b n → uses d 2 = b a → d = gg 5 a n ∧ uses d 1 + b (nx a n) = 1 := by decide

/-- the equations have no other solutions than the two below -/
theorem only_two {n0 n1 n2 n3 n4 n5 : Bool} {d0 d1 d2 d3 d4 d5 : Option (Fin 3)} (h : Eqs d0 d1 d2 d3 d4 d5 n0 n1 n2 n3 n4 n5) :
    ∃ a : Bool, d0 = gg 0 a n0 ∧ d1 = gg 1 (nx a n0) n1 ∧ d2 = gg 2 (nx (nx a n0) n1) n2 ∧ d3 = gg 3 (nx (nx (nx a n0) n1) n2) n3 ∧
      d4 = gg 4 (nx (nx (nx (nx a n0) n1) n2) n3) n4 ∧ d5 = gg 5 (nx (nx (nx (nx (nx a n0) n1) n2) n3) n4) n5 := by
  obtain ⟨h6, h7, h1, h8, h2, h9, h3, h10, h4, h11, h5, _⟩ := h
  obtain ⟨a, ha⟩ := (by decide : ∀ d, ∃ a, uses d 0 = b a) d0
  obtain ⟨e0, r0⟩ := st0 _ _ _ h6 ha
  obtain ⟨e1, r1⟩ := st1 _ _ _ h7 (by omega : uses d1 0 = b (nx a n0))
  obtain ⟨e2, r2⟩ := st2 _ _ _ h8 (by omega : uses d2 1 = b (nx (nx a n0) n1))
  obtain ⟨e3, r3⟩ := st3 _ _ _ h9 (by omega : uses d3 1 = b (nx (nx (nx a n0) n1) n2))
  obtain ⟨e4, r4⟩ := st4 _ _ _ h10 (by omega : uses d4 2 = b (nx (nx (nx (nx a n0) n1) n2) n3))
  obtain ⟨e5, _⟩ := st5 _ _ _ h11 (by omega : uses d5 2 = b (nx (nx (nx (nx (nx a n0) n1) n2) n3) n4))
  exact ⟨a, e0, e1, e2, e3, e4, e5⟩

instance (d0 d1 d2 d3 d4 d5 : Option (Fin 3)) (n0 n1 n2 n3 n4 n5 : Bool) : Decidable (Eqs d0 d1 d2 d3 d4 d5 n0 n1 n2 n3 n4 n5) := by
  unfold Eqs; infer_instance

theorem are_two : ∀ n0 n1 n2 n3 n4 n5, evN n0 n1 n2 n3 n4 n5 = true → ∀ a : Bool, Eqs (gg 0 a n0) (gg 1 (nx a n0) n1)
    (gg 2 (nx (nx a n0) n1) n2) (gg 3 (nx (nx (nx a n0) n1) n2) n3) (gg 4 (nx (nx (nx (nx a n0) n1) n2) n3) n4)
    (gg 5 (nx (nx (nx (nx (nx a n0) n1) n2) n3) n4) n5) n0 n1 n2 n3 n4 n5 := by decide +kernel

theorem even_ev : ∀ n0 n1 n2 n3 n4 n5, Even (∑ i, rhs n0 n1 n2 n3 n4 n5 i) → evN n0 n1 n2 n3 n4 n5 = true := by decide +kernel

theorem good_ev {l : Label} (g : Good T l) : evN (l (sl 6)).isNone (l (sl 7)).isNone (l (sl 8)).isNone (l (sl 9)).isNone (l (sl 10)).isNone
    (l (sl 11)).isNone = true := by
  refine even_ev _ _ _ _ _ _ ?_
  have : cnt T l = ∑ i, rhs (l (sl 6)).isNone (l (sl 7)).isNone (l (sl 8)).isNone (l (sl 9)).isNone (l (sl 10)).isNone (l (sl 11)).isNone i := by
    rw [cnt, card_filter, sT, sum_image fun i _ j _ h => sl_inj i j h]
    refine sum_congr rfl fun i _ => ?_
    rw [← want]; split_ifs <;> first | rfl | contradiction
  rwa [Good, this] at g

def rs (k : ℕ) : Site := [⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨-1, 0, 0⟩, ⟨0, -1, 1⟩, ⟨1, -1, 2⟩].getD k ⟨0, 0, 0⟩
def es (k : ℕ) : Site := [⟨1, 0, 2⟩, ⟨-1, 1, 0⟩, ⟨-1, 0, 1⟩, ⟨0, -1, 2⟩, ⟨0, -1, 0⟩, ⟨1, -1, 1⟩].getD k ⟨0, 0, 0⟩

section Value
variable (l : Label)
def nn (k : ℕ) : Bool := (l (es k)).isNone
def ar (a : Bool) : Fin 6 → Bool := ![a, nx a (nn l 0), nx (nx a (nn l 0)) (nn l 1), nx (nx (nx a (nn l 0)) (nn l 1)) (nn l 2),
  nx (nx (nx (nx a (nn l 0)) (nn l 1)) (nn l 2)) (nn l 3), nx (nx (nx (nx (nx a (nn l 0)) (nn l 1)) (nn l 2)) (nn l 3)) (nn l 4)]
/-- the two coverings -/
noncomputable def cv (a : Bool) : Choice T := fun t => gg (eT.symm t) (ar l a (eT.symm t)) (nn l (eT.symm t).val)
theorem cv_at (a : Bool) (k : Fin 6) : cv l a (eT k) = gg k (ar l a k) (nn l k.val) := by rw [cv, Equiv.symm_apply_apply]

theorem covers_iff (g : Good T l) (c : Choice T) : Covers c l ↔ c = cv l true ∨ c = cv l false := by
  constructor
  · intro h
    obtain ⟨a, e0, e1, e2, e3, e4, e5⟩ := only_two ((cov_eqs c l).1 h)
    have : c = cv l a := by
      funext t
      obtain ⟨k, rfl⟩ := eT.surjective t
      rw [cv_at]
      fin_cases k
      · exact e0
      · exact e1
      · exact e2
      · exact e3
      · exact e4
      · exact e5
    cases a
    · exact Or.inr this
    · exact Or.inl this
  · intro h
    obtain ⟨a, rfl⟩ : ∃ a, c = cv l a := by rcases h with h | h <;> exact ⟨_, h⟩
    rw [cov_eqs, cv_at, cv_at, cv_at, cv_at, cv_at, cv_at]
    exact are_two _ _ _ _ _ _ (good_ev g) a

theorem cv_ne : cv l true ≠ cv l false := fun h => by
  have := congrFun h (eT 0)
  rw [cv_at, cv_at] at this
  exact (by decide : ∀ n, gg 0 true n ≠ gg 0 false n) _ this

theorem amp_cv (a : Bool) (σ : Site → Fin 2) : amp (cv l a) σ = wF (nn l) (fun k => σ (rs k)) (fun k => σ (es k)) a := by
  rw [amp_am, ← eT.prod_comp, Fin.prod_univ_six]
  simp only [cv_at, eT_val]
  have f0 : ∀ a n, am (gg 0 a n) (tr 0) σ = fz a n (σ (rs 0)) (σ (es 0)) (σ (rs 1)) := fun a n => by cases a <;> cases n <;> rfl
  have f1 : ∀ a n, am (gg 1 a n) (tr 1) σ = fz a n (σ (rs 1)) (σ (es 1)) (σ (rs 2)) := fun a n => by cases a <;> cases n <;> rfl
  have f2 : ∀ a n, am (gg 2 a n) (tr 2) σ = fz a n (σ (rs 2)) (σ (es 2)) (σ (rs 3)) := fun a n => by cases a <;> cases n <;> rfl
  have f3 : ∀ a n, am (gg 3 a n) (tr 3) σ = fz a n (σ (rs 3)) (σ (es 3)) (σ (rs 4)) := fun a n => by cases a <;> cases n <;> rfl
  have f4 : ∀ a n, am (gg 4 a n) (tr 4) σ = fz a n (σ (rs 4)) (σ (es 4)) (σ (rs 5)) := fun a n => by cases a <;> cases n <;> rfl
  have f5 : ∀ a n, am (gg 5 a n) (tr 5) σ = fz a n (σ (rs 5)) (σ (es 5)) (σ (rs 0)) := fun a n => by cases a <;> cases n <;> rfl
  rw [f0, f1, f2, f3, f4, f5]; rfl

/-- **`V` of the tile in closed form** -/
theorem tile_V (g : Good T l) (σ : Site → Fin 2) : V T l σ = if Ok T l σ then
    wF (nn l) (fun k => σ (rs k)) (fun k => σ (es k)) true + wF (nn l) (fun k => σ (rs k)) (fun k => σ (es k)) false else 0 := by
  by_cases ok : Ok T l σ
  · have e : (univ.filter fun c : Choice T => Covers c l) = {cv l true, cv l false} := by
      ext c; rw [mem_filter, mem_insert, mem_singleton, covers_iff l g]; simp
    have p := sum_pair (f := fun c => amp c σ) (cv_ne l)
    rw [← e, sum_filter] at p
    rw [if_pos ok, V_sum, ← amp_cv, ← amp_cv, ← p]
    exact sum_congr rfl fun c _ => if_congr (and_iff_right ok) rfl rfl
  · rw [if_neg ok, V_ok ok]
end Value
#print axioms tile_V
end KagomeGap.Kagome.Tile
