import Heat.Statement
import PairOrder.Fock

/-!
# The singlets of one vertex as orthogonal states

Taken over from `Doped/Local.lean` of our earlier paper with the orbitals of the present model; statements and proofs are the same.
`X_orth`: `X_A⁺ X_B = δ_AB · (projection onto the empty vertex)` for the creators `X_A` of the chosen singlet on an even set `A`.
-/

open Finset
open scoped ComplexConjugate InnerProductSpace symmDiff
open PairOrder (Electrons occ hole)

namespace Heat
open Slot

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M L : ℕ} [NeZero L] {c : Orb M L × Bool → H →L[ℂ] H} {vac : H}

/-- The number of electrons in the orbital `a`. -/
noncomputable def num (c : Orb M L × Bool → H →L[ℂ] H) (a : Orb M L) : H →L[ℂ] H := occ c (a, true) + occ c (a, false)

/-! ### Operators on a set of orbitals -/

def Free (c : Orb M L × Bool → H →L[ℂ] H) (T : Set (Orb M L)) (Z : H →L[ℂ] H) : Prop :=
  ∀ i : Orb M L × Bool, i.1 ∉ T → Commute Z (c i) ∧ Commute Z (star (c i))

def Ins (c : Orb M L × Bool → H →L[ℂ] H) (T : Set (Orb M L)) (Z : H →L[ℂ] H) : Prop :=
  ∀ W : H →L[ℂ] H, (∀ i : Orb M L × Bool, i.1 ∈ T → Commute W (c i) ∧ Commute W (star (c i))) → Commute W Z

/-- An even operator on the orbitals in `T`. -/
structure On (c : Orb M L × Bool → H →L[ℂ] H) (T : Set (Orb M L)) (Z : H →L[ℂ] H) : Prop where
  free : Free c T Z
  ins : Ins c T Z

theorem commute_star {W Z : H →L[ℂ] H} (h : Commute (star W) Z) : Commute W (star Z) := by
  have := h.star_star; rwa [star_star] at this

namespace On
variable {T T' : Set (Orb M L)} {Z Z' : H →L[ℂ] H}
theorem one : On c T 1 := ⟨fun _ _ => ⟨Commute.one_left _, Commute.one_left _⟩, fun _ _ => Commute.one_right _⟩
theorem zero : On c T 0 := ⟨fun _ _ => ⟨Commute.zero_left _, Commute.zero_left _⟩, fun _ _ => Commute.zero_right _⟩
theorem mul (h : On c T Z) (k : On c T Z') : On c T (Z * Z') :=
  ⟨fun i hi => ⟨(h.free i hi).1.mul_left (k.free i hi).1, (h.free i hi).2.mul_left (k.free i hi).2⟩, fun W hW => (h.ins W hW).mul_right (k.ins W hW)⟩
theorem add (h : On c T Z) (k : On c T Z') : On c T (Z + Z') :=
  ⟨fun i hi => ⟨(h.free i hi).1.add_left (k.free i hi).1, (h.free i hi).2.add_left (k.free i hi).2⟩, fun W hW => (h.ins W hW).add_right (k.ins W hW)⟩
theorem sub (h : On c T Z) (k : On c T Z') : On c T (Z - Z') :=
  ⟨fun i hi => ⟨(h.free i hi).1.sub_left (k.free i hi).1, (h.free i hi).2.sub_left (k.free i hi).2⟩, fun W hW => (h.ins W hW).sub_right (k.ins W hW)⟩
theorem smul (r : ℂ) (h : On c T Z) : On c T (r • Z) :=
  ⟨fun i hi => ⟨(h.free i hi).1.smul_left r, (h.free i hi).2.smul_left r⟩, fun W hW => (h.ins W hW).smul_right r⟩
theorem star (h : On c T Z) : On c T (star Z) := by
  refine ⟨fun i hi => ?_, fun W hW => ?_⟩
  · have h1 := (h.free i hi).1.star_star
    have h2 := (h.free i hi).2.star_star
    rw [star_star] at h2
    exact ⟨h2, h1⟩
  · refine commute_star (h.ins _ fun i hi => ?_)
    have h1 := (hW i hi).1.star_star
    have h2 := (hW i hi).2.star_star
    rw [star_star] at h2
    exact ⟨h2, h1⟩
theorem sum {ι : Type*} (s : Finset ι) {F : ι → H →L[ℂ] H} (h : ∀ i ∈ s, On c T (F i)) : On c T (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | insert a s ha ih => rw [sum_insert ha]; exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))
theorem prod {ι : Type*} (l : List ι) {F : ι → H →L[ℂ] H} (h : ∀ i ∈ l, On c T (F i)) : On c T (l.map F).prod := by
  induction l with
  | nil => exact one
  | cons a l ih => rw [List.map_cons, List.prod_cons]; exact (h a List.mem_cons_self).mul (ih fun i hi => h i (List.mem_cons_of_mem _ hi))
theorem mono (h : On c T Z) (hT : T ⊆ T') : On c T' Z := ⟨fun i hi => h.free i fun hh => hi (hT hh), fun W hW => h.ins W fun i hi => hW i (hT hi)⟩
/-- Operators on disjoint sets of orbitals commute. -/
theorem comm (h : On c T Z) (k : On c T' Z') (hT : Disjoint T T') : Commute Z Z' :=
  k.ins Z fun i hi => h.free i fun hh => Set.disjoint_left.mp hT hh hi
end On

section
variable (he : Electrons c vac)
include he

theorem on_ss {T : Set (Orb M L)} {i j : Orb M L × Bool} (hi : i.1 ∈ T) (hj : j.1 ∈ T) : On c T (star (c i) * star (c j)) := by
  refine ⟨fun k hk => ?_, fun W hW => ((hW i hi).2).mul_right (hW j hj).2⟩
  have h1 : i ≠ k := fun h => hk (h ▸ hi)
  have h2 : j ≠ k := fun h => hk (h ▸ hj)
  constructor
  · change star (c i) * star (c j) * c k = c k * (star (c i) * star (c j))
    rw [mul_assoc, he.sc h2, mul_neg, ← mul_assoc, he.sc h1, neg_mul, neg_neg, mul_assoc]
  · change star (c i) * star (c j) * star (c k) = star (c k) * (star (c i) * star (c j))
    rw [mul_assoc, he.ss j k, mul_neg, ← mul_assoc, he.ss i k, neg_mul, neg_neg, mul_assoc]

theorem on_singlet {T : Set (Orb M L)} {a b : Orb M L} (ha : a ∈ T) (hb : b ∈ T) : On c T (singlet c a b) :=
  ((on_ss he ha hb).sub (on_ss he ha hb)).smul _

theorem on_occ {T : Set (Orb M L)} {i : Orb M L × Bool} (hi : i.1 ∈ T) : On c T (occ c i) :=
  ⟨fun k hk => ⟨he.occ_comm_c fun h => hk (h ▸ hi), he.occ_comm_s fun h => hk (h ▸ hi)⟩, fun W hW => ((hW i hi).2).mul_right (hW i hi).1⟩

theorem on_num {T : Set (Orb M L)} {a : Orb M L} (ha : a ∈ T) : On c T (num c a) := (on_occ he ha).add (on_occ he ha)
theorem on_hole {T : Set (Orb M L)} {a : Orb M L} (ha : a ∈ T) : On c T (hole c a) := (On.one.sub (on_occ he ha)).mul (On.one.sub (on_occ he ha))

theorem on_fill {T : Set (Orb M L)} (v : Vertex L) : ∀ l : List (Slot M), (∀ s ∈ l, (v, s) ∈ T) → On c T (fill c v l)
  | [], _ => by rw [fill]; exact On.one
                simp
  | [s], _ => by rw [fill]; exact On.one
                 simp
  | s :: s' :: l, h => by
    rw [fill]
    exact (on_singlet he (h s (by simp)) (h s' (by simp))).mul (on_fill v l fun t ht => h t (by simp [ht]))

/-- The orbitals of the site `v`. -/
def at' (v : Vertex L) : Set (Orb M L) := {a | a.1 = v}
omit he in
theorem at_disj {v w : Vertex L} (h : v ≠ w) : Disjoint (at' (M := M) v) (at' (M := M) w) := Set.disjoint_left.mpr fun a (h1 : a.1 = v) (h2 : a.1 = w) => h (h1.symm.trans h2)

theorem on_cluster (v : Vertex L) (A : Finset (Slot M)) : On c (at' v) (cluster c v A) := on_fill he v _ fun _ _ => rfl
theorem on_vacant (v : Vertex L) : On c (at' v) (vacant c v) := On.prod _ fun _ _ => on_hole he rfl
theorem on_swap (v : Vertex L) (A' A : Finset (Slot M)) : On c (at' v) (swap c v A' A) := ((on_cluster he v A').mul (on_vacant he v)).mul (on_cluster he v A).star

/-! ### One pair -/

theorem c_star (i j : Orb M L × Bool) (u : H) : c i (star (c j) u) = (if i = j then (1 : ℂ) else 0) • u - star (c j) (c i u) := by
  have h := congrArg (fun T : H →L[ℂ] H => T u) (he.mixed i j)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply] at h
  rw [eq_sub_iff_add_eq, h]; split_ifs <;> simp

theorem singlet_norm {a b : Orb M L} (hab : a ≠ b) {x : H} (ha : ∀ s, c (a, s) x = 0) (hb : ∀ s, c (b, s) x = 0) :
    star (singlet c a b) (singlet c a b x) = x := by
  have r : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have e : star (singlet c a b) = ((√2 : ℝ) : ℂ)⁻¹ • (c (b, false) * c (a, true) - c (b, true) * c (a, false)) := by
    rw [singlet, star_smul, star_sub, star_mul, star_mul, star_star, star_star, star_star, star_star]
    congr 1
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
  rw [e, singlet]
  have hab' := hab.symm
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, map_smul, map_sub, c_star he, ha, hb, map_zero,
    Prod.mk.injEq, hab, hab', and_false, false_and, and_true, if_true, if_false, one_smul, zero_smul, sub_zero, zero_sub, map_neg, smul_neg,
    reduceCtorEq, Bool.false_eq_true]
  have f : ∀ z : ℂ, z * z = 1 / 2 → z • (z • x - -(z • x)) = x := fun z hz => by
    rw [sub_neg_eq_add, ← two_smul ℂ (z • x), smul_smul, smul_smul, show z * 2 * z = 1 by linear_combination 2 * hz, one_smul]
  exact f _ r

theorem num_star (a : Orb M L) (s : Bool) : num c a * star (c (a, s)) = star (c (a, s)) * (num c a + 1) := by
  have h1 : Commute (occ c (a, !s)) (star (c (a, s))) := he.occ_comm_s (by simp)
  have h2 : num c a = occ c (a, s) + occ c (a, !s) := by cases s <;> simp [num, add_comm]
  rw [h2, add_mul, he.occ_mul_star, h1.eq, mul_add, mul_add, he.star_mul_occ, zero_add, mul_one, add_comm]

theorem num_star_ne {a b : Orb M L} (h : a ≠ b) (s : Bool) : num c a * star (c (b, s)) = star (c (b, s)) * num c a := by
  rw [num, add_mul, mul_add, (he.occ_comm_s (show (a, true) ≠ (b, s) from fun e => h (congrArg Prod.fst e))).eq,
    (he.occ_comm_s (show (a, false) ≠ (b, s) from fun e => h (congrArg Prod.fst e))).eq]

theorem num_singlet_left {a b : Orb M L} (h : a ≠ b) : num c a * singlet c a b = singlet c a b * (num c a + 1) := by
  have e : ∀ s s', num c a * (star (c (a, s)) * star (c (b, s'))) = star (c (a, s)) * star (c (b, s')) * (num c a + 1) := fun s s' => by
    rw [← mul_assoc, num_star he, mul_assoc, add_mul, num_star_ne he h]; simp only [mul_add, mul_one, one_mul, mul_assoc]
  rw [singlet, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, e, e]

theorem num_singlet_right {a b : Orb M L} (h : a ≠ b) : num c b * singlet c a b = singlet c a b * (num c b + 1) := by
  have e : ∀ s s', num c b * (star (c (a, s)) * star (c (b, s'))) = star (c (a, s)) * star (c (b, s')) * (num c b + 1) := fun s s' => by
    rw [← mul_assoc, num_star_ne he h.symm, mul_assoc, num_star he, ← mul_assoc]
  rw [singlet, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, e, e]

omit he in
theorem num_zero {a : Orb M L} {x : H} (h : ∀ s, c (a, s) x = 0) : num c a x = 0 := by
  simp [num, occ, h]

/-- A list of singlets on empty orbitals. -/
theorem fill_spec (v : Vertex L) {y : H} (hy : ∀ s σ, c ((v, s), σ) y = 0) : ∀ l : List (Slot M), l.Nodup → Even l.length →
    star (fill c v l) (fill c v l y) = y ∧ (∀ s ∉ l, ∀ σ, c ((v, s), σ) (fill c v l y) = 0) ∧
    ∀ s, num c (v, s) (fill c v l y) = if s ∈ l then fill c v l y else 0
  | [], _, _ => by
    have e : fill c v [] = 1 := by rw [fill]; simp
    rw [e]
    refine ⟨by simp, fun s _ σ => hy s σ, fun s => ?_⟩
    rw [if_neg (by simp)]; exact num_zero (hy s)
  | [s], _, h => by simp at h
  | a :: b :: l, hn, hl => by
    have hl' : Even l.length := by simpa [Nat.even_add_one] using hl
    obtain ⟨h1, h2, h3⟩ := fill_spec v hy l (hn.tail.tail) hl'
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    have hab : ((v, a) : Orb M L) ≠ (v, b) := fun h => hn.1.1 (congrArg Prod.snd h)
    have e : fill c v (a :: b :: l) = singlet c (v, a) (v, b) * fill c v l := by rw [fill]
    set z := fill c v l y with hz
    have za := h2 a hn.1.2
    have zb := h2 b hn.2.1
    rw [e, star_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ← hz, singlet_norm he hab za zb]
    refine ⟨h1, fun s hs σ => ?_, fun s => ?_⟩
    · simp only [List.mem_cons, not_or] at hs
      have hf := (on_singlet he (T := {(v, a), (v, b)}) (c := c) (Or.inl rfl) (Or.inr rfl)).free ((v, s), σ) (by
        simp [hs.1, hs.2.1])
      have := congrArg (fun T : H →L[ℂ] H => T z) hf.1.eq
      simp only [ContinuousLinearMap.mul_apply] at this
      rw [← this, h2 s hs.2.2, map_zero]
    · by_cases sa : s = a
      · subst sa
        have := congrArg (fun T : H →L[ℂ] H => T z) (num_singlet_left he hab)
        simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply] at this
        rw [this, num_zero za, zero_add, if_pos (by simp)]
      by_cases sb : s = b
      · subst sb
        have := congrArg (fun T : H →L[ℂ] H => T z) (num_singlet_right he hab)
        simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply] at this
        rw [this, num_zero zb, zero_add, if_pos (by simp)]
      have hc : Commute (num c (v, s)) (singlet c (v, a) (v, b)) :=
        (on_num he (T := {(v, s)}) rfl).comm (on_singlet he (T := {(v, a), (v, b)}) (Or.inl rfl) (Or.inr rfl)) (by
          rw [Set.disjoint_left]; rintro _ rfl h
          simp [sa, sb] at h)
      have := congrArg (fun T : H →L[ℂ] H => T z) hc.eq
      simp only [ContinuousLinearMap.mul_apply] at this
      rw [this, h3 s]
      by_cases sl : s ∈ l
      · rw [if_pos sl, if_pos (by simp [sl])]
      · rw [if_neg sl, if_neg (by simp [sl, sa, sb]), map_zero]

/-! ### The empty site -/

theorem c_hole (a : Orb M L) (s : Bool) : c (a, s) * hole c a = 0 := by
  have h1 : ∀ i, c i * (1 - occ c i) = 0 := fun i => by
    rw [mul_sub, mul_one, occ, ← mul_assoc, he.cs_self, sub_mul, one_mul, he.occ_mul_self_c]; simp
  cases s
  · rw [hole, (he.empt_comm (i := (a, true)) (j := (a, false)) (by simp)).eq, ← mul_assoc, h1, zero_mul]
  · rw [hole, ← mul_assoc, h1, zero_mul]

omit he in
theorem mem_slots (s : Slot M) : s ∈ (slots M) := by
  cases s with
  | orb f i => cases f <;> simp [slots]
  | fwd j => fin_cases j <;> simp [slots]
  | bwd j => fin_cases j <;> simp [slots]
  | idle => simp [slots]
omit he in
theorem nodup_slots : (slots M).Nodup := by
  unfold slots; rw [List.nodup_append']
  refine ⟨?_, by simp, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun i _ => by simp, (List.nodup_finRange M).imp fun {i j} hij => ?_⟩
    simp only [Function.onFun, List.disjoint_left]; intro a ha hb; simp at ha hb
    rcases ha with rfl | rfl <;> simp [hij] at hb
  · rw [List.disjoint_left]; intro a ha hb; simp at ha
    obtain ⟨i, rfl | rfl⟩ := ha <;> simp at hb

theorem hole_comm (a b : Orb M L) : Commute (hole c a) (hole c b) := by
  by_cases h : a = b
  · rw [h]
  · exact (on_hole he (T := {a}) rfl).comm (on_hole he (T := {b}) rfl) (by simpa using h)

theorem c_vacant (v : Vertex L) (s : Slot M) (σ : Bool) : c ((v, s), σ) * vacant c v = 0 := by
  have key : ∀ l : List (Slot M), s ∈ l → c ((v, s), σ) * (l.map fun s => hole c (v, s)).prod = 0 := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons a l ih =>
      intro h
      rw [List.map_cons, List.prod_cons]
      by_cases ha : s = a
      · rw [← ha, ← mul_assoc, c_hole he, zero_mul]
      · have hl : s ∈ l := by simpa [ha] using h
        have hc := ((on_hole he (T := {((v, a) : Orb M L)}) (c := c) rfl).free ((v, s), σ) (by simpa using ha)).1
        rw [← mul_assoc, ← hc.eq, mul_assoc, ih hl, mul_zero]
  exact key (slots M) (mem_slots s)

theorem vacant_fix {v : Vertex L} {x : H} (h : ∀ s σ, c ((v, s), σ) x = 0) : vacant c v x = x := by
  have key : ∀ l : List (Slot M), (l.map fun s => hole c (v, s)).prod x = x := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply, ih]
      simp [hole, occ, h]
  exact key (slots M)

theorem c_vacant_ap (v : Vertex L) (s : Slot M) (σ : Bool) (x : H) : c ((v, s), σ) (vacant c v x) = 0 := by
  rw [← ContinuousLinearMap.mul_apply, c_vacant he]; rfl

theorem vacant_idem (v : Vertex L) : vacant c v * vacant c v = vacant c v := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.mul_apply]
  exact vacant_fix he (v := v) (x := vacant c v x) fun s σ => c_vacant_ap he v s σ x

theorem star_vacant (v : Vertex L) : star (vacant c v) = vacant c v := by
  have key : ∀ l : List (Slot M), star (l.map fun s => hole c (v, s)).prod = (l.map fun s => hole c (v, s)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, star_mul, ih, he.star_hole]
      have hc : Commute (l.map fun s => hole c (v, s)).prod (hole c (v, a)) := Commute.list_prod_left _ _ fun y hy => by
        obtain ⟨s, -, rfl⟩ := List.mem_map.mp hy; exact hole_comm he _ _
      exact hc.eq
  exact key (slots M)

/-! ### The singlets on a set -/

/-- Creates the singlets on `A` at the empty site `v`. -/
noncomputable def X (c : Orb M L × Bool → H →L[ℂ] H) (v : Vertex L) (A : Finset (Slot M)) : H →L[ℂ] H := cluster c v A * vacant c v

theorem on_X (v : Vertex L) (A : Finset (Slot M)) : On c (at' v) (X c v A) := (on_cluster he v A).mul (on_vacant he v)

theorem swap_eq (v : Vertex L) (A' A : Finset (Slot M)) : swap c v A' A = X c v A' * star (X c v A) := by
  rw [swap, X, X, star_mul, star_vacant he, mul_assoc (cluster c v A') (vacant c v) (vacant c v * _), ← mul_assoc (vacant c v) (vacant c v), vacant_idem he, mul_assoc]

theorem X_vacant (v : Vertex L) (A : Finset (Slot M)) : X c v A * vacant c v = X c v A := by rw [X, mul_assoc, vacant_idem he]

omit he in
theorem even_len {A : Finset (Slot M)} (hA : A ∈ evens M) : Even ((slots M).filter (· ∈ A)).length := by
  have h1 : ((slots M).filter (· ∈ A)).toFinset = A := by ext s; simp [mem_slots]
  rw [← List.toFinset_card_of_nodup (nodup_slots.filter _), h1]
  exact (mem_filter.mp hA).2

theorem X_spec (v : Vertex L) {A : Finset (Slot M)} (hA : A ∈ evens M) (x : H) : star (cluster c v A) (X c v A x) = vacant c v x ∧
    ∀ s, num c (v, s) (X c v A x) = if s ∈ A then X c v A x else 0 := by
  obtain ⟨h1, -, h3⟩ := fill_spec he v (y := vacant c v x) (fun s σ => c_vacant_ap he v s σ x) _ (nodup_slots.filter (· ∈ A)) (even_len hA)
  refine ⟨h1, fun s => ?_⟩
  have h := h3 s
  have e : s ∈ (slots M).filter (· ∈ A) ↔ s ∈ A := by simp [mem_slots]
  rw [if_congr e rfl rfl] at h
  exact h

theorem num_X (v : Vertex L) {A : Finset (Slot M)} (hA : A ∈ evens M) (s : Slot M) : num c (v, s) * X c v A = if s ∈ A then X c v A else 0 := by
  ext x
  rw [ContinuousLinearMap.mul_apply, (X_spec he v hA x).2 s]
  split_ifs <;> rfl

omit he in
theorem star_num (a : Orb M L) : star (num c a) = num c a := by rw [num, star_add, Electrons.star_occ, Electrons.star_occ]

theorem X_orth (v : Vertex L) {A B : Finset (Slot M)} (hA : A ∈ evens M) (hB : B ∈ evens M) : star (X c v A) * X c v B = if A = B then vacant c v else 0 := by
  by_cases h : A = B
  · subst h
    rw [if_pos rfl]
    ext x
    rw [X, star_mul, star_vacant he, mul_assoc, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
    have := (X_spec he v hA x).1
    rw [X] at this
    rw [this, ← ContinuousLinearMap.mul_apply, vacant_idem he]
  · rw [if_neg h]
    have key : ∀ {A B : Finset (Slot M)}, A ∈ evens M → B ∈ evens M → (∃ s, s ∈ A ∧ s ∉ B) → star (X c v A) * X c v B = 0 := by
      rintro A B hA hB ⟨s, h1, h2⟩
      have e1 := num_X he v hA s
      have e2 := num_X he v hB s
      rw [if_pos h1] at e1
      rw [if_neg h2] at e2
      rw [← e1, star_mul, star_num, mul_assoc, e2, mul_zero]
    by_cases h1 : ∃ s, s ∈ A ∧ s ∉ B
    · exact key hA hB h1
    · have h2 : ∃ s, s ∈ B ∧ s ∉ A := by
        by_contra h3
        push_neg at h1 h3
        exact h (Subset.antisymm h1 h3)
      have := congrArg star (key hB hA h2)
      rwa [star_mul, star_star, star_zero] at this

end

/-! ### Sets with an even number of elements -/

theorem card_one (A : Finset (Slot M)) (s : Slot M) : (#(A ∆ {s}) : ℤ) = #A + if s ∈ A then -1 else 1 := by
  by_cases h : s ∈ A
  · have e : A ∆ {s} = A.erase s := by
      ext t; simp only [mem_symmDiff, mem_singleton, mem_erase]
      by_cases ht : t = s
      · subst ht; simp [h]
      · simp [ht]
    have := card_erase_add_one h
    rw [e, if_pos h]; omega
  · have e : A ∆ {s} = insert s A := by
      ext t; simp only [mem_symmDiff, mem_singleton, mem_insert]
      by_cases ht : t = s
      · subst ht; simp [h]
      · simp [ht]
    have := card_insert_of_notMem h
    rw [e, if_neg h]; omega
theorem card_toggle (A : Finset (Slot M)) (s s' : Slot M) (h : s ≠ s') : (#(A ∆ {s, s'}) : ℤ) = #A + ((if s ∈ A then -1 else 1) + if s' ∈ A then -1 else 1) := by
  have e : ({s, s'} : Finset (Slot M)) = {s} ∆ {s'} := by
    ext t; simp only [mem_symmDiff, mem_insert, mem_singleton]
    by_cases h1 : t = s
    · subst h1; simp [h]
    · simp [h1]
  have h2 : s' ∈ A ∆ {s} ↔ s' ∈ A := by simp only [mem_symmDiff, mem_singleton, h.symm]; tauto
  rw [e, ← symmDiff_assoc, card_one, card_one, if_congr h2 rfl rfl]; ring
theorem toggle_even (A : Finset (Slot M)) (hA : A ∈ evens M) (s s' : Slot M) (h : s ≠ s') : A ∆ {s, s'} ∈ evens M := by
  have h1 := card_toggle A s s' h
  rw [evens, mem_filter] at hA ⊢
  refine ⟨mem_univ _, ?_⟩
  have h2 := hA.2
  rw [Nat.even_iff] at h2 ⊢
  split_ifs at h1 <;> omega
theorem empty_even : ∅ ∈ evens M := by simp [evens]
theorem toggle_mem (A : Finset (Slot M)) (s s' t : Slot M) : t ∈ A ∆ {s, s'} ↔ (t ∈ A ↔ ¬ (t = s ∨ t = s')) := by
  simp only [mem_symmDiff, mem_insert, mem_singleton]; tauto
theorem toggle_toggle (A B : Finset (Slot M)) : (A ∆ B) ∆ B = A := symmDiff_symmDiff_cancel_right B A

end Heat
