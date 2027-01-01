import KagomeGap.Base

/-! **Gluing of two disjoint sets of triangles** (Lemma 3.1 of the paper for the sums `V`): the shared spins are given to one side,
the labels of this side at the shared sites are summed. -/

namespace KagomeGap.Kagome
open Finset

/-- the triangle with the side `s` that points up (`b = true`) or down -/
def nb (s : Site) (b : Bool) : Tri :=
  if b then (if s.d = 2 then ⟨s.x - 1, s.y, true⟩ else ⟨s.x, s.y, true⟩)
  else (if s.d = 0 then ⟨s.x + 1, s.y - 1, false⟩ else ⟨s.x, s.y, false⟩)

/-- the number of `s` among the sides of this triangle -/
def ix (s : Site) (b : Bool) : Fin 3 := if b then ![0, 2, 1] s.d else ![1, 0, 2] s.d

theorem nb_up (s : Site) (b : Bool) : (nb s b).up = b := by
  cases b <;> simp only [nb, if_true, if_false, Bool.false_eq_true] <;> split_ifs <;> rfl

theorem side_iff (t : Tri) (k : Fin 3) (s : Site) : t.side k = s ↔ t = nb s t.up ∧ k = ix s t.up := by
  obtain ⟨x, y, up⟩ := t
  obtain ⟨x', y', d⟩ := s
  cases up <;> fin_cases k <;> fin_cases d <;> simp [Tri.side, nb, ix] <;> omega

theorem nb_side (s : Site) (b : Bool) : (nb s b).side (ix s b) = s :=
  (side_iff _ _ _).2 (by rw [nb_up]; exact ⟨rfl, rfl⟩)

theorem mem_sites' {R : Finset Tri} {s : Site} : s ∈ sites R ↔ nb s true ∈ R ∨ nb s false ∈ R := by
  rw [mem_sites]
  constructor
  · rintro ⟨t, ht, k, hk⟩
    have e := ((side_iff t k s).1 hk).1
    cases hu : t.up <;> rw [hu] at e
    · right; rwa [← e]
    · left; rwa [← e]
  · rintro (h | h)
    · exact ⟨_, h, ix s true, nb_side s true⟩
    · exact ⟨_, h, ix s false, nb_side s false⟩

theorem deg_eq (R : Finset Tri) (s : Site) :
    deg R s = (if nb s true ∈ R then 1 else 0) + if nb s false ∈ R then 1 else 0 := by
  have ne : nb s true ≠ nb s false := fun h => by
    have := congrArg Tri.up h; rw [nb_up, nb_up] at this; cases this
  have h : (R.filter fun t => ∃ k, t.side k = s) = ({nb s true, nb s false} : Finset Tri).filter (· ∈ R) := by
    ext t
    rw [mem_filter, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨ht, k, hk⟩
      have e := ((side_iff t k s).1 hk).1
      refine ⟨?_, ht⟩
      cases hu : t.up <;> rw [hu] at e
      · exact Or.inr e
      · exact Or.inl e
    · rintro ⟨h | h, ht⟩
      · exact ⟨ht, ix s true, by rw [h]; exact nb_side s true⟩
      · exact ⟨ht, ix s false, by rw [h]; exact nb_side s false⟩
  unfold deg
  rw [h, filter_insert, filter_singleton]
  split_ifs <;> simp [ne]

theorem deg_pos {R : Finset Tri} {s : Site} : s ∈ sites R ↔ deg R s ≠ 0 := by
  rw [mem_sites', deg_eq]
  split_ifs <;> simp_all

theorem deg_off {R : Finset Tri} {s : Site} (h : s ∉ sites R) : deg R s = 0 := by
  by_contra q; exact h (deg_pos.2 q)

theorem deg_le (R : Finset Tri) (s : Site) : deg R s ≤ 2 := by
  rw [deg_eq]; split_ifs <;> omega

theorem deg_union {R T : Finset Tri} (h : Disjoint R T) (s : Site) : deg (R ∪ T) s = deg R s + deg T s := by
  have a : nb s true ∈ R → nb s true ∉ T := fun h1 h2 => disjoint_left.1 h h1 h2
  have b : nb s false ∈ R → nb s false ∉ T := fun h1 h2 => disjoint_left.1 h h1 h2
  rw [deg_eq, deg_eq, deg_eq]
  by_cases p : nb s true ∈ R <;> by_cases q : nb s false ∈ R <;> by_cases p' : nb s true ∈ T <;> by_cases q' : nb s false ∈ T <;>
    simp_all

theorem sites_union (R T : Finset Tri) : sites (R ∪ T) = sites R ∪ sites T := by
  ext s; simp only [mem_sites', mem_union]; tauto

/-- the sites that `R` and `T` share -/
def sh (R T : Finset Tri) : Finset Site := sites R ∩ sites T

theorem deg_sh {R T : Finset Tri} (h : Disjoint R T) {s : Site} (hs : s ∈ sh R T) : deg R s = 1 ∧ deg T s = 1 := by
  obtain ⟨h1, h2⟩ := mem_inter.1 hs
  have := deg_le (R ∪ T) s
  rw [deg_union h] at this
  have := deg_pos.1 h1; have := deg_pos.1 h2
  omega

/-- does the choice `o` in a triangle use its side `k` -/
def uses (o : Option (Fin 3)) (k : Fin 3) : ℕ := if ∃ f, o = some f ∧ f ≠ k then 1 else 0

theorem used_sum {R : Finset Tri} (c : Choice R) (s : Site) :
    used c s = ∑ t : ↥R, ∑ k : Fin 3, if t.1.side k = s then uses (c t) k else 0 := by
  rw [used, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => sum_congr rfl fun k _ => ?_
  by_cases h1 : t.1.side k = s <;> simp [uses, h1]

theorem used_off {R : Finset Tri} (c : Choice R) {s : Site} (h : s ∉ sites R) : used c s = 0 := by
  rw [used_sum]
  refine sum_eq_zero fun t _ => sum_eq_zero fun k _ => if_neg fun e => h ?_
  rw [← e]; exact side_mem t.2 k

theorem used_ne {R : Finset Tri} (c : Choice R) {t : ↥R} {f k : Fin 3} (h : c t = some f) (hk : f ≠ k) : used c (t.1.side k) ≠ 0 :=
  card_ne_zero_of_mem (a := (t, k)) (mem_filter.2 ⟨mem_univ _, rfl, f, h, hk⟩)

/-- the factor of one triangle -/
def am (o : Option (Fin 3)) (t : Tri) (σ : Site → Fin 2) : ℤ :=
  match o with
  | none => 1
  | some f => sing (σ (t.side (f + 1))) (σ (t.side (f + 2)))

theorem amp_am {R : Finset Tri} (c : Choice R) (σ : Site → Fin 2) : amp c σ = ∏ t : ↥R, am (c t) t.1 σ := rfl

theorem amp_congr {R : Finset Tri} (c : Choice R) {σ σ' : Site → Fin 2} (h : ∀ s ∈ sites R, used c s ≠ 0 → σ s = σ' s) :
    amp c σ = amp c σ' := by
  rw [amp_am, amp_am]
  refine prod_congr rfl fun t _ => ?_
  rcases e : c t with _ | f
  · rfl
  · have a : f ≠ f + 1 := (by decide : ∀ f : Fin 3, f ≠ f + 1) f
    have b : f ≠ f + 2 := (by decide : ∀ f : Fin 3, f ≠ f + 2) f
    simp only [am]
    rw [h _ (side_mem t.2 _) (used_ne c e a), h _ (side_mem t.2 _) (used_ne c e b)]

section Join
variable {R T : Finset Tri}

def tE (h : Disjoint R T) : ↥R ⊕ ↥T ≃ ↥(R ∪ T) := Equiv.Finset.union R T h

def joinE (h : Disjoint R T) : Choice R × Choice T ≃ Choice (R ∪ T) :=
  (Equiv.sumArrowEquivProdArrow ↥R ↥T (Option (Fin 3))).symm.trans ((tE h).arrowCongr (Equiv.refl _))

theorem joinE_apply (h : Disjoint R T) (c : Choice R × Choice T) (x : ↥R ⊕ ↥T) : joinE h c (tE h x) = Sum.elim c.1 c.2 x := by
  change Sum.elim c.1 c.2 ((tE h).symm (tE h x)) = _
  rw [Equiv.symm_apply_apply]

theorem sum_join (h : Disjoint R T) (c : Choice R × Choice T) (g : Option (Fin 3) → Tri → ℕ) :
    ∑ t : ↥(R ∪ T), g (joinE h c t) t.1 = ∑ t : ↥R, g (c.1 t) t.1 + ∑ t : ↥T, g (c.2 t) t.1 := by
  rw [← (tE h).sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine sum_congr rfl fun t _ => ?_
    rw [joinE_apply]; rfl
  · refine sum_congr rfl fun t _ => ?_
    rw [joinE_apply]; rfl

theorem used_join (h : Disjoint R T) (c : Choice R × Choice T) (s : Site) : used (joinE h c) s = used c.1 s + used c.2 s := by
  rw [used_sum, used_sum, used_sum]
  exact sum_join h c fun o t => ∑ k : Fin 3, if t.side k = s then uses o k else 0

theorem amp_join (h : Disjoint R T) (c : Choice R × Choice T) (σ : Site → Fin 2) : amp (joinE h c) σ = amp c.1 σ * amp c.2 σ := by
  rw [amp_am, amp_am, amp_am, ← (tE h).prod_comp, Fintype.prod_sum_type]
  congr 1
  · refine prod_congr rfl fun t _ => ?_
    rw [joinE_apply]; rfl
  · refine prod_congr rfl fun t _ => ?_
    rw [joinE_apply]; rfl

/-- the label fits the configuration -/
def Ok (R : Finset Tri) (l : Label) (σ : Site → Fin 2) : Prop := ∀ s ∈ legs R, l s = none ∨ l s = some (σ s)
instance (R : Finset Tri) (l : Label) (σ : Site → Fin 2) : Decidable (Ok R l σ) := by unfold Ok; infer_instance

theorem V_sum (R : Finset Tri) (l : Label) (σ : Site → Fin 2) :
    V R l σ = ∑ c : Choice R, if Ok R l σ ∧ Covers c l then amp c σ else 0 := by
  unfold V
  by_cases h : Ok R l σ
  · rw [if_pos (show ∀ s ∈ legs R, l s = none ∨ l s = some (σ s) from h)]
    exact sum_congr rfl fun c _ => by simp [h]
  · rw [if_neg (show ¬∀ s ∈ legs R, l s = none ∨ l s = some (σ s) from h)]
    simp [h]

theorem okcov {R : Finset Tri} (c : Choice R) (l : Label) (σ : Site → Fin 2) : (Ok R l σ ∧ Covers c l) ↔
    ∀ s ∈ sites R, (deg R s = 1 → l s = none ∨ l s = some (σ s)) ∧ used c s = if deg R s = 1 ∧ l s ≠ none then 0 else 1 :=
  ⟨fun h s hs => ⟨fun d => h.1 s (mem_filter.2 ⟨hs, d⟩), h.2 s hs⟩,
    fun h => ⟨fun s hs => (h s (mem_filter.1 hs).1).1 (mem_filter.1 hs).2, fun s hs => (h s hs).2⟩⟩

/-- `m` at the sites `S`, `l` elsewhere -/
def put (S : Finset Site) (l : Label) (m : ↥S → Option (Fin 2)) : Label := fun s => if h : s ∈ S then m ⟨s, h⟩ else l s
/-- the label on the other side: what is used here is not used there -/
def flp {S : Finset Site} (m : ↥S → Option (Fin 2)) : ↥S → Option (Fin 2) := fun s => if m s = none then some 0 else none
def putS (S : Finset Site) (σ : Site → Fin 2) (m : ↥S → Option (Fin 2)) : Site → Fin 2 :=
  fun s => if h : s ∈ S then (m ⟨s, h⟩).getD 0 else σ s

theorem put_in {S : Finset Site} {l : Label} {m : ↥S → Option (Fin 2)} {s : Site} (h : s ∈ S) : put S l m s = m ⟨s, h⟩ := dif_pos h
theorem put_out {S : Finset Site} {l : Label} {m : ↥S → Option (Fin 2)} {s : Site} (h : s ∉ S) : put S l m s = l s := dif_neg h
theorem putS_in {S : Finset Site} {σ : Site → Fin 2} {m : ↥S → Option (Fin 2)} {s : Site} (h : s ∈ S) :
    putS S σ m s = (m ⟨s, h⟩).getD 0 := dif_pos h
theorem putS_out {S : Finset Site} {σ : Site → Fin 2} {m : ↥S → Option (Fin 2)} {s : Site} (h : s ∉ S) : putS S σ m s = σ s := dif_neg h

theorem glue_one (h : Disjoint R T) (l : Label) (σ : Site → Fin 2) (c : Choice R × Choice T) :
    (if Ok (R ∪ T) l σ ∧ Covers (joinE h c) l then amp (joinE h c) σ else 0) =
    ∑ m : ↥(sh R T) → Option (Fin 2), (if Ok T (put _ l m) σ ∧ Covers c.2 (put _ l m) then amp c.2 σ else 0) *
      (if Ok R (put _ l (flp m)) (putS _ σ m) ∧ Covers c.1 (put _ l (flp m)) then amp c.1 (putS _ σ m) else 0) := by
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ↥(sh R T) → Option (Fin 2), ∀ s, m₀ s = if used c.2 s.1 = 0 then some (σ s.1) else none := ⟨_, fun _ => rfl⟩
  have key : (Ok (R ∪ T) l σ ∧ Covers (joinE h c) l) ↔ ((Ok T (put _ l m₀) σ ∧ Covers c.2 (put _ l m₀)) ∧
      (Ok R (put _ l (flp m₀)) (putS _ σ m₀) ∧ Covers c.1 (put _ l (flp m₀)))) := by
    rw [okcov, okcov, okcov]
    constructor
    · intro H
      constructor
      · intro s hs
        have H' := H s (by rw [sites_union]; exact mem_union_right _ hs)
        rw [used_join, deg_union h] at H'
        by_cases hR : s ∈ sites R
        · have hsh : s ∈ sh R T := mem_inter.2 ⟨hR, hs⟩
          obtain ⟨d1, d2⟩ := deg_sh h hsh
          rw [d1, d2] at H'
          have H2 : used c.1 s + used c.2 s = 1 := by simpa using H'.2
          rw [put_in hsh, d2, hm₀]
          by_cases z : used c.2 s = 0
          · simp [z]
          · simp [z]; omega
        · have n : s ∉ sh R T := fun q => hR (mem_inter.1 q).1
          rw [deg_off hR, used_off _ hR, zero_add, zero_add] at H'
          rw [put_out n]; exact H'
      · intro s hs
        have H' := H s (by rw [sites_union]; exact mem_union_left _ hs)
        rw [used_join, deg_union h] at H'
        by_cases hT : s ∈ sites T
        · have hsh : s ∈ sh R T := mem_inter.2 ⟨hs, hT⟩
          obtain ⟨d1, d2⟩ := deg_sh h hsh
          rw [d1, d2] at H'
          have H2 : used c.1 s + used c.2 s = 1 := by simpa using H'.2
          rw [put_in hsh, d1, putS_in hsh]
          by_cases z : used c.2 s = 0
          · simp [flp, hm₀, z]; omega
          · simp [flp, hm₀, z]; omega
        · have n : s ∉ sh R T := fun q => hT (mem_inter.1 q).2
          rw [deg_off hT, used_off _ hT, add_zero, add_zero] at H'
          rw [put_out n, putS_out n]; exact H'
    · rintro ⟨HT, HR⟩ s hs
      rw [used_join, deg_union h]
      by_cases hR : s ∈ sites R <;> by_cases hT : s ∈ sites T
      · have hsh : s ∈ sh R T := mem_inter.2 ⟨hR, hT⟩
        obtain ⟨d1, d2⟩ := deg_sh h hsh
        have a := (HT s hT).2
        have b := (HR s hR).2
        rw [put_in hsh, d2, hm₀] at a
        rw [put_in hsh, d1] at b
        rw [d1, d2]
        refine ⟨fun q => absurd q (by omega), ?_⟩
        rw [if_neg fun q => absurd q.1 (by omega)]
        by_cases z : used c.2 s = 0
        · have : used c.1 s = 1 := by simpa [flp, hm₀, z] using b
          omega
        · have a' : used c.2 s = 1 := by simpa [z] using a
          have : used c.1 s = 0 := by simpa [flp, hm₀, z] using b
          omega
      · have n : s ∉ sh R T := fun q => hT (mem_inter.1 q).2
        have := HR s hR
        rw [put_out n, putS_out n] at this
        rw [deg_off hT, used_off _ hT, add_zero, add_zero]; exact this
      · have n : s ∉ sh R T := fun q => hR (mem_inter.1 q).1
        have := HT s hT
        rw [put_out n] at this
        rw [deg_off hR, used_off _ hR, zero_add, zero_add]; exact this
      · rw [sites_union] at hs
        rcases mem_union.1 hs with q | q
        · exact absurd q hR
        · exact absurd q hT
  rw [Finset.sum_eq_single m₀ ?_ fun q => absurd (mem_univ _) q]
  · by_cases hk : Ok (R ∪ T) l σ ∧ Covers (joinE h c) l
    · rw [if_pos hk, if_pos (key.1 hk).1, if_pos (key.1 hk).2, amp_join, mul_comm]
      congr 1
      refine amp_congr _ fun s hs hu => ?_
      by_cases n : s ∈ sh R T
      · obtain ⟨d1, d2⟩ := deg_sh h n
        have := ((okcov _ _ _).1 hk s (by rw [sites_union]; exact mem_union_left _ hs)).2
        rw [used_join, deg_union h, d1, d2, if_neg fun q => absurd q.1 (by omega)] at this
        have z : used c.2 s = 0 := by omega
        rw [putS_in n, hm₀, if_pos z]; rfl
      · rw [putS_out n]
    · rw [if_neg hk]
      by_cases h1 : Ok T (put _ l m₀) σ ∧ Covers c.2 (put _ l m₀)
      · rw [if_neg fun h2 => hk (key.2 ⟨h1, h2⟩), mul_zero]
      · rw [if_neg h1, zero_mul]
  · intro m _ hm
    by_cases h1 : Ok T (put _ l m) σ ∧ Covers c.2 (put _ l m)
    · refine absurd (funext fun ⟨s, hs⟩ => ?_) hm
      have q := (okcov _ _ _).1 h1 s (mem_inter.1 hs).2
      rw [put_in hs, (deg_sh h hs).2] at q
      rw [hm₀]
      rcases e : m ⟨s, hs⟩ with _ | i
      · rw [e] at q
        have : used c.2 s = 1 := by simpa using q.2
        simp [this]
      · rw [e] at q
        have a : i = σ s := by simpa using q.1
        have b : used c.2 s = 0 := by simpa using q.2
        simp [a, b]
    · rw [if_neg h1, zero_mul]

/-- **Gluing.** -/
theorem glue_V (h : Disjoint R T) (l : Label) (σ : Site → Fin 2) :
    V (R ∪ T) l σ = ∑ m : ↥(sh R T) → Option (Fin 2), V T (put _ l m) σ * V R (put _ l (flp m)) (putS _ σ m) := by
  rw [V_sum, ← (joinE h).sum_comp, sum_congr rfl fun c _ => glue_one h l σ c, sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_prod_type, V_sum, V_sum, sum_mul_sum]
  exact sum_comm
end Join

theorem V_congr {R : Finset Tri} {l l' : Label} (h : ∀ s ∈ legs R, l s = l' s) (σ : Site → Fin 2) : V R l σ = V R l' σ := by
  rw [V_sum, V_sum]
  refine sum_congr rfl fun c _ => if_congr ?_ rfl rfl
  rw [okcov, okcov]
  refine forall₂_congr fun s hs => ?_
  by_cases d : deg R s = 1
  · rw [h s (mem_filter.2 ⟨hs, d⟩)]
  · simp [d]

theorem V_ok {R : Finset Tri} {l : Label} {σ : Site → Fin 2} (h : ¬Ok R l σ) : V R l σ = 0 := by
  rw [V_sum]; exact sum_eq_zero fun c _ => if_neg fun q => h q.1

/-- how many sites of `R` are used inside -/
def cnt (R : Finset Tri) (l : Label) : ℕ := ((sites R).filter fun s => ¬(deg R s = 1 ∧ l s ≠ none)).card
/-- labels of the right parity -/
def Good (R : Finset Tri) (l : Label) : Prop := Even (cnt R l)

theorem V_bad {R : Finset Tri} {l : Label} (h : ¬Good R l) (σ : Site → Fin 2) : V R l σ = 0 := by
  rw [V_sum]
  refine sum_eq_zero fun c _ => if_neg fun q => h ?_
  have e1 : cnt R l = ∑ s ∈ sites R, used c s := by
    rw [cnt, card_filter]
    refine sum_congr rfl fun s hs => ?_
    rw [q.2 s hs]; split_ifs <;> first | rfl | contradiction
  have e2 : ∑ s ∈ sites R, used c s = ∑ t : ↥R, ∑ k : Fin 3, uses (c t) k := by
    rw [sum_congr rfl fun s _ => used_sum c s, sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_ite_eq, if_pos (side_mem t.2 k)]
  have e3 : ∀ o : Option (Fin 3), Even (∑ k : Fin 3, uses o k) := by decide
  rw [Good, e1, e2]
  exact Finset.even_sum _ fun t _ => e3 _
#print axioms glue_V
#print axioms V_bad
end KagomeGap.Kagome
