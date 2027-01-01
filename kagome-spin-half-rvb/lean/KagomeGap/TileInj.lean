import KagomeGap.TileV
import KagomeGap.TileChk1
import KagomeGap.TileChk2
import KagomeGap.TileChk3
import KagomeGap.TileAll1
import KagomeGap.TileAll2
import KagomeGap.Inj

/-! **The tile is injective** (Lemma 3.2 (i) of the paper, 365 labels), and then every parallelogram. -/

namespace KagomeGap.Kagome
open Finset
namespace Tile

/-- the label with the code `c`, the configuration with the code `n` -/
def lbS (c : ℕ) : Label := fun s => match (List.range 6).find? fun k => es k = s with
  | some k => lbU c k
  | none => none
def cfS (n : ℕ) : Site → Fin 2 := fun s => match (List.range 6).find? fun k => rs k = s with
  | some k => bt n k
  | none => match (List.range 6).find? fun k => es k = s with
    | some k => bt n (6 + k)
    | none => 0

theorem legsT : legs T = univ.image fun k : Fin 6 => es k.val := by decide +kernel
theorem lbS_at (c : ℕ) (k : Fin 6) : lbS c (es k.val) = lbU c k.val := by fin_cases k <;> rfl
theorem cfS_r (n : ℕ) (k : Fin 6) : cfS n (rs k.val) = bt n k.val := by fin_cases k <;> rfl
theorem cfS_e (n : ℕ) (k : Fin 6) : cfS n (es k.val) = bt n (6 + k.val) := by fin_cases k <;> rfl

theorem lbU_none (c k : ℕ) : (lbU c k).isNone = tb c (6 + k) := by
  unfold lbU; cases tb c (6 + k) <;> rfl

theorem mt_all (n c : ℕ) : mt n c = true ↔ ∀ k : Fin 6, m1 n c k.val = true := by
  have e : ∀ a b c d e f : Bool, (bif a then bif b then bif c then bif d then bif e then f else false else false else false else false
      else false) = true ↔ a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true ∧ f = true := by decide
  unfold mt
  rw [e]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  · intro H; exact ⟨H 0, H 1, H 2, H 3, H 4, H 5⟩

theorem mt_iff (n c : ℕ) : Ok T (lbS c) (cfS n) ↔ mt n c = true := by
  have e : ∀ k : ℕ, (lbU c k = none ∨ lbU c k = some (bt n (6 + k))) ↔ m1 n c k = true := by
    intro k
    unfold lbU bt m1
    cases tb c (6 + k) <;> cases tb c k <;> cases tb n (6 + k) <;> decide
  rw [mt_all]
  unfold Ok
  rw [legsT]
  constructor
  · intro H k
    have := H _ (mem_image_of_mem _ (mem_univ k))
    rw [lbS_at, cfS_e] at this
    exact (e k.val).1 this
  · intro H s hs
    obtain ⟨k, _, rfl⟩ := mem_image.1 hs
    rw [lbS_at, cfS_e]
    exact (e k.val).2 (H k)

theorem good_lbS {c : ℕ} (h : c ∈ labs) : Good T (lbS c) := by
  by_contra q
  have h1 := List.all_eq_true.1 labs_even c h
  have o : ∀ n0 n1 n2 n3 n4 n5, evN n0 n1 n2 n3 n4 n5 = true → Even (∑ i, rhs n0 n1 n2 n3 n4 n5 i) := by decide +kernel
  refine q ?_
  have : cnt T (lbS c) = ∑ i, rhs (tb c 6) (tb c 7) (tb c 8) (tb c 9) (tb c 10) (tb c 11) i := by
    rw [cnt, card_filter, sT, sum_image fun i _ j _ h => sl_inj i j h]
    refine sum_congr rfl fun i _ => ?_
    have w := want (lbS c) i
    have a : ∀ k : Fin 6, (lbS c (es k.val)).isNone = tb c (6 + k.val) := fun k => by rw [lbS_at, lbU_none]
    have a0 : (lbS c (sl 6)).isNone = tb c 6 := a 0
    have a1 : (lbS c (sl 7)).isNone = tb c 7 := a 1
    have a2 : (lbS c (sl 8)).isNone = tb c 8 := a 2
    have a3 : (lbS c (sl 9)).isNone = tb c 9 := a 3
    have a4 : (lbS c (sl 10)).isNone = tb c 10 := a 4
    have a5 : (lbS c (sl 11)).isNone = tb c 11 := a 5
    rw [a0, a1, a2, a3, a4, a5] at w
    rw [← w]; split_ifs <;> first | rfl | contradiction
  rw [Good, this]
  exact o _ _ _ _ _ _ h1

theorem wF_congr {n n' : ℕ → Bool} {x x' y y' : ℕ → Fin 2} (hn : ∀ k < 6, n k = n' k) (hx : ∀ k < 6, x k = x' k) (hy : ∀ k < 6, y k = y' k)
    (a : Bool) : wF n x y a = wF n' x' y' a := by
  simp only [wF, hn 0 (by norm_num), hn 1 (by norm_num), hn 2 (by norm_num), hn 3 (by norm_num), hn 4 (by norm_num), hn 5 (by norm_num),
    hx 0 (by norm_num), hx 1 (by norm_num), hx 2 (by norm_num), hx 3 (by norm_num), hx 4 (by norm_num), hx 5 (by norm_num),
    hy 0 (by norm_num), hy 1 (by norm_num), hy 2 (by norm_num), hy 3 (by norm_num), hy 4 (by norm_num), hy 5 (by norm_num)]

/-- the definition of `V` and the fast function of the certificate agree -/
theorem V_code {c : ℕ} (h : c ∈ labs) (n : ℕ) : V T (lbS c) (cfS n) = if mt n c then val n c else 0 := by
  rw [tile_V _ (good_lbS h)]
  refine if_congr (mt_iff n c) ?_ rfl
  have a1 : ∀ k < 6, nn (lbS c) k = tb c (6 + k) := fun k hk => by
    rw [nn, lbS_at c ⟨k, hk⟩, lbU_none]
  have a2 : ∀ k < 6, cfS n (rs k) = bt n k := fun k hk => cfS_r n ⟨k, hk⟩
  have a3 : ∀ k < 6, cfS n (es k) = bt n (6 + k) := fun k hk => cfS_e n ⟨k, hk⟩
  rw [val, wF_congr a1 a2 a3, wF_congr a1 a2 a3]

/-- a functional of the certificate -/
noncomputable def fl : List (ℕ × ℤ) → Fn →ₗ[ℂ] ℂ
  | [] => 0
  | p :: f => (p.2 : ℂ) • LinearMap.proj (cfS p.1) + fl f

theorem fl_ev {c : ℕ} (h : c ∈ labs) : ∀ f, fl f (Vc T (lbS c)) = (ev f c : ℂ)
  | [] => by simp [fl, ev]
  | p :: f => by
    have e : ev (p :: f) c = bif mt p.1 c then p.2 * val p.1 c + ev f c else ev f c := rfl
    rw [fl, LinearMap.add_apply, LinearMap.smul_apply, fl_ev h f, e, LinearMap.proj_apply, Vc, V_code h]
    cases mt p.1 c <;> simp

theorem isZ_iff (x : ℤ) : isZ x = true ↔ x = 0 := by
  rcases x with (_ | n) | n
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by cases h⟩
  · exact ⟨fun h => absurd h Bool.false_ne_true, fun h => by cases h⟩

theorem all0_zero (f : List (ℕ × ℤ)) : ∀ cs, all0 f cs = true → ∀ c ∈ cs, ev f c = 0
  | [], _, _, h => absurd h List.not_mem_nil
  | c :: cs, h, c', hc' => by
    rw [all0] at h
    cases z : isZ (ev f c) with
    | false => rw [z] at h; exact absurd h Bool.false_ne_true
    | true =>
      rw [z] at h
      rcases List.mem_cons.1 hc' with rfl | q
      · exact (isZ_iff _).1 z
      · exact all0_zero f cs h c' q

/-- a dual system for the labels of a list -/
def Dual (ls : List ℕ) : Prop := ∀ c₀ ∈ ls, ∃ φ : Fn →ₗ[ℂ] ℂ, ∀ c ∈ ls, φ (Vc T (lbS c)) = if c = c₀ then 1 else 0

theorem dual_step {l : ℕ} {ls : List ℕ} (f : List (ℕ × ℤ)) (hl : ∀ c ∈ l :: ls, c ∈ labs) (h1 : ev f l ≠ 0)
    (n2 : ∀ c ∈ ls, ev f c = 0) (D : Dual ls) : Dual (l :: ls) := by
  have n1 : ((ev f l : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h1
  have f1 := fl_ev (hl l List.mem_cons_self) f
  have f2 : ∀ c ∈ ls, fl f (Vc T (lbS c)) = 0 := fun c hc => by rw [fl_ev (hl c (List.mem_cons_of_mem _ hc)), n2 c hc]; simp
  have ne : ∀ c ∈ ls, c ≠ l := fun c hc e => h1 (by rw [← e, n2 c hc])
  intro c₀ h₀
  rcases List.mem_cons.1 h₀ with rfl | h₂
  · refine ⟨((ev f c₀ : ℂ))⁻¹ • fl f, fun c hc => ?_⟩
    rw [LinearMap.smul_apply, smul_eq_mul]
    rcases List.mem_cons.1 hc with rfl | hc
    · rw [f1, if_pos rfl, inv_mul_cancel₀ n1]
    · rw [f2 c hc, if_neg (ne c hc), mul_zero]
  · obtain ⟨φ, hφ⟩ := D c₀ h₂
    refine ⟨φ - (φ (Vc T (lbS l)) * ((ev f l : ℂ))⁻¹) • fl f, fun c hc => ?_⟩
    rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rcases List.mem_cons.1 hc with rfl | hc
    · rw [f1, mul_assoc, inv_mul_cancel₀ n1, mul_one, sub_self, if_neg (ne c₀ h₂).symm]
    · rw [f2 c hc, mul_zero, sub_zero, hφ c hc]

theorem dual_chk : ∀ (k : ℕ) (ls : List ℕ) (fs : List (List (ℕ × ℤ))), chkN k ls fs = true → (∀ c ∈ ls, c ∈ labs) →
    Dual (ls.drop k) → Dual ls
  | 0, _, _, _, _, D => by rwa [List.drop_zero] at D
  | _ + 1, [], _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | _ + 1, _ :: _, [], h, _, _ => absurd h Bool.false_ne_true
  | k + 1, l :: ls, f :: fs, h, hl, D => by
    rw [chkN] at h
    cases z : isZ (ev f l) with
    | true => rw [z] at h; exact absurd h Bool.false_ne_true
    | false =>
      rw [z] at h
      cases a : all0 f ls with
      | false => rw [a] at h; exact absurd h Bool.false_ne_true
      | true =>
        rw [a] at h
        refine dual_step f hl (fun e => ?_) (all0_zero f ls a) (dual_chk k ls fs h (fun c hc => hl c (List.mem_cons_of_mem _ hc)) D)
        rw [(isZ_iff _).2 e] at z; exact absurd z.symm Bool.false_ne_true

theorem piece (a k : ℕ) (h : chkN k (labs.drop a) (funs.drop a) = true) (D : Dual (labs.drop (a + k))) : Dual (labs.drop a) :=
  dual_chk k _ _ h (fun _ hc => List.mem_of_mem_drop hc) (by
    have e : (labs.drop a).drop k = labs.drop (a + k) := by rw [List.drop_drop]
    rwa [e])

/-- **the 365 vectors have a dual system** -/
theorem dual_labs : Dual labs := by
  have e : Dual (labs.drop (300 + 65)) := by
    rw [List.drop_eq_nil_of_le labs_length.le]
    exact fun _ h => absurd h List.not_mem_nil
  have := piece 0 20 chk0 (piece 20 20 chk1 (piece 40 20 chk2 (piece 60 25 chk3 (piece 85 25 chk4 (piece 110 30 chk5
    (piece 140 40 chk6 (piece 180 60 chk7 (piece 240 60 chk8 (piece 300 65 chk9 e)))))))))
  rwa [List.drop_zero] at this

theorem opt3 {P : Option (Fin 2) → Prop} (h0 : P none) (h1 : P (some 0)) (h2 : P (some 1)) : ∀ u, P u
  | none => h0
  | some ⟨0, _⟩ => h1
  | some ⟨1, _⟩ => h2
  | some ⟨_ + 2, h⟩ => absurd h (by omega)

theorem memb_mem {c : ℕ} : ∀ {xs : List ℕ}, memb c xs = true → c ∈ xs
  | [], h => absurd h Bool.false_ne_true
  | x :: xs, h => by
    rw [memb] at h
    cases z : Nat.beq x c with
    | true => rw [Nat.eq_of_beq_eq_true z]; exact List.mem_cons_self
    | false => rw [z] at h; exact List.mem_cons_of_mem _ (memb_mem h)

theorem labs_all (u0 u1 u2 u3 u4 u5 : Option (Fin 2)) (he : evN u0.isNone u1.isNone u2.isNone u3.isNone u4.isNone u5.isNone = true) :
    memb (cd6 u0 u1 u2 u3 u4 u5) labs = true ∧ lbU (cd6 u0 u1 u2 u3 u4 u5) 0 = u0 ∧ lbU (cd6 u0 u1 u2 u3 u4 u5) 1 = u1 ∧
    lbU (cd6 u0 u1 u2 u3 u4 u5) 2 = u2 ∧ lbU (cd6 u0 u1 u2 u3 u4 u5) 3 = u3 ∧ lbU (cd6 u0 u1 u2 u3 u4 u5) 4 = u4 ∧
    lbU (cd6 u0 u1 u2 u3 u4 u5) 5 = u5 := by
  have g2 : ∀ u0 u1, good2 u0 u1 = true := opt3 (P := fun u0 => ∀ u1, good2 u0 u1 = true)
    (opt3 (P := fun u1 => good2 none u1 = true) cplt0 cplt1 cplt2)
    (opt3 (P := fun u1 => good2 (some 0) u1 = true) cplt3 cplt4 cplt5)
    (opt3 (P := fun u1 => good2 (some 1) u1 = true) cplt6 cplt7 cplt8)
  have m : ∀ u, u ∈ ops := by decide
  have g := g2 u0 u1
  unfold good2 at g
  have g := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 g u2 (m _)) u3 (m _)) u4 (m _)) u5 (m _)
  unfold good6 at g
  rw [he] at g
  simpa only [cond_true, Bool.and_eq_true, decide_eq_true_eq] using g

def cdL (l : Label) : ℕ := cd6 (l (es 0)) (l (es 1)) (l (es 2)) (l (es 3)) (l (es 4)) (l (es 5))

theorem cdL_spec {l : Label} (g : Good T l) : cdL l ∈ labs ∧ ∀ s ∈ legs T, l s = lbS (cdL l) s := by
  obtain ⟨h, h0, h1, h2, h3, h4, h5⟩ := labs_all _ _ _ _ _ _ (good_ev g)
  refine ⟨memb_mem h, fun s hs => ?_⟩
  rw [legsT] at hs
  obtain ⟨k, _, rfl⟩ := mem_image.1 hs
  rw [lbS_at]
  fin_cases k
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm
  · exact h3.symm
  · exact h4.symm
  · exact h5.symm

/-- **The tile is injective on the 365 labels of the right parity.** -/
theorem inj_tile : Inj (para 1 1) := by
  intro l₀ g
  obtain ⟨m0, a0⟩ := cdL_spec g
  obtain ⟨φ, hφ⟩ := dual_labs _ m0
  refine ⟨φ, fun l => ?_⟩
  by_cases gl : Good T l
  · obtain ⟨m1, a1⟩ := cdL_spec gl
    have e : Vc T l = Vc T (lbS (cdL l)) := by
      funext σ; exact congrArg (Int.cast : ℤ → ℂ) (V_congr a1 σ)
    rw [e, hφ _ m1]
    refine if_congr ⟨fun q s hs => ?_, fun q => ?_⟩ rfl rfl
    · rw [a1 s hs, a0 s hs, q]
    · have p : ∀ k : Fin 6, l (es k.val) = l₀ (es k.val) := fun k => q _ (by rw [legsT]; exact mem_image_of_mem _ (mem_univ k))
      have p0 := p 0
      have p1 := p 1
      have p2 := p 2
      have p3 := p 3
      have p4 := p 4
      have p5 := p 5
      unfold cdL
      exact congr (congr (congr (congr (congr (congrArg cd6 p0) p1) p2) p3) p4) p5
  · have e : Vc T l = 0 := by
      funext σ; exact (congrArg (Int.cast : ℤ → ℂ) (V_bad gl σ)).trans Int.cast_zero
    rw [e, map_zero, if_neg (show ¬Agree (para 1 1) l l₀ from fun q => gl ((good_congr q).2 g))]
end Tile

/-! ### translation, parallelograms -/

theorem good_shift (z : ℤ × ℤ) (F : Finset Tri) (l : Label) : Good (shift z F) l ↔ Good F (l ∘ mvS z) := by
  have e : ((sites (shift z F)).filter fun s => ¬(deg (shift z F) s = 1 ∧ l s ≠ none)) =
      ((sites F).filter fun s => ¬(deg F s = 1 ∧ (l ∘ mvS z) s ≠ none)).image (mvS z) := by
    ext s
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨r, hr, rfl⟩ := site_of_shift h1
      rw [deg_shift] at h2
      exact ⟨r, mem_filter.2 ⟨hr, h2⟩, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨h1, h2⟩ := mem_filter.1 hr
      rw [deg_shift]
      exact ⟨site_shift.2 h1, h2⟩
  rw [Good, Good, cnt, cnt, e, card_image_of_injective _ (mvS_inj z)]

theorem mem_legs_shift {z : ℤ × ℤ} {F : Finset Tri} {s : Site} : mvS z s ∈ legs (shift z F) ↔ s ∈ legs F := by
  rw [legs, legs, mem_filter, mem_filter, site_shift, deg_shift]

theorem inj_shift (z : ℤ × ℤ) {F : Finset Tri} (h : Inj F) : Inj (shift z F) := by
  intro l₀ g
  obtain ⟨φ, hφ⟩ := h (l₀ ∘ mvS z) ((good_shift z F l₀).1 g)
  refine ⟨φ.comp (LinearMap.funLeft ℂ ℂ fun σ => σ ∘ mvS (-z)), fun l => ?_⟩
  have e : LinearMap.funLeft ℂ ℂ (fun σ : Site → Fin 2 => σ ∘ mvS (-z)) (Vc (shift z F) l) = Vc F (l ∘ mvS z) := by
    funext σ
    change (V (shift z F) l (σ ∘ mvS (-z)) : ℂ) = V F (l ∘ mvS z) σ
    rw [V_shift]
    have : (σ ∘ mvS (-z)) ∘ mvS z = σ := by funext s; simp [mvS]
    rw [this]
  rw [LinearMap.comp_apply, e, hφ]
  refine if_congr ⟨fun H s hs => ?_, fun H s hs => H _ (mem_legs_shift.2 hs)⟩ rfl rfl
  obtain ⟨r, _, rfl⟩ := site_of_shift (mem_filter.1 hs).1
  exact H r (mem_legs_shift.1 hs)

/-- the tiles in the columns `i .. i+a-1` and the rows `j .. j+b-1` -/
def box (i a j b : ℕ) : Finset Tri := shift ((i : ℤ) - j, i + 2 * j) (para a b)

theorem mem_box {i a j b : ℕ} {t : Tri} : t ∈ box i a j b ↔ (i ≤ col t ∧ col t < i + a) ∧ j ≤ row t ∧ row t < j + b := by
  rw [box, mem_shift']
  constructor
  · rintro ⟨u, hu, rfl⟩
    have := (mem_para a b u).1 hu
    rw [col_mv, row_mv]; omega
  · intro h
    have e : mv ((i : ℤ) - j, i + 2 * j) (mv (-((i : ℤ) - j, (i : ℤ) + 2 * j)) t) = t := by
      obtain ⟨x, y, u⟩ := t
      simp only [mv, Prod.fst_neg, Prod.snd_neg, Tri.mk.injEq, and_true]
      constructor <;> ring
    refine ⟨_, ?_, e⟩
    have h1 := col_mv i j (mv (-((i : ℤ) - j, (i : ℤ) + 2 * j)) t)
    have h2 := row_mv i j (mv (-((i : ℤ) - j, (i : ℤ) + 2 * j)) t)
    rw [e] at h1 h2
    rw [mem_para]; omega

theorem box_para (a b : ℕ) : box 0 a 0 b = para a b := by
  ext t; rw [mem_box, mem_para]; push_cast; omega

theorem box_cols {i a a' j b : ℕ} : box i (a + a') j b = box i a j b ∪ box (i + a) a' j b := by
  ext t; rw [mem_union, mem_box, mem_box, mem_box]; push_cast; omega
theorem box_rows {i a j b b' : ℕ} : box i a j (b + b') = box i a j b ∪ box i a (j + b) b' := by
  ext t; rw [mem_union, mem_box, mem_box, mem_box]; push_cast; omega
theorem box_cols_dis {i a a' j b : ℕ} : Disjoint (box i a j b) (box (i + a) a' j b) :=
  disjoint_left.2 fun t h h' => by rw [mem_box] at h h'; push_cast at h'; omega
theorem box_rows_dis {i a j b b' : ℕ} : Disjoint (box i a j b) (box i a (j + b) b') :=
  disjoint_left.2 fun t h h' => by rw [mem_box] at h h'; push_cast at h'; omega

/-- the site between the tiles `(m, n)`, `(m + 1, n)` and the one between `(m, n)`, `(m, n + 1)` -/
theorem sh_cols {i a a' j b : ℕ} (ha : 1 ≤ a) (ha' : 1 ≤ a') (hb : 1 ≤ b) : ∃ s, s ∈ sh (box i a j b) (box (i + a) a' j b) := by
  refine ⟨(⟨(i : ℤ) + a - 1 - j, i + a - 1 + 2 * j, true⟩ : Tri).side 1, mem_inter.2 ⟨side_mem ?_ 1, ?_⟩⟩
  · rw [mem_box]; simp only [col, row, if_true]; omega
  · have : (⟨(i : ℤ) + a - 1 - j, i + a - 1 + 2 * j, true⟩ : Tri).side 1 = (⟨(i : ℤ) + a - 1 - j + 1, i + a - 1 + 2 * j, false⟩ : Tri).side 2 := by
      simp [Tri.side]
    rw [this]
    refine side_mem ?_ 2
    rw [mem_box]; simp only [col, row, Bool.false_eq_true, if_false]; push_cast; omega
theorem sh_rows {i a j b b' : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hb' : 1 ≤ b') : ∃ s, s ∈ sh (box i a j b) (box i a (j + b) b') := by
  refine ⟨(⟨(i : ℤ) - (j + b - 1), i + 2 * (j + b - 1), false⟩ : Tri).side 1, mem_inter.2 ⟨side_mem ?_ 1, ?_⟩⟩
  · rw [mem_box]; simp only [col, row, Bool.false_eq_true, if_false]; omega
  · have : (⟨(i : ℤ) - (j + b - 1), i + 2 * (j + b - 1), false⟩ : Tri).side 1 =
        (⟨(i : ℤ) - (j + b - 1) - 1, i + 2 * (j + b - 1) + 1, true⟩ : Tri).side 0 := by simp [Tri.side]
    rw [this]
    refine side_mem ?_ 0
    rw [mem_box]; simp only [col, row, if_true]; push_cast; omega

/-- **Every parallelogram is injective** (Lemma 3.3 (i) of the paper for parallelograms). -/
theorem inj_box {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (i j : ℕ) : Inj (box i a j b) := by
  have row1 : ∀ a, 1 ≤ a → ∀ i j, Inj (box i a j 1) := by
    intro a ha
    induction a, ha using Nat.le_induction with
    | base => exact fun i j => inj_shift _ Tile.inj_tile
    | succ a ha ih =>
      intro i j
      obtain ⟨s, hs⟩ := sh_cols (i := i) (j := j) ha le_rfl (le_refl 1)
      rw [box_cols]; exact inj_glue box_cols_dis (ih i j) (inj_shift _ Tile.inj_tile) hs
  revert i j
  induction b, hb using Nat.le_induction with
  | base => exact row1 a ha
  | succ b hb ih =>
    intro i j
    obtain ⟨s, hs⟩ := sh_rows (i := i) (j := j) ha hb (le_refl 1)
    rw [box_rows]; exact inj_glue box_rows_dis (ih i j) (row1 a ha i (j + b)) hs

/-- if a combination of the vectors
`V |l>`, `l` of the right parity, is zero, then all coefficients are zero. -/
theorem V_inj {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (x : (↥(legs (para a b)) → Option (Fin 2)) → ℂ)
    (hx : ∀ l, ¬Good (para a b) (put (legs (para a b)) (fun _ => none) l) → x l = 0)
    (h : ∀ σ, ∑ l, x l * (V (para a b) (put _ (fun _ => none) l) σ : ℂ) = 0) : x = 0 := by
  have I : Inj (para a b) := by rw [← box_para]; exact inj_box ha hb 0 0
  funext l
  by_cases g : Good (para a b) (put (legs (para a b)) (fun _ => none) l)
  · refine I.sum (univ.filter fun l => Good (para a b) (put (legs (para a b)) (fun _ => none) l)) (fun l => put _ (fun _ => none) l)
      (fun i hi => (mem_filter.1 hi).2) (fun i _ j _ e => funext fun s => ?_) x (fun σ => ?_) l (mem_filter.2 ⟨mem_univ _, g⟩)
    · have := e s.1 s.2; rwa [put_in s.2, put_in s.2] at this
    · rw [← h σ]
      exact sum_subset (filter_subset _ _) fun l _ q => by
        rw [hx l fun g => q (mem_filter.2 ⟨mem_univ _, g⟩), zero_mul]
  · exact hx l g

#print axioms V_inj
end KagomeGap.Kagome
