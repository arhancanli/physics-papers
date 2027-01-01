import KagomeGap.LocGlue

/-! **Locality, Lemma 3.1 of the paper**: for disjoint sets of triangles `C`, `T`, any cut steps `M₀` and any further cut steps `N` inside `T`,
`Z_x(M₀ ∪ N) = ∑ w_k · ρ_T^(M₀ ∪ N)(y_k, y_k)` with `w_k ≥ 0` and vectors `y_k` that do not depend on `N`. `T` need not be a union of tiles. -/

namespace KagomeGap.Kagome
open Finset

abbrev Ends (R : Finset Tri) := ↥(sites R) × Bool
/-- all labels of the legs, both parities -/
abbrev All (T : Finset Tri) := ↥(legs T) → Option (Fin 2)
def ex {T : Finset Tri} (μ : All T) : Label := put (legs T) (fun _ => none) μ
/-- the end `(s, b)` is read by `T`: an open step of `T` with both names, of a cut step only the end at `T` -/
def ow (M : Finset Site) (T : Finset Tri) (s : Site) (b : Bool) : Prop := s ∈ sites T ∧ (s ∈ M → nb s b ∈ T)
instance (M : Finset Site) (T : Finset Tri) (s : Site) (b : Bool) : Decidable (ow M T s b) := by unfold ow; infer_instance
/-- write `a` over `c` at the ends of `T` -/
def ov {X : Type*} (d : X) (M : Finset Site) (T B : Finset Tri) (a : Ends T → X) (c : Ends B → X) : Ends B → X := fun e =>
  if ow M T e.1.1 e.2 then eL d a e.1.1 e.2 else c e
noncomputable def wT (r : ℝ) (T : Finset Tri) (M : Finset Site) (q : Ends T → Bool) : ℝ := ∏ e : Ends T, if ow M T e.1.1 e.2 then (if q e then 1 else r) else 1
noncomputable def wO (r : ℝ) (B T : Finset Tri) (M : Finset Site) (c : Ends B → Bool) : ℝ := ∏ e : Ends B, if ow M T e.1.1 e.2 then 1 else (if c e then 1 else r)
/-- **the form `ρ_T^M` on all labels of `T`** (labels at cut legs are not used: `ex μ` is `none` there when `v μ ≠ 0`). Every dummy end gives one constant factor. -/
noncomputable def ZT (r : ℝ) (T : Finset Tri) (M : Finset Site) (v : All T → ℂ) : ℝ := ∑ q : Ends T → Bool, ∑ σ : Ends T → Fin 2,
  if Tied M q σ then wT r T M q * ‖∑ μ, v μ * (VM T M (ex μ) (qT T (eL true q)) (eL 0 σ) : ℂ)‖ ^ 2 else 0
/-- `Z` for any family of labels -/
noncomputable def Zg {ι : Type*} [Fintype ι] (r : ℝ) (R : Finset Tri) (M : Finset Site) (L : ι → Label) (x : ι → ℂ) : ℝ :=
  ∑ q : Ends R → Bool, ∑ σ : Ends R → Fin 2, if Tied M q σ then wgt r q * ‖∑ i, x i * (VM R M (L i) (eL true q) (eL 0 σ) : ℂ)‖ ^ 2 else 0
theorem Z_Zg (r : ℝ) (R : Finset Tri) (M : Finset Site) (x : Lab R → ℂ) : Z r R M x = Zg r R M (fun l : Lab R => l.ext) x := rfl

theorem eL_in {R : Finset Tri} {X : Type*} (d : X) (a : Ends R → X) {s : Site} (h : s ∈ sites R) (b : Bool) : eL d a s b = a (⟨s, h⟩, b) := dif_pos h

section
variable {C T B : Finset Tri} {M M₀ N : Finset Site} {X : Type*} {d : X}

theorem ov_in {a : Ends T → X} {c : Ends B → X} {e : Ends B} (o : ow M T e.1.1 e.2) : ov d M T B a c e = a (⟨e.1.1, o.1⟩, e.2) := by
  unfold ov; rw [if_pos o, eL_in]
theorem ov_out {a : Ends T → X} {c : Ends B → X} {e : Ends B} (o : ¬ow M T e.1.1 e.2) : ov d M T B a c e = c e := if_neg o

/-- the mean over `T` of a function of the overwritten configuration -/
theorem avg [Fintype X] (d : X) (M : Finset Site) (hT : T ⊆ B) (f : (Ends B → X) → ℝ) :
    ∑ c, ∑ a, f (ov d M T B a c) = (Fintype.card (Ends T → X) : ℝ) * ∑ c, f c := by
  let g : (Ends B → X) × (Ends T → X) → (Ends B → X) × (Ends T → X) :=
    fun p => (ov d M T B p.2 p.1, fun e => if ow M T e.1.1 e.2 then p.1 (⟨e.1.1, sites_mono hT e.1.2⟩, e.2) else p.2 e)
  have inv : Function.Involutive g := fun p => by
    refine Prod.ext (funext fun e => ?_) (funext fun e => ?_)
    · by_cases h : ow M T e.1.1 e.2
      · change ov d M T B (g p).2 (g p).1 e = p.1 e
        rw [ov_in h]; exact if_pos h
      · change ov d M T B (g p).2 (g p).1 e = p.1 e
        rw [ov_out h]; exact ov_out h
    · by_cases h : ow M T e.1.1 e.2
      · change (if ow M T e.1.1 e.2 then (g p).1 (⟨e.1.1, sites_mono hT e.1.2⟩, e.2) else (g p).2 e) = p.2 e
        rw [if_pos h]; exact ov_in (e := (⟨e.1.1, sites_mono hT e.1.2⟩, e.2)) h
      · change (if ow M T e.1.1 e.2 then (g p).1 (⟨e.1.1, sites_mono hT e.1.2⟩, e.2) else (g p).2 e) = p.2 e
        rw [if_neg h]; exact if_neg h
  have e4 : ∑ p, f (g p).1 = ∑ p : (Ends B → X) × (Ends T → X), f p.1 := Equiv.sum_comp inv.toPerm fun p => f p.1
  have e5 : ∑ c, ∑ a, f (ov d M T B a c) = ∑ p : (Ends B → X) × (Ends T → X), f (g p).1 := by rw [Fintype.sum_prod_type]
  rw [e5, e4, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum]

theorem wgt_ov (r : ℝ) (hT : T ⊆ B) (a : Ends T → Bool) (c : Ends B → Bool) : wgt r (ov true M T B a c) = wT r T M a * wO r B T M c := by
  have e1 : wgt r (ov true M T B a c) = (∏ e : Ends B, if ow M T e.1.1 e.2 then (if eL true a e.1.1 e.2 then 1 else r) else 1) * wO r B T M c := by
    unfold wgt wO; rw [← prod_mul_distrib]
    refine prod_congr rfl fun e _ => ?_
    unfold ov
    by_cases o : ow M T e.1.1 e.2
    · rw [if_pos o, if_pos o, if_pos o, mul_one]
    · rw [if_neg o, if_neg o, if_neg o, one_mul]
  rw [e1]; congr 1
  obtain ⟨G, hG⟩ : ∃ G : Site → ℝ, ∀ s, G s = ∏ b : Bool, if ow M T s b then (if eL true a s b then 1 else r) else 1 := ⟨_, fun _ => rfl⟩
  have a1 : (∏ e : Ends B, if ow M T e.1.1 e.2 then (if eL true a e.1.1 e.2 then 1 else r) else 1) = ∏ s ∈ sites B, G s := by
    rw [Fintype.prod_prod_type, ← prod_coe_sort (sites B) G]
    exact prod_congr rfl fun s _ => (hG s.1).symm
  have a2 : wT r T M a = ∏ s ∈ sites T, G s := by
    unfold wT; rw [Fintype.prod_prod_type, ← prod_coe_sort (sites T) G]
    refine prod_congr rfl fun s _ => ?_
    rw [hG]; exact prod_congr rfl fun b _ => by rw [eL_in true a s.2]
  rw [a1, a2]
  refine (prod_subset (sites_mono hT) fun s _ n => ?_).symm
  rw [hG]; exact prod_eq_one fun b _ => if_neg fun o => n o.1

theorem tied_ov (hT : T ⊆ B) {a : Ends T → Bool} {a' : Ends T → Fin 2} {c : Ends B → Bool} {c' : Ends B → Fin 2} :
    Tied M (ov true M T B a c) (ov 0 M T B a' c') ↔ Tied M a a' ∧
      ∀ s : ↥(sites B), s.1 ∉ sites T → s.1 ∉ M → (∀ b, c (s, b) = true) ∧ c' (s, true) = c' (s, false) := by
  constructor
  · intro H
    refine ⟨fun s hs => ?_, fun s hT' hs => ?_⟩
    · have o : ∀ b, ow M T s.1 b := fun b => ⟨s.2, fun k => absurd k hs⟩
      have := H ⟨s.1, sites_mono hT s.2⟩ hs
      refine ⟨fun b => (ov_in (e := (⟨s.1, sites_mono hT s.2⟩, b)) (o b)).symm.trans (this.1 b), ?_⟩
      exact (ov_in (e := (⟨s.1, sites_mono hT s.2⟩, true)) (o true)).symm.trans (this.2.trans (ov_in (e := (⟨s.1, sites_mono hT s.2⟩, false)) (o false)))
    · have o : ∀ b, ¬ow M T s.1 b := fun b k => hT' k.1
      have := H s hs
      exact ⟨fun b => (ov_out (e := (s, b)) (o b)).symm.trans (this.1 b),
        (ov_out (e := (s, true)) (o true)).symm.trans (this.2.trans (ov_out (e := (s, false)) (o false)))⟩
  · rintro ⟨H1, H2⟩ s hs
    by_cases hT' : s.1 ∈ sites T
    · have o : ∀ b, ow M T s.1 b := fun b => ⟨hT', fun k => absurd k hs⟩
      have := H1 ⟨s.1, hT'⟩ hs
      exact ⟨fun b => (ov_in (e := (s, b)) (o b)).trans (this.1 b), (ov_in (e := (s, true)) (o true)).trans (this.2.trans (ov_in (e := (s, false)) (o false)).symm)⟩
    · have o : ∀ b, ¬ow M T s.1 b := fun b k => hT' k.1
      have := H2 s hT' hs
      exact ⟨fun b => (ov_out (e := (s, b)) (o b)).trans (this.1 b), (ov_out (e := (s, true)) (o true)).trans (this.2.trans (ov_out (e := (s, false)) (o false)).symm)⟩

/-- the vector that the triangles of `C` leave at the labels of `T` -/
noncomputable def yy (C T : Finset Tri) (M₀ : Finset Site) {ι : Type*} [Fintype ι] (L : ι → Label) (x : ι → ℂ) (c : Ends (C ∪ T) → Bool) (c' : Ends (C ∪ T) → Fin 2)
    (μ : All T) : ℂ := ∑ i, ∑ m : ↥(sh C T \ M₀) → Option (Fin 2), if μ = (fun s => put (sh C T \ M₀) (L i) m s.1) then
      x i * (VM C M₀ (put (sh C T \ M₀) (L i) (flp m)) (qT C (eL true c)) (putE (sh C T \ M₀) (eL 0 c') m) : ℂ) else 0

theorem not_leg {R : Finset Tri} {s : Site} (h : ∀ b, nb s b ∈ R) : s ∉ legs R := fun k => by
  have := (mem_filter.1 k).2
  rw [deg_eq, if_pos (h true), if_pos (h false)] at this
  omega
theorem not_site {C T : Finset Tri} (h : Disjoint C T) {s : Site} (k : ∀ b, nb s b ∈ T) : s ∉ sites C := fun q => by
  rcases mem_sites'.1 q with q | q <;> exact disjoint_left.1 h q (k _)

theorem amp_loc (h : Disjoint C T) (hN : ∀ s ∈ N, ∀ b, nb s b ∈ T) {ι : Type*} [Fintype ι] (L : ι → Label)
    (hL : ∀ i s, s ∈ M₀ ∨ s ∉ legs (C ∪ T) → L i s = none) (x : ι → ℂ) {a : Ends T → Bool} {a' : Ends T → Fin 2} {c : Ends (C ∪ T) → Bool} {c' : Ends (C ∪ T) → Fin 2}
    (t : Tied (M₀ ∪ N) a a') (tB : ∀ s : ↥(sites (C ∪ T)), s.1 ∉ sites T → s.1 ∉ M₀ ∪ N → (∀ b, c (s, b) = true) ∧ c' (s, true) = c' (s, false))
    (hq : ∀ s : ↥(sites (C ∪ T)), s.1 ∈ M₀ → ∀ b, nb s.1 b ∉ C ∪ T → c (s, b) = false) :
    ∑ i, x i * (VM (C ∪ T) (M₀ ∪ N) (L i) (eL true (ov true (M₀ ∪ N) T (C ∪ T) a c)) (eL 0 (ov 0 (M₀ ∪ N) T (C ∪ T) a' c')) : ℂ) =
      ∑ μ, yy C T M₀ L x c c' μ * (VM T (M₀ ∪ N) (ex μ) (qT T (eL true a)) (eL 0 a') : ℂ) := by
  have inB : ∀ {s}, s ∈ sites T → s ∈ sites (C ∪ T) := fun hs => by rw [sites_union]; exact mem_union_right _ hs
  have inB' : ∀ {s}, s ∈ sites C → s ∈ sites (C ∪ T) := fun hs => by rw [sites_union]; exact mem_union_left _ hs
  have nC : ∀ {s}, s ∈ sites C → s ∉ N := fun hs k => not_site h (hN _ k) hs
  have hS : sh C T \ M₀ = sh C T \ (M₀ ∪ N) := by
    ext s; rw [mem_sdiff, mem_sdiff, mem_union]
    exact ⟨fun k => ⟨k.1, fun q => q.elim k.2 (nC (mem_inter.1 k.1).1)⟩, fun k => ⟨k.1, fun q => k.2 (Or.inl q)⟩⟩
  have mS : ∀ {s}, s ∈ sh C T \ M₀ ↔ (s ∈ sites C ∧ s ∈ sites T) ∧ s ∉ M₀ := fun {s} => by rw [mem_sdiff, sh, mem_inter]
  have VT : ∀ i (m : ↥(sh C T \ M₀) → Option (Fin 2)), VM T (M₀ ∪ N) (put _ (L i) m) (qT T (eL true (ov true (M₀ ∪ N) T (C ∪ T) a c))) (eL 0 (ov 0 (M₀ ∪ N) T (C ∪ T) a' c')) =
      VM T (M₀ ∪ N) (ex fun s : ↥(legs T) => put (sh C T \ M₀) (L i) m s.1) (qT T (eL true a)) (eL 0 a') := fun i m => by
    rw [VM_congr (l' := ex fun s : ↥(legs T) => put (sh C T \ M₀) (L i) m s.1) fun s hs => (show ex (fun s : ↥(legs T) => put (sh C T \ M₀) (L i) m s.1) s = put (sh C T \ M₀) (L i) m s from put_in hs).symm]
    refine VM_ext (fun _ _ => Iff.rfl) (fun s hs hM b => ?_) (fun s hs b hb => ?_) (fun s hs hl => ?_)
    · by_cases hb : nb s b ∈ T
      · unfold qT; rw [eL_in true _ (inB hs), ov_in (e := (⟨s, inB hs⟩, b)) ⟨hs, fun _ => hb⟩, eL_in true a hs]
      · simp [qT, hb]
    · rw [eL_in 0 _ (inB hs), ov_in (e := (⟨s, inB hs⟩, b)) ⟨hs, fun _ => hb⟩, eL_in 0 a' hs]
    · have hs' := (mem_filter.1 hs).1
      have nM : s ∉ M₀ ∪ N := fun k => by
        rcases mem_union.1 k with k | k
        · refine hl ?_
          change put (legs T) _ _ s = none
          rw [put_in hs, put_out fun q => (mS.1 q).2 k]; exact hL i s (Or.inl k)
        · exact not_leg (hN s k) hs
      rw [eL_in 0 _ (inB hs'), ov_in (e := (⟨s, inB hs'⟩, true)) ⟨hs', fun k => absurd k nM⟩, eL_in 0 a' hs']
  have VC : ∀ i (m : ↥(sh C T \ M₀) → Option (Fin 2)), VM C (M₀ ∪ N) (put _ (L i) (flp m)) (qT C (eL true (ov true (M₀ ∪ N) T (C ∪ T) a c)))
      (putE _ (eL 0 (ov 0 (M₀ ∪ N) T (C ∪ T) a' c')) m) = VM C M₀ (put _ (L i) (flp m)) (qT C (eL true c)) (putE _ (eL 0 c') m) := fun i m => by
    refine VM_ext (fun s hs => ⟨fun k => (mem_union.1 k).resolve_right (nC hs), fun k => mem_union_left _ k⟩) (fun s hs hM b => ?_) (fun s hs b hb => ?_) (fun s hs hl => ?_)
    · by_cases hb : nb s b ∈ C
      · have o : ¬ow (M₀ ∪ N) T s b := fun o => disjoint_left.1 h hb (o.2 hM)
        unfold qT; rw [eL_in true _ (inB' hs), ov_out (e := (⟨s, inB' hs⟩, b)) o, eL_in true c (inB' hs)]
      · simp [qT, hb]
    · change putS _ _ m s = putS _ _ m s
      by_cases n : s ∈ sh C T \ M₀
      · rw [putS_in n, putS_in n]
      · have o : ¬ow (M₀ ∪ N) T s b := fun o => by
          refine disjoint_left.1 h hb (o.2 (mem_union_left _ ?_))
          by_contra k; exact n (mS.2 ⟨⟨hs, o.1⟩, k⟩)
        rw [putS_out n, putS_out n, eL_in 0 _ (inB' hs), ov_out (e := (⟨s, inB' hs⟩, b)) o, eL_in 0 c' (inB' hs)]
    · have hs' := (mem_filter.1 hs).1
      change putS _ _ m s = putS _ _ m s
      by_cases n : s ∈ sh C T \ M₀
      · rw [putS_in n, putS_in n]
      · rw [put_out n] at hl
        have o : ¬ow (M₀ ∪ N) T s true := fun o => hl (hL i s (Or.inl (by by_contra k; exact n (mS.2 ⟨⟨hs', o.1⟩, k⟩))))
        rw [putS_out n, putS_out n, eL_in 0 _ (inB' hs'), ov_out (e := (⟨s, inB' hs'⟩, true)) o, eL_in 0 c' (inB' hs')]
  have R : ∑ μ, yy C T M₀ L x c c' μ * (VM T (M₀ ∪ N) (ex μ) (qT T (eL true a)) (eL 0 a') : ℂ) = ∑ i, ∑ m : ↥(sh C T \ M₀) → Option (Fin 2),
      x i * (VM C M₀ (put _ (L i) (flp m)) (qT C (eL true c)) (putE _ (eL 0 c') m) : ℂ) *
        (VM T (M₀ ∪ N) (ex fun s : ↥(legs T) => put (sh C T \ M₀) (L i) m s.1) (qT T (eL true a)) (eL 0 a') : ℂ) := by
    simp only [yy, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' univ, if_pos (mem_univ _)]
  rw [R]
  refine sum_congr rfl fun i _ => ?_
  rw [VM_glue' h hS (L i) (fun s hs k => ?_) _ _ (fun s hs k => ?_) fun s hs k b hb => ?_]
  · push_cast
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [VT, VC]; ring
  · rcases mem_union.1 k with k | k
    · exact hL i s (Or.inl k)
    · exact hL i s (Or.inr (not_leg fun b => mem_union_right _ (hN s k b)))
  · rw [eL_in 0 _ hs, eL_in 0 _ hs]
    by_cases hT : s ∈ sites T
    · have o : ∀ b, ow (M₀ ∪ N) T s b := fun b => ⟨hT, fun q => absurd q k⟩
      rw [ov_in (e := (⟨s, hs⟩, true)) (o true), ov_in (e := (⟨s, hs⟩, false)) (o false)]
      exact (t ⟨s, hT⟩ k).2
    · have o : ∀ b, ¬ow (M₀ ∪ N) T s b := fun b q => hT q.1
      rw [ov_out (e := (⟨s, hs⟩, true)) (o true), ov_out (e := (⟨s, hs⟩, false)) (o false)]
      exact (tB ⟨s, hs⟩ hT k).2
  · have nT : nb s b ∉ T := fun q => hb (mem_union_right _ q)
    have o : ¬ow (M₀ ∪ N) T s b := fun o => nT (o.2 k)
    rw [eL_in true _ hs, ov_out (e := (⟨s, hs⟩, b)) o]
    exact hq ⟨s, hs⟩ ((mem_union.1 k).resolve_right fun q => nT (hN s q b)) b hb

theorem VM_bad {R : Finset Tri} {l : Label} (h : ¬Good R l) (q : Site → Bool → Bool) (σ : Site → Bool → Fin 2) : VM R ∅ l q σ = 0 := by
  rw [VM_sum]
  refine sum_eq_zero fun c _ => if_neg fun q => h ?_
  have cov : ∀ s ∈ sites R, used c s = if deg R s = 1 ∧ l s ≠ none then 0 else 1 := fun s hs => by
    have := q.2 s hs; rwa [if_neg (notMem_empty s)] at this
  have e1 : cnt R l = ∑ s ∈ sites R, used c s := by
    rw [cnt, card_filter]
    refine sum_congr rfl fun s hs => ?_
    rw [cov s hs]; split_ifs <;> first | rfl | contradiction
  have e2 : ∑ s ∈ sites R, used c s = ∑ t : ↥R, ∑ k : Fin 3, uses (c t) k := by
    rw [sum_congr rfl fun s _ => used_sum c s, sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_ite_eq, if_pos (side_mem t.2 k)]
  have e3 : ∀ o : Option (Fin 3), Even (∑ k : Fin 3, uses o k) := by decide
  rw [Good, e1, e2]
  exact Finset.even_sum _ fun t _ => e3 _

theorem good_part (h : Disjoint C T) {S : Finset Site} (hS : S = sh C T) {l : Label} (g : Good (C ∪ T) l) (m : ↥S → Option (Fin 2))
    (a : Good C (put S l (flp m))) : Good T (put S l m) := by
  subst hS
  have b := cnt_glue h l m
  have c : Even (cnt (C ∪ T) l) := g
  rw [← b] at c
  exact (Nat.even_add.1 c).1 a

theorem yy_good (h : Disjoint C T) (e : M₀ = ∅) {ι : Type*} [Fintype ι] {L : ι → Label} {x : ι → ℂ} (g : ∀ i, Good (C ∪ T) (L i))
    {c : Ends (C ∪ T) → Bool} {c' : Ends (C ∪ T) → Fin 2} {μ : All T} (hy : yy C T M₀ L x c c' μ ≠ 0) : Good T (ex μ) := by
  subst e
  by_contra n
  refine hy (sum_eq_zero fun i _ => sum_eq_zero fun m _ => ?_)
  by_cases k : μ = fun s => put (sh C T \ ∅) (L i) m s.1
  · rw [if_pos k, VM_bad fun a => n ?_]
    · simp
    · refine (good_congr fun s hs => ?_).2 (good_part h sdiff_empty (g i) m a)
      change put (legs T) _ μ s = _
      rw [put_in hs, k]
  · exact if_neg k

/-- the configurations outside `T` that occur -/
def DD (C T : Finset Tri) (M₀ : Finset Site) (c : Ends (C ∪ T) → Bool) (c' : Ends (C ∪ T) → Fin 2) : Prop :=
  (∀ s : ↥(sites (C ∪ T)), s.1 ∉ sites T → s.1 ∉ M₀ → (∀ b, c (s, b) = true) ∧ c' (s, true) = c' (s, false)) ∧
  ∀ s : ↥(sites (C ∪ T)), s.1 ∈ M₀ → ∀ b, nb s.1 b ∉ C ∪ T → c (s, b) = false
noncomputable instance (C T : Finset Tri) (M₀ : Finset Site) (c : Ends (C ∪ T) → Bool) (c' : Ends (C ∪ T) → Fin 2) : Decidable (DD C T M₀ c c') := Classical.dec _

/-- **Lemma 3.1 (locality)** -/
theorem loc (h : Disjoint C T) (M₀ : Finset Site) {ι : Type*} [Fintype ι] (L : ι → Label) (hL : ∀ i s, s ∈ M₀ ∨ s ∉ legs (C ∪ T) → L i s = none)
    {r : ℝ} (hr : 0 ≤ r) (x : ι → ℂ) : ∃ (w : (Ends (C ∪ T) → Bool) × (Ends (C ∪ T) → Fin 2) → ℝ) (y : (Ends (C ∪ T) → Bool) × (Ends (C ∪ T) → Fin 2) → All T → ℂ),
    (∀ k, 0 ≤ w k) ∧ (∀ k μ, y k μ ≠ 0 → ∀ s : ↥(legs T), s.1 ∈ M₀ → μ s = none) ∧
    (M₀ = ∅ → (∀ i, Good (C ∪ T) (L i)) → ∀ k μ, y k μ ≠ 0 → Good T (ex μ)) ∧
    ∀ N : Finset Site, (∀ s ∈ N, ∀ b, nb s b ∈ T) → Zg r (C ∪ T) (M₀ ∪ N) L x = ∑ k, w k * ZT r T (M₀ ∪ N) (y k) := by
  obtain ⟨c₁, h1⟩ : ∃ c₁ : ℝ, c₁ = Fintype.card (Ends T → Bool) := ⟨_, rfl⟩
  obtain ⟨c₂, h2⟩ : ∃ c₂ : ℝ, c₂ = Fintype.card (Ends T → Fin 2) := ⟨_, rfl⟩
  have p1 : 0 < c₁ := by rw [h1]; exact_mod_cast Fintype.card_pos
  have p2 : 0 < c₂ := by rw [h2]; exact_mod_cast Fintype.card_pos
  have sub : T ⊆ C ∪ T := subset_union_right
  refine ⟨fun k => (if DD C T M₀ k.1 k.2 then wO r (C ∪ T) T M₀ k.1 else 0) / (c₁ * c₂), fun k => yy C T M₀ L x k.1 k.2, fun k => ?_, fun k μ hy s hs => ?_, fun e g k μ hy => yy_good h e g hy, fun N hN => ?_⟩
  · refine div_nonneg ?_ (by positivity)
    split_ifs
    · exact prod_nonneg fun e _ => by split_ifs <;> first | exact zero_le_one | exact hr
    · exact le_rfl
  · by_contra n
    refine hy (sum_eq_zero fun i _ => sum_eq_zero fun m _ => if_neg fun e => n ?_)
    rw [e]
    change put _ (L i) m s.1 = none
    rw [put_out fun q => (mem_sdiff.1 q).2 hs]; exact hL i s (Or.inl hs)
  · have owN : ∀ s b, ow (M₀ ∪ N) T s b ↔ ow M₀ T s b := fun s b =>
      ⟨fun o => ⟨o.1, fun k => o.2 (mem_union_left _ k)⟩, fun o => ⟨o.1, fun k => (mem_union.1 k).elim o.2 fun q => hN s q b⟩⟩
    have wN : ∀ c, wO r (C ∪ T) T (M₀ ∪ N) c = wO r (C ∪ T) T M₀ c := fun c => prod_congr rfl fun e _ => if_congr (owN _ _) rfl rfl
    obtain ⟨F, hF⟩ : ∃ F : (Ends (C ∪ T) → Bool) → (Ends (C ∪ T) → Fin 2) → ℝ, ∀ q σ, F q σ = if Tied (M₀ ∪ N) q σ then
      wgt r q * ‖∑ i, x i * (VM (C ∪ T) (M₀ ∪ N) (L i) (eL true q) (eL 0 σ) : ℂ)‖ ^ 2 else 0 := ⟨_, fun _ _ => rfl⟩
    have P : ∀ a a' c c', F (ov true (M₀ ∪ N) T (C ∪ T) a c) (ov 0 (M₀ ∪ N) T (C ∪ T) a' c') = (if DD C T M₀ c c' then wO r (C ∪ T) T M₀ c else 0) *
        (if Tied (M₀ ∪ N) a a' then wT r T (M₀ ∪ N) a * ‖∑ μ, yy C T M₀ L x c c' μ * (VM T (M₀ ∪ N) (ex μ) (qT T (eL true a)) (eL 0 a') : ℂ)‖ ^ 2 else 0) := by
      intro a a' c c'
      rw [hF]
      by_cases t : Tied (M₀ ∪ N) (ov true (M₀ ∪ N) T (C ∪ T) a c) (ov 0 (M₀ ∪ N) T (C ∪ T) a' c')
      · obtain ⟨t1, t2⟩ := (tied_ov sub).1 t
        have t2' : ∀ s : ↥(sites (C ∪ T)), s.1 ∉ sites T → s.1 ∉ M₀ → (∀ b, c (s, b) = true) ∧ c' (s, true) = c' (s, false) := fun s a1 a2 =>
          t2 s a1 fun k => (mem_union.1 k).elim a2 fun q => a1 (mem_sites'.2 (Or.inl (hN _ q _)))
        rw [if_pos t, if_pos t1, wgt_ov r sub, wN]
        by_cases D : ∀ s : ↥(sites (C ∪ T)), s.1 ∈ M₀ → ∀ b, nb s.1 b ∉ C ∪ T → c (s, b) = false
        · rw [if_pos (show DD C T M₀ c c' from ⟨t2', D⟩), amp_loc h hN L hL x t1 t2 D]; ring
        · rw [if_neg (show ¬DD C T M₀ c c' from fun q => D q.2), zero_mul]
          push_neg at D
          obtain ⟨s, s1, b, s2, s3⟩ := D
          have o : ¬ow (M₀ ∪ N) T s.1 b := fun o => s2 (mem_union_right _ (o.2 (mem_union_left _ s1)))
          have z : ∀ i, VM (C ∪ T) (M₀ ∪ N) (L i) (eL true (ov true (M₀ ∪ N) T (C ∪ T) a c)) (eL 0 (ov 0 (M₀ ∪ N) T (C ∪ T) a' c')) = 0 := fun i =>
            VM_zero s.2 (mem_union_left _ s1) s2 (by rw [eL_in true _ s.2, ov_out (e := (s, b)) o]; simpa using s3)
          simp [z]
      · rw [if_neg t]
        by_cases t1 : Tied (M₀ ∪ N) a a'
        · rw [if_neg, zero_mul]
          exact fun D => t ((tied_ov sub).2 ⟨t1, fun s a1 a2 => D.1 s a1 fun k => a2 (mem_union_left _ k)⟩)
        · rw [if_neg t1, mul_zero]
    have A : ∑ c, ∑ c', (if DD C T M₀ c c' then wO r (C ∪ T) T M₀ c else 0) * ZT r T (M₀ ∪ N) (yy C T M₀ L x c c') = c₁ * c₂ * Zg r (C ∪ T) (M₀ ∪ N) L x := by
      calc _ = ∑ c, ∑ c', ∑ a, ∑ a', F (ov true (M₀ ∪ N) T (C ∪ T) a c) (ov 0 (M₀ ∪ N) T (C ∪ T) a' c') := by
            refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => ?_
            unfold ZT; rw [mul_sum]
            refine sum_congr rfl fun a _ => ?_
            rw [mul_sum]; exact sum_congr rfl fun a' _ => (P a a' c c').symm
        _ = ∑ c, ∑ a, ∑ c', ∑ a', F (ov true (M₀ ∪ N) T (C ∪ T) a c) (ov 0 (M₀ ∪ N) T (C ∪ T) a' c') := sum_congr rfl fun c _ => sum_comm
        _ = ∑ c, ∑ a, c₂ * ∑ σ, F (ov true (M₀ ∪ N) T (C ∪ T) a c) σ := by
            rw [h2]; exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => avg 0 (M₀ ∪ N) sub fun σ => F (ov true (M₀ ∪ N) T (C ∪ T) a c) σ
        _ = c₂ * (c₁ * ∑ q, ∑ σ, F q σ) := by
            simp only [← mul_sum]
            rw [h1, avg true (M₀ ∪ N) sub fun q => ∑ σ, F q σ]
        _ = _ := by
            have : ∑ q, ∑ σ, F q σ = Zg r (C ∪ T) (M₀ ∪ N) L x := sum_congr rfl fun q _ => sum_congr rfl fun σ _ => hF q σ
            rw [this]; ring
    rw [Fintype.sum_prod_type]
    simp only [div_mul_eq_mul_div, ← sum_div]
    rw [A, mul_div_cancel_left₀ _ (by positivity)]
end
#print axioms loc
end KagomeGap.Kagome
