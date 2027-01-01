import KagomeGap.Lose
/-! **Symmetries of the lattice and the raw functionals**. `Sym`: a map of triangles and steps that carries sides to sides, in the cyclic order or reversed (`rev`).
`Sym.Zr_sym`: `Zr` does not change. A reversed order reverses every singlet; `sing (1-b) (1-a) = sing a b`, so this is undone by the flip of ALL spins: no factor, no parity.
`CutR`: the ratios of the raw functionals of a region; `Sym.cutR`: a symmetry carries them over. -/
namespace KagomeGap.Kagome
open Finset
structure Sym where
  g : Tri ≃ Tri
  G : Site ≃ Site
  /-- `true`: the triangles `up` go to the triangles `down` -/
  β : Bool
  rev : Bool
  π : Tri → Fin 3 ≃ Fin 3
  side : ∀ t k, (g t).side (π t k) = G (t.side k)
  up : ∀ t, (g t).up = xor t.up β
  ori : ∀ t f, if rev = true then π t (f + 1) = π t f + 2 ∧ π t (f + 2) = π t f + 1 else π t (f + 1) = π t f + 1 ∧ π t (f + 2) = π t f + 2

theorem xx (b β : Bool) : xor (xor b β) β = b := by cases b <;> cases β <;> rfl
theorem ne12 : ∀ f : Fin 3, f ≠ f + 1 ∧ f ≠ f + 2 := by decide
theorem sing_fl : ∀ a b : Fin 2, sing (Equiv.swap 0 1 b) (Equiv.swap 0 1 a) = sing a b := by decide

namespace Sym
variable (Y : Sym) {T : Finset Tri} {M M' W : Finset Site}
/-- the spins after the map -/
def sp : Fin 2 ≃ Fin 2 := if Y.rev = true then Equiv.swap 0 1 else Equiv.refl _
abbrev im (T : Finset Tri) : Finset Tri := T.map Y.g.toEmbedding
abbrev imS (M : Finset Site) : Finset Site := M.map Y.G.toEmbedding
theorem nbG (s : Site) (b : Bool) : nb (Y.G s) (xor b Y.β) = Y.g (nb s b) := by
  have h : (Y.g (nb s b)).side (Y.π (nb s b) (ix s b)) = Y.G s := by rw [Y.side, nb_side]
  have := ((side_iff _ _ _).1 h).1
  rw [Y.up, nb_up] at this; exact this.symm
theorem mem_im {t : Tri} : Y.g t ∈ Y.im T ↔ t ∈ T := by rw [mem_map_equiv, Equiv.symm_apply_apply]
theorem mem_imS {s : Site} : Y.G s ∈ Y.imS M ↔ s ∈ M := by rw [mem_map_equiv, Equiv.symm_apply_apply]
theorem mem_nb (s : Site) (b : Bool) : nb (Y.G s) (xor b Y.β) ∈ Y.im T ↔ nb s b ∈ T := by rw [Y.nbG, Y.mem_im]
theorem mem_sites {s : Site} : Y.G s ∈ sites (Y.im T) ↔ s ∈ sites T := by
  have a := Y.mem_nb (T := T) s true
  have b := Y.mem_nb (T := T) s false
  rw [mem_sites', mem_sites', ← a, ← b]
  cases Y.β
  · rfl
  · exact or_comm
theorem mem_legs {s : Site} : Y.G s ∈ legs (Y.im T) ↔ s ∈ legs T := by
  have a := Y.mem_nb (T := T) s true
  have b := Y.mem_nb (T := T) s false
  have d : deg (Y.im T) (Y.G s) = deg T s := by
    rw [deg_eq, deg_eq, ← if_congr a rfl rfl, ← if_congr b rfl rfl]
    cases Y.β
    · rfl
    · exact add_comm _ _
  rw [legs, mem_filter, legs, mem_filter, Y.mem_sites, d]
/-- the triangles of `T` go over -/
def TE (T : Finset Tri) : ↥T ≃ ↥(Y.im T) := Equiv.subtypeEquiv Y.g fun _ => Y.mem_im.symm
/-- the choices go over -/
def ch (T : Finset Tri) : Choice T ≃ Choice (Y.im T) := @Equiv.piCongr _ _ (fun _ => Option (Fin 3)) (fun _ => Option (Fin 3)) (Y.TE T) fun t => Equiv.optionCongr (Y.π t.1)
theorem ch_app (c : Choice T) (t : ↥T) : Y.ch T c (Y.TE T t) = (c t).map (Y.π t.1) :=
  @Equiv.piCongr_apply_apply _ _ (fun _ => Option (Fin 3)) (fun _ => Option (Fin 3)) (Y.TE T) (fun t : ↥T => Equiv.optionCongr (Y.π t.1)) c t
theorem uses_map (p : Fin 3 ≃ Fin 3) (o : Option (Fin 3)) (k : Fin 3) : uses (o.map p) (p k) = uses o k := by
  cases o <;> simp [uses]
theorem ch_used (c : Choice T) (s : Site) (b : Bool) : usedEnd (Y.ch T c) (Y.G s) (xor b Y.β) = usedEnd c s b := by
  rw [usedEnd_sum, usedEnd_sum, ← Equiv.sum_comp (Y.TE T)]
  refine sum_congr rfl fun t _ => ?_
  rw [← Equiv.sum_comp (Y.π t.1)]
  refine sum_congr rfl fun k _ => ?_
  rw [Y.ch_app, uses_map]
  have e1 : ((Y.TE T t).1.side (Y.π t.1 k) = Y.G s) ↔ t.1.side k = s := by
    change (Y.g t.1).side _ = _ ↔ _
    rw [Y.side]; exact Y.G.injective.eq_iff
  have e2 : ((Y.TE T t).1.up = xor b Y.β) ↔ t.1.up = b := by
    change (Y.g t.1).up = _ ↔ _
    rw [Y.up]; exact ⟨fun q => by rw [← xx t.1.up Y.β, q, xx], fun q => by rw [q]⟩
  rw [if_congr e1 (if_congr e2 rfl rfl) rfl]
/-- **the amplitude** -/
theorem VM_sym {q q' : Site → Bool → Bool} {σ σ' : Site → Bool → Fin 2} (hM : ∀ s ∈ sites T, Y.G s ∈ M' ↔ s ∈ M) (hq : ∀ s ∈ sites T, ∀ b, s ∈ M → q' (Y.G s) (xor b Y.β) = q s b)
    (hσ : ∀ s ∈ sites T, ∀ b, nb s b ∈ T → (s ∈ M → q s b = true) → σ' (Y.G s) (xor b Y.β) = Y.sp (σ s b)) :
    VM (Y.im T) M' (fun _ => none) q' σ' = VM T M (fun _ => none) q σ := by
  have O : ∀ (R : Finset Tri) (σ : Site → Fin 2), Ok R (fun _ => none) σ := fun _ _ _ _ => Or.inl rfl
  rw [VM_sum, VM_sum, ← Equiv.sum_comp (Y.ch T)]
  refine sum_congr rfl fun c _ => ?_
  have key : ∀ s ∈ sites T, (if Y.G s ∈ M' then ∀ b, usedEnd (Y.ch T c) (Y.G s) b = (if q' (Y.G s) b then 1 else 0) else
      used (Y.ch T c) (Y.G s) = if deg (Y.im T) (Y.G s) = 1 ∧ (fun _ => none : Label) (Y.G s) ≠ none then 0 else 1) ↔
      (if s ∈ M then ∀ b, usedEnd c s b = (if q s b then 1 else 0) else used c s = if deg T s = 1 ∧ (fun _ => none : Label) s ≠ none then 0 else 1) := fun s hs => by
    have u : used (Y.ch T c) (Y.G s) = used c s := by
      rw [used_ends, used_ends, ← Y.ch_used c s true, ← Y.ch_used c s false]
      cases Y.β
      · rfl
      · exact add_comm _ _
    by_cases m : s ∈ M
    · rw [if_pos ((hM s hs).2 m), if_pos m]
      constructor
      · intro H b; rw [← Y.ch_used, H, hq s hs b m]
      · intro H b
        have := H (xor b Y.β)
        rwa [← Y.ch_used, ← hq s hs _ m, xx] at this
    · rw [if_neg fun k => m ((hM s hs).1 k), if_neg m, u]; simp
  have Cov : CoversM M' (Y.ch T c) (fun _ => none) q' ↔ CoversM M c (fun _ => none) q := by
    unfold CoversM
    constructor
    · intro H s hs; exact (key s hs).1 (H _ (Y.mem_sites.2 hs))
    · intro H s' hs'
      obtain ⟨s, rfl⟩ := Y.G.surjective s'
      exact (key s (Y.mem_sites.1 hs')).2 (H s (Y.mem_sites.1 hs'))
  by_cases cv : CoversM M c (fun _ => none) q
  · rw [if_pos ⟨O _ _, Cov.2 cv⟩, if_pos ⟨O _ _, cv⟩, ampM_am, ampM_am, ← Equiv.prod_comp (Y.TE T)]
    refine prod_congr rfl fun t _ => ?_
    rw [Y.ch_app]
    change am _ (Y.g t.1) (fun s => σ' s (Y.g t.1).up) = _
    rw [Y.up]
    cases h : c t with
    | none => rfl
    | some f =>
      have H : ∀ k, f ≠ k → σ' (Y.G (t.1.side k)) (xor t.1.up Y.β) = Y.sp (σ (t.1.side k) t.1.up) := fun k hk => by
        have hs : t.1.side k ∈ sites T := mem_biUnion.2 ⟨t.1, t.2, mem_image_of_mem _ (mem_univ k)⟩
        refine hσ _ hs _ ?_ fun m => ?_
        · rw [← ((side_iff t.1 k _).1 rfl).1]; exact t.2
        · have u := cv _ hs
          rw [if_pos m] at u
          by_contra z
          have := u t.1.up
          rw [if_neg z] at this
          exact usedEnd_ne c h hk this
      have H1 := H (f + 1) (ne12 f).1
      have H2 := H (f + 2) (ne12 f).2
      have o := Y.ori t.1 f
      have s1 := Y.side t.1 (f + 1)
      have s2 := Y.side t.1 (f + 2)
      change sing (σ' ((Y.g t.1).side (Y.π t.1 f + 1)) _) (σ' ((Y.g t.1).side (Y.π t.1 f + 2)) _) = sing (σ (t.1.side (f + 1)) _) (σ (t.1.side (f + 2)) _)
      by_cases r : Y.rev = true
      · rw [if_pos r] at o
        rw [o.1] at s1; rw [o.2] at s2
        rw [s1, s2, H1, H2, sp, if_pos r]; exact sing_fl _ _
      · rw [if_neg r] at o
        rw [o.1] at s1; rw [o.2] at s2
        rw [s1, s2, H1, H2, sp, if_neg r]; rfl
  · rw [if_neg fun k => cv (Cov.1 k.2), if_neg fun k => cv k.2]
/-- the ends go over -/
def EE (T : Finset Tri) : Ends T ≃ Ends (Y.im T) :=
  Equiv.prodCongr (Equiv.subtypeEquiv Y.G fun _ => Y.mem_sites.symm) ⟨fun b => xor b Y.β, fun b => xor b Y.β, fun b => xx b _, fun b => xx b _⟩
/-- **the raw form does not change** -/
theorem Zr_sym {ι : Type*} [Fintype ι] (r : ℝ) (T : Finset Tri) (M W : Finset Site) (o : ι → Label) (x : ι → ℂ) :
    Zr r (Y.im T) (Y.imS M) (Y.imS W) (fun i s => (o i (Y.G.symm s)).map Y.sp) x = Zr r T M W o x := by
  unfold Zr
  rw [← Equiv.sum_comp (Equiv.arrowCongr (Y.EE T) (Equiv.refl Bool))]
  refine sum_congr rfl fun q _ => ?_
  rw [← Equiv.sum_comp (Equiv.arrowCongr (Y.EE T) Y.sp)]
  refine sum_congr rfl fun σ _ => ?_
  have Q : ∀ e, (Equiv.arrowCongr (Y.EE T) (Equiv.refl Bool)) q (Y.EE T e) = q e := fun e => by simp [Equiv.arrowCongr]
  have P : ∀ e, (Equiv.arrowCongr (Y.EE T) Y.sp) σ (Y.EE T e) = Y.sp (σ e) := fun e => by simp [Equiv.arrowCongr]
  generalize (Equiv.arrowCongr (Y.EE T) (Equiv.refl Bool)) q = q' at Q ⊢
  generalize (Equiv.arrowCongr (Y.EE T) Y.sp) σ = σ' at P ⊢
  have mU : ∀ s, Y.G s ∈ Y.imS M ∪ Y.imS W ↔ s ∈ M ∪ W := fun s => by rw [mem_union, mem_union, Y.mem_imS, Y.mem_imS]
  have t : Tied (Y.imS M ∪ Y.imS W) q' σ' ↔ Tied (M ∪ W) q σ := by
    have one : ∀ s (hs : s ∈ sites T), ((∀ b, q' (⟨Y.G s, Y.mem_sites.2 hs⟩, b) = true) ∧ σ' (⟨Y.G s, Y.mem_sites.2 hs⟩, true) = σ' (⟨Y.G s, Y.mem_sites.2 hs⟩, false)) ↔
        ((∀ b, q (⟨s, hs⟩, b) = true) ∧ σ (⟨s, hs⟩, true) = σ (⟨s, hs⟩, false)) := fun s hs => by
      have a : ∀ b, q' (⟨Y.G s, Y.mem_sites.2 hs⟩, xor b Y.β) = q (⟨s, hs⟩, b) := fun b => Q (⟨s, hs⟩, b)
      have a' : ∀ b, σ' (⟨Y.G s, Y.mem_sites.2 hs⟩, xor b Y.β) = Y.sp (σ (⟨s, hs⟩, b)) := fun b => P (⟨s, hs⟩, b)
      refine and_congr ⟨fun H b => by rw [← a]; exact H _, fun H b => by rw [← xx b Y.β, a]; exact H _⟩ ?_
      refine Iff.trans ?_ Y.sp.injective.eq_iff
      rw [← a', ← a']
      cases Y.β
      · rfl
      · exact eq_comm
    unfold Tied
    constructor
    · intro H s hs; exact (one s.1 s.2).1 (H ⟨_, Y.mem_sites.2 s.2⟩ fun k => hs ((mU _).1 k))
    · rintro H ⟨s', h'⟩ hs'
      obtain ⟨s, rfl⟩ := Y.G.surjective s'
      exact (one s (Y.mem_sites.1 h')).2 (H ⟨s, Y.mem_sites.1 h'⟩ fun k => hs' ((mU _).2 k))
  have w : wgt r q' = wgt r q := by
    unfold wgt
    rw [← Equiv.prod_comp (Y.EE T)]
    exact prod_congr rfl fun e _ => by rw [Q]
  have V : ∀ i, VM (Y.im T) (Y.imS M ∪ Y.imS W) (fun _ => none) (eL true (mq (Y.imS W) (fun s => (o i (Y.G.symm s)).map Y.sp) q')) (eL 0 (ms (Y.imS W) (fun s => (o i (Y.G.symm s)).map Y.sp) σ')) =
      VM T (M ∪ W) (fun _ => none) (eL true (mq W (o i) q)) (eL 0 (ms W (o i) σ)) := fun i => by
    refine Y.VM_sym (fun s _ => mU s) (fun s hs b _ => ?_) (fun s hs b hb hm => ?_)
    · rw [eL_in true _ (Y.mem_sites.2 hs), eL_in true _ hs]
      change (if Y.G s ∈ Y.imS W then decide (nb (Y.G s) (xor b Y.β) ∈ Y.im T) && ((o i (Y.G.symm (Y.G s))).map Y.sp).isSome else q' (Y.EE T (⟨s, hs⟩, b))) =
        if s ∈ W then decide (nb s b ∈ T) && (o i s).isSome else q (⟨s, hs⟩, b)
      rw [if_congr Y.mem_imS rfl rfl, Q, Equiv.symm_apply_apply, Option.isSome_map, decide_eq_decide.2 (Y.mem_nb s b)]
    · rw [eL_in true _ hs] at hm
      rw [eL_in 0 _ (Y.mem_sites.2 hs), eL_in 0 _ hs]
      change (if Y.G s ∈ Y.imS W then ((o i (Y.G.symm (Y.G s))).map Y.sp).getD 0 else σ' (Y.EE T (⟨s, hs⟩, b))) = Y.sp (if s ∈ W then (o i s).getD 0 else σ (⟨s, hs⟩, b))
      rw [if_congr Y.mem_imS rfl rfl, P, Equiv.symm_apply_apply]
      by_cases k : s ∈ W
      · have hm : (if s ∈ W then decide (nb s b ∈ T) && (o i s).isSome else q (⟨s, hs⟩, b)) = true := hm (mem_union_right _ k)
        rw [if_pos k, Bool.and_eq_true] at hm
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hm.2
        rw [if_pos k, if_pos k, hv]; rfl
      · rw [if_neg k, if_neg k]
  rw [if_congr t rfl rfl, w]; simp only [V]
end Sym

/-- **the ratios of the raw functionals of the region `T`**, `M` cut, `e` cut in addition -/
def CutR (r : ℝ) (T : Finset Tri) (M : Finset Site) (e : Site) : Set ℝ := {ρ | ∃ (n : ℕ) (x : Fin n → All T → ℂ), 0 < ∑ k, Zr r T M (legs T \ M) (fun μ : All T => ex μ) (x k) ∧
  ρ = (∑ k, Zr r T (insert e M) (legs T \ M) (fun μ : All T => ex μ) (x k)) / ∑ k, Zr r T M (legs T \ M) (fun μ : All T => ex μ) (x k)}
theorem Sym.cutR (Y : Sym) {r : ℝ} {T : Finset Tri} {M : Finset Site} {e : Site} : CutR r T M e ⊆ CutR r (Y.im T) (Y.imS M) (Y.G e) := by
  rintro _ ⟨n, x, pos, rfl⟩
  have wm : legs (Y.im T) \ Y.imS M = Y.imS (legs T \ M) := by
    ext s'
    obtain ⟨s, rfl⟩ := Y.G.surjective s'
    rw [Y.mem_imS, mem_sdiff, mem_sdiff, Y.mem_imS, Y.mem_legs]
  have ins : insert (Y.G e) (Y.imS M) = Y.imS (insert e M) := (map_insert _ _ _).symm
  obtain ⟨ν, hν⟩ : ∃ ν : All T → All (Y.im T), ∀ μ s, ν μ s = ((ex μ) (Y.G.symm s.1)).map Y.sp := ⟨fun μ s => ((ex μ) (Y.G.symm s.1)).map Y.sp, fun _ _ => rfl⟩
  have H : ∀ k M1, Zr r (Y.im T) (Y.imS M1) (Y.imS (legs T \ M)) (fun μ : All (Y.im T) => ex μ) (fun μ' => ∑ μ, if ν μ = μ' then x k μ else 0) = Zr r T M1 (legs T \ M) (fun μ : All T => ex μ) (x k) := fun k M1 => by
    refine Eq.trans ?_ (Y.Zr_sym r T M1 (legs T \ M) (fun μ : All T => ex μ) (x k))
    refine (Zr_fiber (x k) ν fun μ s _ hw => ?_).symm
    have h : s ∈ legs (Y.im T) := by rw [← wm] at hw; exact (mem_sdiff.1 hw).1
    exact (hν μ ⟨s, h⟩).symm.trans (put_in h).symm
  refine ⟨n, fun k μ' => ∑ μ, if ν μ = μ' then x k μ else 0, ?_, ?_⟩
  · simp only [wm, H]; exact pos
  · rw [ins]; simp only [wm, H]
#print axioms Sym.cutR
end KagomeGap.Kagome
