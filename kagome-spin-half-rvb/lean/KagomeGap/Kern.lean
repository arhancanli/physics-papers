import KagomeGap.TileInj
import KagomeGap.Final

/-! **The kernel of `H` on a parallelogram is the span of the tensors** (Proposition 2.2 (i) of the paper, `kern` of Final).
`GG F`: the span of `V_F |l>` times functions of the other spins. `inter`: `X = A ∪ B`, `Y = C ∪ B`, `A` and `C` without a common site,
`A`, `B` injective: what lies in both spans lies in the span of `A ∪ B ∪ C`. -/

namespace KagomeGap.Kagome
open Finset

def GG (F : Finset Tri) : Submodule ℂ Fn := Submodule.span ℂ {f | ∃ l β, Free F β ∧ f = fun σ => Vc F l σ * β σ}

theorem GG_mem {F : Finset Tri} (l : Label) {β : Fn} (h : Free F β) : (fun σ => Vc F l σ * β σ) ∈ GG F := Submodule.subset_span ⟨l, β, h, rfl⟩

theorem free_mono {F R : Finset Tri} (h : F ⊆ R) {β : Fn} (hβ : Free R β) : Free F β :=
  fun σ σ' e => hβ σ σ' fun s hs => e s fun q => hs (sites_mono h q)

theorem free_mul {F : Finset Tri} {β γ : Fn} (h : Free F β) (h' : Free F γ) : Free F fun σ => β σ * γ σ :=
  fun σ σ' e => by simp only [h σ σ' e, h' σ σ' e]

theorem GG_mono {F R : Finset Tri} (h : F ⊆ R) : GG R ≤ GG F := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨l, β, hβ, rfl⟩
  have d : Disjoint (R \ F) F := sdiff_disjoint
  have e : (R \ F) ∪ F = R := sdiff_union_of_subset h
  have q : (fun σ => Vc R l σ * β σ) =
      ∑ m : ↥(sh (R \ F) F) → Option (Fin 2), fun σ => Vc F (put _ l m) σ * (gam (R \ F) F l m σ * β σ) := by
    funext σ
    have := congrFun (Vc_glue d l) σ
    rw [e, Finset.sum_apply] at this
    rw [Finset.sum_apply, this, sum_mul]
    exact sum_congr rfl fun m _ => mul_assoc _ _ _
  rw [SetLike.mem_coe, q]
  exact Submodule.sum_mem _ fun m _ => GG_mem _ (free_mul (gam_free l m) (free_mono h hβ))

theorem Vc_glue' {A B : Finset Tri} (h : Disjoint A B) {S : Finset Site} (hS : S = sh A B) (l : Label) :
    Vc (A ∪ B) l = ∑ m : ↥S → Option (Fin 2), fun σ => Vc B (put S l m) σ * (V A (put S l (flp m)) (putS S σ m) : ℂ) := by
  subst hS; exact Vc_glue h l

/-- `φ` applied to the spins of `X`, the others are spectators -/
def Phi (X : Finset Tri) (φ : Fn →ₗ[ℂ] ℂ) : Fn →ₗ[ℂ] Fn where
  toFun F := fun σ => φ fun ρ => F (mrg X ρ σ)
  map_add' F G := funext fun σ => map_add φ (fun ρ => F (mrg X ρ σ)) fun ρ => G (mrg X ρ σ)
  map_smul' c F := funext fun σ => map_smul φ c fun ρ => F (mrg X ρ σ)

theorem Phi_V {X : Finset Tri} (φ : Fn →ₗ[ℂ] ℂ) (n : Label) {β : Fn} (hβ : Free X β) (σ : Site → Fin 2) :
    Phi X φ (fun σ => Vc X n σ * β σ) σ = β σ * φ (Vc X n) := by
  change φ (fun ρ => Vc X n (mrg X ρ σ) * β (mrg X ρ σ)) = _
  have e : (fun ρ => Vc X n (mrg X ρ σ) * β (mrg X ρ σ)) = β σ • Vc X n := by
    funext ρ
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, hβ (mrg X ρ σ) σ fun s hs => if_neg hs]
    congr 1
    exact congrArg (Int.cast : ℤ → ℂ) (V_on n fun s hs => if_pos hs)
  rw [e, map_smul, smul_eq_mul]

/-- the assumptions of the intersection property -/
structure Three (A B C : Finset Tri) (s₀ : Site) : Prop where
  ab : Disjoint A B
  cb : Disjoint C B
  cx : Disjoint C (A ∪ B)
  ac : ∀ s ∈ sites A, s ∉ sites C
  iA : Inj A
  iB : Inj B
  h0 : s₀ ∈ sh A B

def WW (A B C : Finset Tri) : Finset Site := legs (A ∪ B) \ sh C B
def lu (A B C : Finset Tri) (u : ↥(WW A B C) → Option (Fin 2)) : Label := put (WW A B C) (fun _ => none) u
/-- a label of `A ∪ B`: `c` at the sites shared with `C`, `u` at the other legs -/
def lab (A B C : Finset Tri) (u : ↥(WW A B C) → Option (Fin 2)) (c : ↥(sh C B) → Option (Fin 2)) : Label := put (sh C B) (lu A B C u) c

noncomputable def QQ (A B C : Finset Tri) (s₀ : Site) : Fn →ₗ[ℂ] Fn :=
  ∑ u : ↥(WW A B C) → Option (Fin 2), ∑ c : ↥(sh C B) → Option (Fin 2), if Good (A ∪ B) (lab A B C u c) then
    (LinearMap.mulLeft ℂ (Vc (A ∪ B) (lab A B C u c))).comp (Phi (A ∪ B) (dual A B s₀ (lab A B C u c))) else 0

theorem QQ_apply (A B C : Finset Tri) (s₀ : Site) (f : Fn) : QQ A B C s₀ f =
    ∑ u : ↥(WW A B C) → Option (Fin 2), ∑ c : ↥(sh C B) → Option (Fin 2), if Good (A ∪ B) (lab A B C u c) then
      Vc (A ∪ B) (lab A B C u c) * Phi (A ∪ B) (dual A B s₀ (lab A B C u c)) f else 0 := by
  rw [QQ, LinearMap.sum_apply]
  refine sum_congr rfl fun u _ => ?_
  rw [LinearMap.sum_apply]
  refine sum_congr rfl fun c _ => ?_
  split_ifs <;> rfl

section Inter
variable {A B C : Finset Tri} {s₀ : Site}

theorem Three.leg (t : Three A B C s₀) {s : Site} (hs : s ∈ sh C B) : s ∉ sites A ∧ s ∈ legs B ∧ s ∈ legs (A ∪ B) := by
  have a : s ∉ sites A := fun q => t.ac s q (mem_inter.1 hs).1
  have b : s ∈ legs B := mem_filter.2 ⟨(mem_inter.1 hs).2, (deg_sh t.cb hs).2⟩
  exact ⟨a, b, (legs_union t.ab s).2 ⟨fun q => a (mem_inter.1 q).1, Or.inr b⟩⟩

/-- on the span of `X = A ∪ B` the map `QQ` is the identity -/
theorem QQ_id (t : Three A B C s₀) {f : Fn} (hf : f ∈ GG (A ∪ B)) : QQ A B C s₀ f = f := by
  refine LinearMap.eqOn_span (f := QQ A B C s₀) (g := LinearMap.id) ?_ hf
  rintro _ ⟨n, β, hβ, rfl⟩
  rw [QQ_apply, LinearMap.id_apply]
  have term : ∀ u c, (if Good (A ∪ B) (lab A B C u c) then Vc (A ∪ B) (lab A B C u c) *
      Phi (A ∪ B) (dual A B s₀ (lab A B C u c)) (fun σ => Vc (A ∪ B) n σ * β σ) else 0) =
      if Good (A ∪ B) (lab A B C u c) ∧ Agree (A ∪ B) n (lab A B C u c) then (fun σ => Vc (A ∪ B) n σ * β σ) else 0 := by
    intro u c
    by_cases g : Good (A ∪ B) (lab A B C u c)
    · have e : Phi (A ∪ B) (dual A B s₀ (lab A B C u c)) (fun σ => Vc (A ∪ B) n σ * β σ) =
          fun σ => β σ * if Agree (A ∪ B) n (lab A B C u c) then 1 else 0 := funext fun σ => by
        rw [Phi_V _ _ hβ, dual_one t.ab t.iA t.iB t.h0 g]
      rw [if_pos g, e]
      by_cases a : Agree (A ∪ B) n (lab A B C u c)
      · have ga : Good (A ∪ B) (lab A B C u c) ∧ Agree (A ∪ B) n (lab A B C u c) := ⟨g, a⟩
        rw [if_pos ga]
        funext σ
        rw [Pi.mul_apply, if_pos a, mul_one]
        change (V (A ∪ B) (lab A B C u c) σ : ℂ) * β σ = V (A ∪ B) n σ * β σ
        rw [V_congr fun s hs => (a s hs).symm]
      · have ga : ¬(Good (A ∪ B) (lab A B C u c) ∧ Agree (A ∪ B) n (lab A B C u c)) := fun q => a q.2
        rw [if_neg ga]
        funext σ
        rw [Pi.mul_apply, if_neg a, mul_zero, mul_zero]; rfl
    · have ga : ¬(Good (A ∪ B) (lab A B C u c) ∧ Agree (A ∪ B) n (lab A B C u c)) := fun q => g q.1
      rw [if_neg g, if_neg ga]
  rw [sum_congr rfl fun u _ => sum_congr rfl fun c _ => term u c]
  by_cases g : Good (A ∪ B) n
  · have a0 : ∀ s ∈ legs (A ∪ B), lab A B C (fun s => n s.1) (fun s => n s.1) s = n s := fun s hs => by
      by_cases q : s ∈ sh C B
      · rw [lab, put_in q]
      · rw [lab, put_out q, lu, put_in (show s ∈ WW A B C from mem_sdiff.2 ⟨hs, q⟩)]
    rw [Finset.sum_eq_single (fun s => n s.1), Finset.sum_eq_single (fun s => n s.1),
      if_pos ⟨(good_congr a0).2 g, fun s hs => (a0 s hs).symm⟩]
    · intro c _ hc
      refine if_neg fun q => hc (funext fun ⟨s, hs⟩ => ?_)
      have := q.2 s (t.leg hs).2.2
      rw [lab, put_in hs] at this; exact this.symm
    · exact fun q => absurd (mem_univ _) q
    · intro u _ hu
      refine sum_eq_zero fun c _ => if_neg fun q => hu (funext fun ⟨s, hs⟩ => ?_)
      have := q.2 s (mem_sdiff.1 hs).1
      rw [lab, put_out (mem_sdiff.1 hs).2, lu, put_in hs] at this; exact this.symm
    · exact fun q => absurd (mem_univ _) q
  · have z : (fun σ => Vc (A ∪ B) n σ * β σ) = 0 := by
      funext σ
      change (V (A ∪ B) n σ : ℂ) * β σ = 0
      rw [V_bad g, Int.cast_zero, zero_mul]
    rw [z]
    exact sum_eq_zero fun u _ => sum_eq_zero fun c _ => ite_self _

/-- the value of the slice functional on the span of `Y = C ∪ B` -/
theorem Phi_Y (t : Three A B C s₀) {u : ↥(WW A B C) → Option (Fin 2)} {c : ↥(sh C B) → Option (Fin 2)}
    (g : Good (A ∪ B) (lab A B C u c)) (n : Label) {β : Fn} (hβ : Free (C ∪ B) β) (σ : Site → Fin 2) :
    Free B (fun ρ => β (mrg (A ∪ B) ρ σ)) ∧
    ((∀ s ∈ legs B, s ∉ sh A B → s ∉ sh C B → n s = lu A B C u s) →
      Phi (A ∪ B) (dual A B s₀ (lab A B C u c)) (fun σ => Vc (C ∪ B) n σ * β σ) σ =
      (V C (put (sh C B) n (flp c)) (putS (sh C B) σ c) : ℂ) *
        dual A B s₀ (lab A B C u c) (fun ρ => Vc B (put (sh C B) n c) ρ * β (mrg (A ∪ B) ρ σ))) ∧
    ((¬∀ s ∈ legs B, s ∉ sh A B → s ∉ sh C B → n s = lu A B C u s) →
      Phi (A ∪ B) (dual A B s₀ (lab A B C u c)) (fun σ => Vc (C ∪ B) n σ * β σ) σ = 0) := by
  have fB : Free B (fun ρ => β (mrg (A ∪ B) ρ σ)) := fun ρ ρ' h => hβ _ _ fun s hs => by
    unfold mrg
    split_ifs
    · exact h s fun q => hs (by rw [sites_union]; exact mem_union_right _ q)
    · rfl
  have e : Phi (A ∪ B) (dual A B s₀ (lab A B C u c)) (fun σ => Vc (C ∪ B) n σ * β σ) σ =
      ∑ c' : ↥(sh C B) → Option (Fin 2), (V C (put (sh C B) n (flp c')) (putS (sh C B) σ c') : ℂ) *
        dual A B s₀ (lab A B C u c) (fun ρ => Vc B (put (sh C B) n c') ρ * β (mrg (A ∪ B) ρ σ)) := by
    change dual A B s₀ (lab A B C u c) (fun ρ => Vc (C ∪ B) n (mrg (A ∪ B) ρ σ) * β (mrg (A ∪ B) ρ σ)) = _
    have e : (fun ρ => Vc (C ∪ B) n (mrg (A ∪ B) ρ σ) * β (mrg (A ∪ B) ρ σ)) =
        ∑ c' : ↥(sh C B) → Option (Fin 2), (V C (put (sh C B) n (flp c')) (putS (sh C B) σ c') : ℂ) •
          fun ρ => Vc B (put (sh C B) n c') ρ * β (mrg (A ∪ B) ρ σ) := by
      funext ρ
      rw [Vc_glue' t.cb rfl n, Finset.sum_apply, Finset.sum_apply, sum_mul]
      refine sum_congr rfl fun c' _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      have e1 : Vc B (put (sh C B) n c') (mrg (A ∪ B) ρ σ) = Vc B (put (sh C B) n c') ρ :=
        congrArg (Int.cast : ℤ → ℂ) (V_on _ fun s hs => if_pos (by rw [sites_union]; exact mem_union_right _ hs))
      have e2 : (V C (put (sh C B) n (flp c')) (putS (sh C B) (mrg (A ∪ B) ρ σ) c') : ℂ) =
          V C (put (sh C B) n (flp c')) (putS (sh C B) σ c') :=
        congrArg (Int.cast : ℤ → ℂ) (V_on _ fun s hs => by
          by_cases q : s ∈ sh C B
          · rw [putS_in q, putS_in q]
          · rw [putS_out q, putS_out q]
            refine if_neg fun h => ?_
            rw [sites_union] at h
            rcases mem_union.1 h with h | h
            · exact t.ac s h hs
            · exact q (mem_inter.2 ⟨hs, h⟩))
      rw [e1, e2]; ring
    rw [e, map_sum]
    exact sum_congr rfl fun c' _ => by rw [map_smul, smul_eq_mul]
  have z : ∀ c' : ↥(sh C B) → Option (Fin 2), ¬((∀ s ∈ legs B, s ∉ sh A B → s ∉ sh C B → n s = lu A B C u s) ∧ c' = c) →
      dual A B s₀ (lab A B C u c) (fun ρ => Vc B (put (sh C B) n c') ρ * β (mrg (A ∪ B) ρ σ)) = 0 := by
    intro c' h
    refine dual_zero t.ab t.iB t.h0 g _ fB fun q => h ⟨fun s hs h1 h2 => ?_, funext fun ⟨s, hs⟩ => ?_⟩
    · have := q s hs h1; rwa [lab, put_out h2, put_out h2] at this
    · have := q s (t.leg hs).2.1 fun k => (t.leg hs).1 (mem_inter.1 k).1
      rwa [lab, put_in hs, put_in hs] at this
  refine ⟨fB, fun hE => ?_, fun hE => ?_⟩
  · rw [e, Finset.sum_eq_single c]
    · exact fun c' _ hc => by rw [z c' fun q => hc q.2, mul_zero]
    · exact fun q => absurd (mem_univ _) q
  · rw [e]; exact sum_eq_zero fun c' _ => by rw [z c' fun q => hE q.1, mul_zero]

/-- `QQ` maps the span of `Y` into the span of the union -/
theorem QQ_mem (t : Three A B C s₀) {f : Fn} (hf : f ∈ GG (C ∪ B)) : QQ A B C s₀ f ∈ GG (C ∪ (A ∪ B)) := by
  have key : GG (C ∪ B) ≤ (GG (C ∪ (A ∪ B))).comap (QQ A B C s₀) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨n, β, hβ, rfl⟩
    change QQ A B C s₀ (fun σ => Vc (C ∪ B) n σ * β σ) ∈ GG _
    rw [QQ_apply]
    refine Submodule.sum_mem _ fun u _ => ?_
    by_cases ex : (∃ c, Good (A ∪ B) (lab A B C u c)) ∧ ∀ s ∈ legs B, s ∉ sh A B → s ∉ sh C B → n s = lu A B C u s
    · obtain ⟨⟨c₁, g₁⟩, hE⟩ := ex
      have hS : sh C B = sh C (A ∪ B) := by
        ext s
        rw [sh, sh, mem_inter, mem_inter, sites_union, mem_union]
        exact ⟨fun h => ⟨h.1, Or.inr h.2⟩, fun h => ⟨h.1, h.2.resolve_left fun q => t.ac s q h.1⟩⟩
      have inner : (∑ c : ↥(sh C B) → Option (Fin 2), if Good (A ∪ B) (lab A B C u c) then
          Vc (A ∪ B) (lab A B C u c) * Phi (A ∪ B) (dual A B s₀ (lab A B C u c)) (fun σ => Vc (C ∪ B) n σ * β σ) else 0) =
          fun σ => Vc (C ∪ (A ∪ B)) (fun s => if s ∈ sites C then n s else lu A B C u s) σ *
            dual A B s₀ (lab A B C u c₁) (fun ρ => Vc B (put (sh C B) n c₁) ρ * β (mrg (A ∪ B) ρ σ)) := by
        funext σ
        rw [Finset.sum_apply, Vc_glue' t.cx hS, Finset.sum_apply, sum_mul]
        refine sum_congr rfl fun c _ => ?_
        have e2 : Vc (A ∪ B) (put (sh C B) (fun s => if s ∈ sites C then n s else lu A B C u s) c) σ = Vc (A ∪ B) (lab A B C u c) σ :=
          congrArg (Int.cast : ℤ → ℂ) (V_congr (fun s hs => by
            by_cases q : s ∈ sh C B
            · rw [lab, put_in q, put_in q]
            · rw [lab, put_out q, put_out q]
              refine if_neg fun h => q ?_
              rw [hS]; exact mem_inter.2 ⟨h, (mem_filter.1 hs).1⟩) σ)
        have e3 : (V C (put (sh C B) (fun s => if s ∈ sites C then n s else lu A B C u s) (flp c)) (putS (sh C B) σ c) : ℂ) =
            V C (put (sh C B) n (flp c)) (putS (sh C B) σ c) :=
          congrArg (Int.cast : ℤ → ℂ) (V_congr (fun s hs => by
            by_cases q : s ∈ sh C B
            · rw [put_in q, put_in q]
            · rw [put_out q, put_out q]; exact if_pos (mem_filter.1 hs).1) _)
        rw [e2, e3]
        by_cases g : Good (A ∪ B) (lab A B C u c)
        · obtain ⟨fB, h1, _⟩ := Phi_Y t g n hβ σ
          have hb : ∀ c : ↥(sh C B) → Option (Fin 2), ∀ s ∈ legs B, s ∉ sh A B → put (sh C B) n c s = lab A B C u c s := fun c s hs h => by
            by_cases q : s ∈ sh C B
            · rw [lab, put_in q, put_in q]
            · rw [lab, put_out q, put_out q]; exact hE s hs h q
          have e1 := dual_congr (b := put (sh C B) n c) (b' := put (sh C B) n c₁) t.ab t.iB t.h0 g g₁ fB
            (fun s hs _ => by
              have q : s ∉ sh C B := fun q => (t.leg q).1 (mem_filter.1 hs).1
              rw [lab, lab, put_out q, put_out q]) (hb c) (hb c₁)
            (fun s hs => by
              have q : s ∉ sh C B := fun q => (t.leg q).1 (mem_inter.1 hs).1
              rw [put_out q, put_out q])
          rw [if_pos g, Pi.mul_apply, h1 hE, e1]; ring
        · rw [if_neg g, Vc, V_bad g]; simp
      rw [inner]
      refine GG_mem _ fun σ σ' h => ?_
      have : (fun ρ => Vc B (put (sh C B) n c₁) ρ * β (mrg (A ∪ B) ρ σ)) = fun ρ => Vc B (put (sh C B) n c₁) ρ * β (mrg (A ∪ B) ρ σ') := by
        funext ρ
        rw [hβ (mrg (A ∪ B) ρ σ) (mrg (A ∪ B) ρ σ') fun s hs => ?_]
        unfold mrg
        split_ifs with q
        · rfl
        · refine h s fun k => ?_
          rw [sites_union] at k hs
          rcases mem_union.1 k with k | k
          · exact hs (mem_union_left _ k)
          · exact q k
      rw [this]
    · have : ∀ c : ↥(sh C B) → Option (Fin 2), (if Good (A ∪ B) (lab A B C u c) then Vc (A ∪ B) (lab A B C u c) *
          Phi (A ∪ B) (dual A B s₀ (lab A B C u c)) (fun σ => Vc (C ∪ B) n σ * β σ) else 0) = 0 := fun c => by
        by_cases g : Good (A ∪ B) (lab A B C u c)
        · rw [if_pos g]
          funext σ
          rw [Pi.mul_apply, (Phi_Y t g n hβ σ).2.2 fun hE => ex ⟨⟨c, g⟩, hE⟩, mul_zero]; rfl
        · rw [if_neg g]
      rw [sum_congr rfl fun c _ => this c, sum_const_zero]
      exact Submodule.zero_mem _
  exact key hf

/-- **The intersection property.** -/
theorem inter (t : Three A B C s₀) : GG (A ∪ B) ⊓ GG (C ∪ B) ≤ GG (C ∪ (A ∪ B)) := fun f hf => by
  rw [← QQ_id t hf.1]; exact QQ_mem t hf.2
end Inter
#print axioms inter
end KagomeGap.Kagome
