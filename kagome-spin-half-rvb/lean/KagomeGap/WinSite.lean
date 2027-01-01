import KagomeGap.WinAmp

/-! **One step at a time**. `tens_turn`: the tensor of the certificate, read from any side and in any sense, is `tZ` times a factor at every used end;
for the mirror image the factor has the square `-1/√2`. `prod_ends`: a product over the sides of the triangles is a product over the steps. `Ps_*`: the factor `Ps` of a step of each kind. -/

namespace KagomeGap.Kagome
open Finset KagomeFront

def gp (γ : ℂ) (j : Fin 3) : ℂ := if j = 0 then 1 else γ

theorem tZ_use : ∀ α : Fin 3 → Fin 3, ((∀ k, α k = 0) ∧ tZ α = 1) ∨ (¬(∀ k, α k = 0) ∧ (tZ α = 0 ∨ (univ.filter fun k => ¬α k = 0).card = 2)) := by decide +kernel
theorem tZ_cyc : ∀ (c : Fin 3) (α : Fin 3 → Fin 3), tZ (fun k => α (k + c)) = tZ α ∧ ((∀ k, α (k + c) = 0) ↔ ∀ k, α k = 0) := by decide +kernel
theorem tZ_rev : ∀ (c : Fin 3) (α : Fin 3 → Fin 3), tZ (fun k => α (c - k)) = 2 * (if ∀ k, α k = 0 then 1 else 0) - tZ α ∧ ((∀ k, α (c - k) = 0) ↔ ∀ k, α k = 0) := by decide +kernel

theorem tens_tZ (α : Fin 3 → Fin 3) : tens α = (if ∀ k, α k = 0 then 1 else 0) + 1 / √2 * ((tZ α : ℝ) - if ∀ k, α k = 0 then 1 else 0) := by
  have a : (tZ α : ℝ) - (if ∀ k, α k = 0 then 1 else 0) = ∑ k : Fin 3, if α k = 0 then (if α (k + 1) = 1 ∧ α (k + 2) = 2 then 1 else if α (k + 1) = 2 ∧ α (k + 2) = 1 then -1 else 0) else 0 := by
    unfold tZ; push_cast; ring
  rw [a, mul_sum]; unfold tens
  refine congrArg₂ _ rfl (sum_congr rfl fun k _ => ?_)
  split_ifs <;> ring

/-- the way in which the sides of a triangle go over: a turn, or a turn with a mirror image -/
def Sense (rev : Bool) (π : Fin 3 → Fin 3) : Prop := ∃ c, ∀ k, π k = if rev = true then c - k else k + c

theorem tens_turn {rev : Bool} {π : Fin 3 → Fin 3} (hπ : Sense rev π) {γ : ℂ} (h : γ * γ = (((if rev = true then -1 else 1) * (1 / √2) : ℝ) : ℂ)) (α : Fin 3 → Fin 3) :
    ((tens fun k => α (π k) : ℝ) : ℂ) = (tZ α : ℂ) * ∏ k, gp γ (α k) := by
  obtain ⟨c, hc⟩ := hπ
  have key : (tens fun k => α (π k)) = (if ∀ k, α k = 0 then 1 else 0) + ((if rev = true then -1 else 1) * (1 / √2)) * ((tZ α : ℝ) - if ∀ k, α k = 0 then 1 else 0) := by
    cases rev
    · have e : (fun k => α (π k)) = fun k => α (k + c) := funext fun k => by rw [hc k]; rfl
      have e0 : (∀ k, α (π k) = 0) ↔ ∀ k, α k = 0 := (forall_congr' fun k => by rw [hc k]; exact Iff.rfl).trans (tZ_cyc c α).2
      rw [tens_tZ, if_congr e0 rfl rfl, e, (tZ_cyc c α).1]; simp
    · have e : (fun k => α (π k)) = fun k => α (c - k) := funext fun k => by rw [hc k]; rfl
      have e0 : (∀ k, α (π k) = 0) ↔ ∀ k, α k = 0 := (forall_congr' fun k => by rw [hc k]; exact Iff.rfl).trans (tZ_rev c α).2
      rw [tens_tZ, if_congr e0 rfl rfl, e, (tZ_rev c α).1]; push_cast; simp only [if_true]; ring
  rw [key]
  rcases tZ_use α with ⟨a, b⟩ | ⟨a, b⟩
  · rw [if_pos a, b, prod_congr rfl fun k _ => show gp γ (α k) = 1 from if_pos (a k)]; simp
  · rw [if_neg a]
    rcases b with b | b
    · rw [b]; simp
    · have p : ∏ k, gp γ (α k) = γ * γ := by unfold gp; rw [prod_ite, prod_const_one, prod_const, b, one_mul, sq]
      rw [p, h]; push_cast; ring

theorem prod_ends {T : Finset Tri} {R : Type*} [CommMonoid R] (f : ↥T → Fin 3 → R) :
    ∏ t, ∏ k, f t k = ∏ s : ↥(sites T), ∏ b, (if h : nb s.1 b ∈ T then f ⟨nb s.1 b, h⟩ (ix s.1 b) else 1) := by
  rw [← Fintype.prod_prod_type', ← Fintype.prod_prod_type']
  refine Fintype.prod_of_injective (fun p : ↥T × Fin 3 => ((⟨p.1.1.side p.2, mem_biUnion.2 ⟨p.1.1, p.1.2, mem_image.2 ⟨p.2, mem_univ _, rfl⟩⟩⟩, p.1.1.up) : ↥(sites T) × Bool)) ?_ _ _ ?_ ?_
  · rintro ⟨⟨t, ht⟩, k⟩ ⟨⟨t', ht'⟩, k'⟩ h
    have h1 : t.side k = t'.side k' := congrArg (fun u : ↥(sites T) × Bool => u.1.1) h
    have h2 : t.up = t'.up := congrArg Prod.snd h
    obtain ⟨e1, e2⟩ := (side_iff t k _).1 h1
    obtain ⟨e3, e4⟩ := (side_iff t' k' _).1 rfl
    rw [h2] at e1 e2
    exact Prod.ext (Subtype.ext (e1.trans e3.symm)) (e2.trans e4.symm)
  · rintro ⟨⟨s, hs⟩, b⟩ h
    refine dif_neg fun k => h ⟨(⟨nb s b, k⟩, ix s b), ?_⟩
    exact Prod.ext (Subtype.ext (nb_side s b)) (nb_up s b)
  · rintro ⟨⟨t, ht⟩, k⟩
    obtain ⟨e1, e2⟩ := (side_iff t k (t.side k)).1 rfl
    have h : nb (t.side k) t.up ∈ T := by rw [← e1]; exact ht
    dsimp only
    rw [dif_pos h, ← e2]
    exact congrArg (fun u => f u k) (Subtype.ext e1)

/-! ### The factor of one step -/

/-- `Th` with truth values in place of the sets: `m` the step is cut, `n₁`, `n₀` its two triangles are there -/
def tb (m n₁ n₀ : Bool) (l : Option (Fin 2)) (A : Bool → Fin 3) (p : Bool → Bool) (σ : Bool → Fin 2) : Bool :=
  decide ((xor n₁ n₀ = true → l = none ∨ l = some (σ true)) ∧ (∀ b, A b = 0 ∨ A b = (σ b).succ) ∧
    if m = true then ∀ b, (if A b = 0 then 0 else 1) = (if (p b && (if b = true then n₁ else n₀)) = true then 1 else 0) else (if A true = 0 then 0 else 1) + (if A false = 0 then 0 else 1) = if xor n₁ n₀ = true ∧ l ≠ none then 0 else 1)
def cb (m n₁ n₀ : Bool) (l l' : Option (Fin 2)) (A B : Bool → Fin 3) (x : (Bool → Bool) × (Bool → Fin 2)) : Bool :=
  (m || (x.1 true && x.1 false && decide (x.2 true = x.2 false))) && tb m n₁ n₀ l A x.1 x.2 && tb m n₁ n₀ l' B x.1 x.2
/-- the number of cut ends in `T` that are not used -/
def un (m n₁ n₀ : Bool) (p : Bool → Bool) : ℕ := (if (m && n₁ && !p true) = true then 1 else 0) + if (m && n₀ && !p false) = true then 1 else 0
def cf (m n₁ n₀ : Bool) (l l' : Option (Fin 2)) (A B : Bool → Fin 3) (i : Fin 3) : ℕ := (univ.filter fun x => cb m n₁ n₀ l l' A B x = true ∧ un m n₁ n₀ x.1 = i.val).card

theorem un_lt : ∀ m n₁ n₀ p, un m n₁ n₀ p < 3 := by decide

theorem Ps_cf {r : ℝ} {T : Finset Tri} {M : Finset Site} {s : Site} (hs : s ∈ sites T) (l l' : Option (Fin 2)) (A B : Bool → Fin 3) :
    Ps r T M s l l' A B = ∑ i : Fin 3, (cf (decide (s ∈ M)) (decide (nb s true ∈ T)) (decide (nb s false ∈ T)) l l' A B i : ℝ) * r ^ i.val := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, m = decide (s ∈ M) := ⟨_, rfl⟩
  obtain ⟨n₁, h1⟩ : ∃ n, n = decide (nb s true ∈ T) := ⟨_, rfl⟩
  obtain ⟨n₀, h0⟩ : ∃ n, n = decide (nb s false ∈ T) := ⟨_, rfl⟩
  have nn : ∀ b, decide (nb s b ∈ T) = if b = true then n₁ else n₀ := fun b => by cases b <;> simp [h1, h0]
  have dg : deg T s = 1 ↔ xor n₁ n₀ = true := by
    rw [deg_eq, h1, h0]; by_cases a : nb s true ∈ T <;> by_cases b : nb s false ∈ T <;> simp [a, b]
  have lg : s ∈ legs T ↔ xor n₁ n₀ = true := by rw [legs, mem_filter, dg]; exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
  have mm : s ∈ M ↔ m = true := by rw [hm]; exact (decide_eq_true_iff).symm
  have tt : ∀ l (A : Bool → Fin 3) p σ, Th T M l s A (fun b => p b && decide (nb s b ∈ T)) σ ↔ tb m n₁ n₀ l A p σ = true := fun l A p σ => by
    unfold Th tb; rw [decide_eq_true_iff]
    simp only [lg, dg, nn, mm]
  rw [← hm, ← h1, ← h0]
  have step : ∀ x : (Bool → Bool) × (Bool → Fin 2), (if (s ∉ M → (∀ b, x.1 b = true) ∧ x.2 true = x.2 false) ∧ Th T M l s A (fun b => x.1 b && decide (nb s b ∈ T)) x.2 ∧ Th T M l' s B (fun b => x.1 b && decide (nb s b ∈ T)) x.2 then
      ∏ b, (if ow M T s b then (if x.1 b then 1 else r) else 1) else 0) = ∑ i : Fin 3, (if cb m n₁ n₀ l l' A B x = true ∧ un m n₁ n₀ x.1 = i.val then 1 else 0) * r ^ i.val := fun x => by
    have c1 : ((s ∉ M → (∀ b, x.1 b = true) ∧ x.2 true = x.2 false) ∧ Th T M l s A (fun b => x.1 b && decide (nb s b ∈ T)) x.2 ∧ Th T M l' s B (fun b => x.1 b && decide (nb s b ∈ T)) x.2) ↔ cb m n₁ n₀ l l' A B x = true := by
      rw [tt, tt, mm]; unfold cb
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, Bool.forall_bool]
      tauto
    by_cases c : cb m n₁ n₀ l l' A B x = true
    · rw [if_pos (c1.2 c), sum_eq_single (⟨un m n₁ n₀ x.1, un_lt _ _ _ _⟩ : Fin 3)]
      · rw [if_pos ⟨c, rfl⟩, one_mul, Fintype.prod_bool]
        have tr : s ∉ M → ∀ b, x.1 b = true := fun h => ((c1.2 c).1 h).1
        have o : ∀ b, (if ow M T s b then (if x.1 b = true then (1 : ℝ) else r) else 1) = r ^ (if (m && (if b = true then n₁ else n₀) && !x.1 b) = true then 1 else 0) := fun b => by
          rw [← nn b]; unfold ow
          by_cases k : s ∈ M
          · have k' := mm.1 k
            by_cases n : nb s b ∈ T <;> cases x.1 b <;> simp [k, k', n, hs]
          · have k' : m = false := by rw [hm]; exact decide_eq_false k
            simp [k, k', hs, tr k b]
        rw [o true, o false, ← pow_add]; rfl
      · intro i _ hi; rw [if_neg fun h => hi (Fin.ext h.2.symm), zero_mul]
      · intro h; exact absurd (mem_univ _) h
    · rw [if_neg fun h => c (c1.1 h)]
      exact (sum_eq_zero fun i _ => by rw [if_neg fun h => c h.1, zero_mul]).symm
  unfold Ps
  rw [← Fintype.sum_prod_type', sum_congr rfl fun x _ => step x, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul, cf, card_filter]; push_cast; rfl

/-- `gee` with values in `ℕ` -/
def geN (a b a' b' : Fin 3) : ℕ := (if a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 then 1 else 0) * (if a' = 0 ∧ b' = 1 ∨ a' = 1 ∧ b' = 0 then 1 else 0) +
  (if a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0 then 1 else 0) * (if a' = 0 ∧ b' = 2 ∨ a' = 2 ∧ b' = 0 then 1 else 0)
theorem geN_gee (a b a' b' : Fin 3) : (geN a b a' b' : ℝ) = gee a b a' b' := by unfold geN gee gs; push_cast; rfl
/-- label of a leg in `form`: `0` the window uses the spin -/
def cd (l : Option (Fin 2)) : Fin 3 := match l with
  | none => 0
  | some i => i.succ

#print axioms tens_turn
#print axioms prod_ends
#print axioms Ps_cf
end KagomeGap.Kagome
