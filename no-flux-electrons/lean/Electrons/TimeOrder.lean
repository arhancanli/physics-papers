/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.SortedTrace

/-!
# The product over the blocks in `SS` is a product over the micro-steps, in the order of time

`Rho_path`: `∏_x path_x = ∏_n ∏_x (1 + ∑ ℓ) γ_n · ∏ fS`.  `ss_read`: for every choice of storage letters `z`
`Tr [ letters · ∏_x path_x ] = ± Tr [ ∏_n ∏_x Q_{n,x} γ_n · ∏ fS ]`, electron operators sorted by time: the reading of `SS` as the sorted exponential.
-/

open Matrix Finset

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section rearrange
variable {Λ A₀ K J : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype K] [LinearOrder K] [Fintype J] [LinearOrder J]
  (ω : J → A₀ → ℝ) (γ : K → FreeAlgebra ℝ (A₀ × A₀))

/-- The letters are those of `Electrons/Storage.lean`. -/
theorem bS_m (n : K) (x : Λ) (j : J) : bS (A₀ := A₀) (n, x) (toLex (j, false)) = bm st x (n, j) := rfl
theorem bS_p (n : K) (x : Λ) (j : J) : bS (A₀ := A₀) (n, x) (toLex (j, true)) = bp st x (n, j) := rfl

theorem steps_nodup : (steps K Λ).Nodup := by
  have h1 : ((univ : Finset K).sort (· ≤ ·)).Nodup := by first | exact Finset.sort_nodup _ _ | exact Finset.nodup_sort _ _ | simp
  exact h1.product (nodup_toList (univ : Finset Λ))

theorem blk_load (x : Λ) (n : K) (j : J) : blk (cB x) (load (ω j) ((n, j) : K × J))
    = lS (A₀ := A₀) ω (n, x) (toLex (j, true)) + lS ω (n, x) (toLex (j, false)) := by
  have h1 : blk (cB x) (load (ω j) ((n, j) : K × J)) = ∑ α, (ω j α : ℂ) • ((cB x (st (n, j) false))ᴴ * cB x (el α) + (cB x (el α))ᴴ * cB x (st (n, j) true)) := by
    unfold load
    rw [map_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [map_smul, map_add, coe_smul']
    unfold blk; rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
  have h2 : lS (A₀ := A₀) ω (n, x) (toLex (j, true)) = ob ω x j true * wl (sm x (n, j) true) false := rfl
  have h3 : lS (A₀ := A₀) ω (n, x) (toLex (j, false)) = wl (sm x (n, j) false) true * ob ω x j false := rfl
  rw [h1, h2, h3]
  unfold ob
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun α _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, ← smul_add, add_comm]; rfl

theorem blk_step (x : Λ) (n : K) : blk (cB x) ((1 + ∑ j, load (ω j) ((n, j) : K × J)) * emb (γ n)) = MM (lS (A₀ := A₀) ω) (gS γ) (n, x) := by
  rw [map_mul, map_add, map_one, map_sum]
  unfold MM
  have h1 : ∑ s, lS (A₀ := A₀) ω (n, x) s = ∑ j, blk (cB x) (load (ω j) ((n, j) : K × J)) := by
    rw [← Equiv.sum_comp (toLex : J × Bool ≃ J ×ₗ Bool), Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool, blk_load]
  rw [h1]; rfl

theorem blk_fil (x : Λ) (k : K × J) : blk (cB x) (fil (A₀ := A₀) k) = f1 x k := by
  unfold fil; rw [map_mul, map_sub, map_one]; unfold blk; rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]; rfl

theorem absorb_list {α m : Type} [Fintype m] [DecidableEq m] (l : List α) (g : α → Matrix m m ℂ) {Φ : Matrix m m ℂ} (h : ∀ a, g a * Φ = Φ) :
    (l.map g).prod * Φ = Φ := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons, mul_assoc, ih, h]

theorem absorb_list' {α m : Type} [Fintype m] [DecidableEq m] (l : List α) (g : α → Matrix m m ℂ) (hc : ∀ a b, Commute (g a) (g b)) (hi : ∀ a, g a * g a = g a) :
    (l.map g).prod * (l.map g).prod = (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 : Commute (g a) (l.map g).prod := comm_list' g l fun b _ => hc a b
    rw [List.map_cons, List.prod_cons]
    calc g a * (l.map g).prod * (g a * (l.map g).prod) = g a * ((l.map g).prod * g a) * (l.map g).prod := by simp only [mul_assoc]
      _ = (g a * g a) * ((l.map g).prod * (l.map g).prod) := by rw [← h1.eq]; simp only [mul_assoc]
      _ = _ := by rw [hi, ih]

/-- All projections: the same product in two orders. -/
theorem fil_prod : ((univ : Finset Λ).toList.map fun x => ((univ : Finset (K × J)).toList.map fun k => f1 (A₀ := A₀) x k).prod).prod
    = ((steps K Λ).map (fS (A₀ := A₀) (J := J))).prod := by
  have e1 := flat (univ : Finset Λ).toList (univ : Finset (K × J)).toList fun y : Λ × (K × J) => f1 (A₀ := A₀) y.1 y.2
  have e2 := flat (steps K Λ) (univ : Finset J).toList fun y : (K × Λ) × J => f1 (A₀ := A₀) y.1.2 (y.1.1, y.2)
  have e2' : ((steps K Λ).map (fS (A₀ := A₀) (J := J))).prod = ((steps K Λ).map fun a => ((univ : Finset J).toList.map fun b => f1 (A₀ := A₀) a.2 (a.1, b)).prod).prod := rfl
  rw [e2', ← e2, ← e1]
  set l1 := (univ : Finset Λ).toList.flatMap fun a => (univ : Finset (K × J)).toList.map fun b => (a, b)
  set l2 := (steps K Λ).flatMap fun a => (univ : Finset J).toList.map fun b => (a, b)
  have m1 : ∀ y, y ∈ l1 := fun y => List.mem_flatMap.2 ⟨y.1, mem_toList.2 (mem_univ _), List.mem_map.2 ⟨y.2, mem_toList.2 (mem_univ _), rfl⟩⟩
  have m0 : ∀ i, i ∈ steps K Λ := fun i => List.mem_flatMap.2 ⟨i.1, (mem_sort _).2 (mem_univ _), List.mem_map.2 ⟨i.2, mem_toList.2 (mem_univ _), rfl⟩⟩
  have m2 : ∀ y, y ∈ l2 := fun y => List.mem_flatMap.2 ⟨y.1, m0 _, List.mem_map.2 ⟨y.2, mem_toList.2 (mem_univ _), rfl⟩⟩
  have a1 : ∀ y : Λ × (K × J), f1 (A₀ := A₀) y.1 y.2 * (l1.map fun y => f1 (A₀ := A₀) y.1 y.2).prod = (l1.map fun y => f1 (A₀ := A₀) y.1 y.2).prod := fun y =>
    absorb l1 (fun y : Λ × (K × J) => f1 (A₀ := A₀) y.1 y.2) (fun a b => f1_f1 a.1 b.1 a.2 b.2) (fun a => f1_sq a.1 a.2) (m1 y)
  have a2 : ∀ y : (K × Λ) × J, f1 (A₀ := A₀) y.1.2 (y.1.1, y.2) * (l2.map fun y => f1 (A₀ := A₀) y.1.2 (y.1.1, y.2)).prod
      = (l2.map fun y => f1 (A₀ := A₀) y.1.2 (y.1.1, y.2)).prod := fun y =>
    absorb l2 (fun y : (K × Λ) × J => f1 (A₀ := A₀) y.1.2 (y.1.1, y.2)) (fun a b => f1_f1 _ _ _ _) (fun a => f1_sq _ _) (m2 y)
  have c := absorb_list l1 (fun y : Λ × (K × J) => f1 (A₀ := A₀) y.1 y.2) fun y => a2 ((y.2.1, y.1), y.2.2)
  have c' := absorb_list l2 (fun y : (K × Λ) × J => f1 (A₀ := A₀) y.1.2 (y.1.1, y.2)) fun y => a1 (y.1.2, (y.1.1, y.2))
  have hc : Commute (l1.map fun y : Λ × (K × J) => f1 (A₀ := A₀) y.1 y.2).prod (l2.map fun y : (K × Λ) × J => f1 (A₀ := A₀) y.1.2 (y.1.1, y.2)).prod :=
    comm_list' _ _ fun y _ => (comm_list' _ _ fun y' _ => f1_f1 _ _ _ _).symm
  rw [← c', ← hc.eq, c]

theorem Rho_path : Rho Λ (path γ ω) = ((steps K Λ).map (MM (lS (A₀ := A₀) ω) (gS γ))).prod * ((steps K Λ).map fS).prod := by
  set κ1 := (((univ : Finset K).sort (· ≤ ·)).map fun n => (1 + ∑ j, load (ω j) ((n, j) : K × J)) * emb (γ n)).prod with h1
  set κ2 := ((univ : Finset (K × J)).toList.map (fil (A₀ := A₀))).prod with h2
  have e0 : Rho Λ (path γ ω) = ((univ : Finset Λ).toList.map fun x => blk (cB x) κ1 * blk (cB x) κ2).prod := by
    unfold Rho; congr 1
    exact List.map_congr_left fun x _ => map_mul _ _ _
  have e1 : ∀ x : Λ, blk (cB x) κ1 = (((univ : Finset K).sort (· ≤ ·)).map fun n => MM (lS (A₀ := A₀) ω) (gS γ) (n, x)).prod := fun x => by
    rw [h1, map_list_prod, List.map_map]; congr 1
    exact List.map_congr_left fun n _ => blk_step ω γ x n
  have e2 : ∀ x : Λ, blk (cB x) κ2 = ((univ : Finset (K × J)).toList.map fun k => f1 (A₀ := A₀) x k).prod := fun x => by
    rw [h2, map_list_prod, List.map_map]; congr 1
    exact List.map_congr_left fun k _ => blk_fil x k
  rw [e0, mul_split _ (nodup_toList _) _ _ fun x x' h => blk_comm h _ _, ← fil_prod]
  congr 1
  · simp only [e1]
    rw [prod_swap _ (nodup_toList _) _ (fun x n => MM (lS (A₀ := A₀) ω) (gS γ) (n, x)) fun x x' n n' h => by
      rw [← blk_step ω γ x n, ← blk_step ω γ x' n']; exact blk_comm h _ _]
    exact (flat _ _ fun i : K × Λ => MM (lS (A₀ := A₀) ω) (gS γ) i).symm
  · simp only [e2]

/-- **What `SS` contains of the electrons**: for every choice `z` of storage letters, the trace with these letters is, up to the sign of the reversal of the
letters, the trace of electron operators sorted by time (`Qo`: `a_j` for the letter `(j,-)`, `-a_j*` for `(j,+)`, `0` for two letters in one block and step). -/
theorem ss_read (z : K × Λ → Finset (J ×ₗ Bool)) : trace (BL bS z (steps K Λ) * Rho Λ (path γ ω))
    = (-1 : ℂ) ^ Nat.choose ((steps K Λ).map fun i => (z i).card).sum 2
      * trace (((steps K Λ).map fun i => Qo (qS (A₀ := A₀) ω) i (z i) * gS γ i).prod * ((steps K Λ).map fS).prod) := by
  have hF : ((steps K Λ).map (fS (Λ := Λ) (A₀ := A₀) (J := J))).prod * ((steps K Λ).map fS).prod = ((steps K Λ).map fS).prod := by
    have st := storage (Λ := Λ) (ω := ω) (γ := γ)
    exact absorb_list' (steps K Λ) fS st.fc st.ff
  rw [← sorted_trace z steps_nodup, Rho_path, mul_assoc ((steps K Λ).map fS).prod, mul_assoc ((steps K Λ).map fS).prod, trace_mul_comm ((steps K Λ).map fS).prod,
    mul_assoc, mul_assoc, hF]
end rearrange
end EF
