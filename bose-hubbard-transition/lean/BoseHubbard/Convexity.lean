/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.Tensor

/-!
# Opposite phases, and strict convexity of the energy in the particle number

`K_φ` is the folded Hamiltonian of two copies in which the hops of `P` carry the phases `e^{iφ}` and those of `M` the opposite phases. Proved here:
1. In the occupation basis of `P` and `M` all off-diagonal elements of `K_0` are `≤ 0`, and those of `K_φ` have at most their size.
2. The states with an even number of `M`-particles: a ground state there has no zero amplitude, so it lies in the sector with `N` particles in each
   copy (`D = N_1 - N_2` vanishes on it).
3. `E_{N+m} + E_{N-m} > 2 E_N` for `1 ≤ m ≤ N` (`BH.convex`): otherwise the part of `ψ_{N+m} ⊗ ψ_{N-m}` with an even number of `M`-particles would be
   a ground state of step 2 with `D² = (2m)²`, hence zero, and then the odd part is zero as well. The exchange of the copies is not used.
4. `K_φ ≥ 2 E_N` on the states with `2N` particles in total (`BH.phase`).
-/

namespace BoseHubbard
open Finset Sum
open scoped ComplexConjugate InnerProductSpace

section nn
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem nn_add {A B : Module.End ℂ (Fock ι)} (hA : Maj A A) (hB : Maj B B) {g : Fock ι} (hg : Dom 0 g) {m}
    (h : co m ((A + B) g) = 0) : co m (A g) = 0 ∧ co m (B g) = 0 := by
  have h1 := hA _ _ hg m
  have h2 := hB _ _ hg m
  have h3 := (norm_nonneg _).trans h1.2
  have h4 := (norm_nonneg _).trans h2.2
  rw [LinearMap.add_apply, map_add] at h
  have h5 := congrArg Complex.re h
  rw [Complex.add_re, Complex.zero_re] at h5
  exact ⟨Complex.ext (by rw [Complex.zero_re]; linarith) h1.1, Complex.ext (by rw [Complex.zero_re]; linarith) h2.1⟩
theorem nn_sum {κ : Type*} {s : Finset κ} {A : κ → Module.End ℂ (Fock ι)} (hA : ∀ k ∈ s, Maj (A k) (A k)) {g : Fock ι}
    (hg : Dom 0 g) {m} (h : co m ((∑ k ∈ s, A k) g) = 0) : ∀ k ∈ s, co m (A k g) = 0 := by
  classical
  intro k hk
  rw [← add_sum_erase _ _ hk] at h
  exact (nn_add (hA k hk) (Maj.sum fun i hi => hA i (mem_of_mem_erase hi)) hg h).1
end nn

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- `2N` particles in total. -/
def T2 (N : ℕ) : Set (Λ ⊕ Λ →₀ ℕ) := {m | nL m + nR m = 2 * N}
/-- `2N` particles in total, an even number of them of the second kind (`M`). -/
def Se (N : ℕ) : Set (Λ ⊕ Λ →₀ ℕ) := {m | nL m + nR m = 2 * N ∧ Even (nR m)}

/-- The parity of the number of `M`-particles. -/
def par : (Λ ⊕ Λ →₀ ℕ) →+ ZMod 2 := ch (Sum.elim (fun _ => 0) (fun _ => 1))
/-- The total number, the difference of the numbers. -/
def sT : Λ ⊕ Λ → ℤ := Sum.elim (fun _ => 1) (fun _ => 1)
def sD : Λ ⊕ Λ → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)

omit [DecidableEq Λ] in
theorem par_eq (m : Λ ⊕ Λ →₀ ℕ) : par m = 0 ↔ Even (nR m) := by
  rw [par, ch_elim, mul_zero, mul_one, zero_add, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
omit [DecidableEq Λ] in
theorem sT_eq (m : Λ ⊕ Λ →₀ ℕ) (N : ℕ) : ch sT m = ((2 * N : ℕ) : ℤ) ↔ nL m + nR m = 2 * N := by
  rw [sT, ch_elim]; push_cast; omega
omit [DecidableEq Λ] in
theorem T2_eq (N : ℕ) : sec (T2 N : Set (Λ ⊕ Λ →₀ ℕ)) = sec {m | ch sT m = ((2 * N : ℕ) : ℤ)} := by
  congr 1; ext m; exact (sT_eq m N).symm
omit [DecidableEq Λ] in
theorem Se_eq (N : ℕ) : sec (Se N : Set (Λ ⊕ Λ →₀ ℕ)) = sec {m | ch sT m = ((2 * N : ℕ) : ℤ)} ⊓ sec {m | par m = 0} := by
  ext f; rw [Submodule.mem_inf]
  refine ⟨fun h => ⟨fun m hm => h m fun h1 => hm ((sT_eq m N).mpr h1.1), fun m hm => h m fun h1 => hm ((par_eq m).mpr h1.2)⟩, ?_⟩
  rintro ⟨h1, h2⟩ m hm
  by_cases h3 : nL m + nR m = 2 * N
  · exact h2 m fun h4 => hm ⟨h3, (par_eq m).mp h4⟩
  · exact h1 m fun h4 => h3 ((sT_eq m N).mp h4)
omit [DecidableEq Λ] in
theorem T2_fin (N : ℕ) : (T2 N : Set (Λ ⊕ Λ →₀ ℕ)).Finite :=
  (finite_total (2 * N)).subset fun m hm => by rw [Set.mem_setOf_eq, Fintype.sum_sum_type]; exact hm

variable (M : BH Λ)

theorem BH.Kz_sh {G : Type*} [AddCommGroup G] {h : (Λ ⊕ Λ →₀ ℕ) →+ G} {a b : G} (ha : ∀ x, h (Finsupp.single (inl x) 1) = a)
    (hb : ∀ x, h (Finsupp.single (inr x) 1) = b) (hab : a + a = b + b) (z) : Sh h 0 (M.Kz z) := by
  have d1 : ∀ x, Sh h a (dF (inl x)) := fun x => (sh_d _).congr (ha x)
  have d2 : ∀ x, Sh h b (dF (inr x)) := fun x => (sh_d _).congr (hb x)
  have c1 : ∀ x, Sh h (-a) (cF (inl x)) := fun x => (sh_c _).congr (by rw [ha])
  have c2 : ∀ x, Sh h (-b) (cF (inr x)) := fun x => (sh_c _).congr (by rw [hb])
  refine Sh.sub (Sh.add (Sh.sum fun x _ => Sh.smul _ (Sh.add (Sh.add ?_ ?_) (Sh.smul _ ?_)))
    (Sh.sum fun x _ => Sh.smul _ (Sh.add ?_ ?_))) (Sh.add (Sh.sum fun x _ => Sh.sum fun y _ => Sh.smul _
      (Sh.add (Sh.smul _ ?_) (Sh.smul _ ?_))) (Sh.sum fun x _ => Sh.smul _ (Sh.add ?_ ?_)))
  · exact ((((d1 x).mul (d1 x)).mul (c1 x)).mul (c1 x)).congr (by abel)
  · exact ((((d2 x).mul (d2 x)).mul (c2 x)).mul (c2 x)).congr (by abel)
  · exact ((((d1 x).mul (d2 x)).mul (c2 x)).mul (c1 x)).congr (by abel)
  · exact ((d1 x).mul (c1 x)).congr (by abel)
  · exact ((d2 x).mul (c2 x)).congr (by abel)
  · exact ((d1 x).mul (c1 y)).congr (by abel)
  · exact ((d2 x).mul (c2 y)).congr (by abel)
  · exact ((((d1 x).mul (d1 x)).mul (c2 x)).mul (c2 x)).congr (by rw [hab]; abel)
  · exact ((((d2 x).mul (d2 x)).mul (c1 x)).mul (c1 x)).congr (by rw [← hab]; abel)

/-- The diagonal elements in the rotated basis. -/
noncomputable def BH.dg (m : Λ ⊕ Λ →₀ ℕ) : ℝ := ∑ x, (M.u x / 4 * (m (inl x) * (m (inl x) - 1) + m (inr x) * (m (inr x) - 1)
  + 4 * (m (inl x) * m (inr x))) + M.w x * (m (inl x) + m (inr x)))

/-- The matrix `B_φ`: minus the off-diagonal part of `K_φ`. -/
noncomputable def BH.Bz (z : Λ → Λ → ℂ) : Module.End ℂ (Two Λ) := FB (cF ∘ inl) (cF ∘ inr) (dF ∘ inl) (dF ∘ inr) M.t M.u z

theorem co_pm (x : Λ) (m) (f : Two Λ) : co m ((dF (inl x) * dF (inr x) * cF (inr x) * cF (inl x) : Module.End ℂ (Two Λ)) f)
    = ((m (inl x) : ℂ) * m (inr x)) * co m f := by
  have h := (fock_ccr (ι := Λ ⊕ Λ))
  have h2 : (cF (inl x) * dF (inr x) : Module.End ℂ (Two Λ)) = dF (inr x) * cF (inl x) := by rw [h.cd, if_neg (by simp), add_zero]
  have h3 : (dF (inl x) * dF (inr x) * cF (inr x) * cF (inl x) : Module.End ℂ (Two Λ))
      = (dF (inl x) * cF (inl x)) * (dF (inr x) * cF (inr x)) := by
    calc _ = dF (inl x) * dF (inr x) * (cF (inr x) * cF (inl x)) := mul_assoc _ _ _
      _ = dF (inl x) * (dF (inr x) * cF (inl x)) * cF (inr x) := by rw [h.cc]; noncomm_ring
      _ = _ := by rw [← h2]; noncomm_ring
  rw [h3]; simp only [Module.End.mul_apply, co_n]; ring

/-- **All off-diagonal elements of `-K_0` are non-negative in the rotated basis** (with `BH.maj_B`): `K_φ = diagonal - B_φ`. -/
theorem BH.split_Kz (z) : Split (M.Kz z) (M.Bz z) M.dg := fun f m => by
  have h1 : co m (FD (cF ∘ inl) (cF ∘ inr) (dF ∘ inl) (dF ∘ inr) M.u M.w f) = (M.dg m : ℂ) * co m f := by
    simp only [FD, LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum, LinearMap.smul_apply, map_smul, Function.comp,
      smul_eq_mul]
    simp only [co_nn, co_pm]
    simp only [Module.End.mul_apply, co_n]
    rw [← sum_add_distrib, BH.dg, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    push_cast; ring
  rw [BH.Kz, LinearMap.sub_apply, map_sub, h1]; rfl

theorem maj_two {z : ℂ} (hz : ‖z‖ ≤ 1) {A B : Module.End ℂ (Two Λ)} (hA : Maj A A) (hB : Maj B B) :
    Maj (z • A + conj z • B) ((1 : ℂ) • A + conj (1 : ℂ) • B) := by
  have := (hA.smul (r := 1) hz).add (hB.smul (r := 1) (z := conj z) (by rwa [Complex.norm_conj]))
  simpa only [map_one, Complex.ofReal_one] using this

theorem maj_real {r : ℝ} (hr : 0 ≤ r) {A B : Module.End ℂ (Two Λ)} (hA : Maj A B) : Maj ((r : ℂ) • A) ((r : ℂ) • B) :=
  hA.smul (by rw [Complex.norm_real, Real.norm_of_nonneg hr])

theorem maj_quad (i j : Λ ⊕ Λ) : Maj (dF i * dF i * cF j * cF j : Module.End ℂ (Two Λ)) (dF i * dF i * cF j * cF j) :=
  (((maj_d i).mul (maj_d i)).mul (maj_c j)).mul (maj_c j)

/-- The elements of `B_φ` have at most the size of those of `B_0`, which are non-negative. -/
theorem BH.maj_B {z : Λ → Λ → ℂ} (hz : ∀ x y, ‖z x y‖ ≤ 1) : Maj (M.Bz z) (M.Bz fun _ _ => 1) :=
  Maj.add (Maj.sum fun x _ => Maj.sum fun y _ => maj_real (M.t_nonneg x y)
      (maj_two (hz x y) ((maj_d (inl x)).mul (maj_c (inl y))) ((maj_d (inr x)).mul (maj_c (inr y)))))
    (Maj.sum fun x _ => maj_real (by have := M.u_nonneg x; positivity) ((maj_quad (inl x) (inr x)).add (maj_quad (inr x) (inl x))))

/-- Phases never lower the energy of two copies. -/
theorem BH.phase_le {z : Λ → Λ → ℂ} (hz : ∀ x y, ‖z x y‖ ≤ 1) (f : Two Λ) : en (M.Kz fun _ _ => 1) (ab f) ≤ en (M.Kz z) f :=
  en_ab_le (M.split_Kz z) (M.split_Kz _) (M.maj_B hz) f

theorem BH.Kz_sym (f g : Two Λ) : ⟪M.Kz (fun _ _ => 1) f, g⟫_ℂ = ⟪f, M.Kz (fun _ _ => 1) g⟫_ℂ := by
  obtain ⟨F, rfl⟩ := rot_surj f
  obtain ⟨G, rfl⟩ := rot_surj g
  rw [← M.rot_K, ← M.rot_K, rot_inner, rot_inner, M.K_sym]

theorem BH.inv_Se (N : ℕ) : Inv (M.Kz fun _ _ => 1) (sec (Se N)) where
  sym := M.Kz_sym
  inv f hf := by
    rw [Se_eq, Submodule.mem_inf] at hf ⊢
    exact ⟨(M.Kz_sh (a := 1) (b := 1) (fun x => ch_single _ _) (fun x => ch_single _ _) rfl _).mem0 hf.1,
      (M.Kz_sh (a := 0) (b := 1) (fun x => ch_single _ _) (fun x => ch_single _ _) (by decide) _).mem0 hf.2⟩
  fin := sec_fin ((T2_fin N).subset fun _ h => h.1)

/-- One hopping term and one pair term of `B_0`. -/
noncomputable def BH.hp (x y : Λ) : Module.End ℂ (Two Λ) := (M.t x y : ℂ) • (dF (inl x) * cF (inl y) + dF (inr x) * cF (inr y))
noncomputable def BH.pp (x : Λ) : Module.End ℂ (Two Λ) := ((M.u x / 4 : ℝ) : ℂ) •
  (dF (inl x) * dF (inl x) * cF (inr x) * cF (inr x) + dF (inr x) * dF (inr x) * cF (inl x) * cF (inl x))
noncomputable def BH.hs : Module.End ℂ (Two Λ) := ∑ x, ∑ y, M.hp x y
noncomputable def BH.ps : Module.End ℂ (Two Λ) := ∑ x, M.pp x
theorem BH.Bz_one : M.Bz (fun _ _ => 1) = M.hs + M.ps := by
  simp only [BH.Bz, FB, map_one, one_smul, Function.comp, BH.hp, BH.pp, BH.hs, BH.ps]
theorem BH.maj_hp (x y : Λ) : Maj (M.hp x y) (M.hp x y) :=
  maj_real (M.t_nonneg x y) (((maj_d _).mul (maj_c _)).add ((maj_d _).mul (maj_c _)))
theorem BH.maj_pp (x : Λ) : Maj (M.pp x) (M.pp x) :=
  maj_real (by have := M.u_nonneg x; positivity) ((maj_quad _ _).add (maj_quad _ _))

theorem BH.maj_hs : Maj M.hs M.hs := Maj.sum fun x _ => Maj.sum fun y _ => M.maj_hp x y
theorem BH.maj_ps : Maj M.ps M.ps := Maj.sum fun x _ => M.maj_pp x

/-- Zeros of a non-negative state on which `B_0` vanishes spread along the hops and the pair terms. -/
theorem BH.zero_steps {g : Two Λ} (hz : ∀ m, co m g = 0 → co m (M.Bz (fun _ _ => 1) (ab g)) = 0) :
    (∀ a x y, 0 < M.t x y → co (a + Finsupp.single (inl x) 1) g = 0 → co (a + Finsupp.single (inl y) 1) g = 0) ∧
    (∀ a x y, 0 < M.t x y → co (a + Finsupp.single (inr x) 1) g = 0 → co (a + Finsupp.single (inr y) 1) g = 0) ∧
    (∀ a x0, 0 < M.u x0 → (co (a + Finsupp.single (inr x0) 1 + Finsupp.single (inr x0) 1) g = 0 ↔
      co (a + Finsupp.single (inl x0) 1 + Finsupp.single (inl x0) 1) g = 0)) := by
  have hN : Dom 0 (ab g) := fun k => by rw [co_ab]; simp
  have h1 : ∀ m, co m g = 0 → co m (M.hs (ab g)) = 0 ∧ co m (M.ps (ab g)) = 0 := fun m hm => by
    have h := hz m hm
    rw [M.Bz_one] at h
    exact nn_add M.maj_hs M.maj_ps hN h
  have hopz : ∀ m x y, 0 < M.t x y → co m g = 0 →
      co m (dF (inl x) (cF (inl y) (ab g))) = 0 ∧ co m (dF (inr x) (cF (inr y) (ab g))) = 0 := by
    intro m x y ht hm
    have h2' := nn_sum (s := univ) (A := fun x => ∑ y, M.hp x y) (fun x _ => Maj.sum fun y _ => M.maj_hp x y) hN (h1 m hm).1
      x (mem_univ x)
    have h2 := nn_sum (s := univ) (A := fun y => M.hp x y) (fun y _ => M.maj_hp x y) hN h2' y (mem_univ y)
    rw [BH.hp, LinearMap.smul_apply, map_smul, smul_eq_mul] at h2
    exact nn_add (A := dF (inl x) * cF (inl y)) (B := dF (inr x) * cF (inr y))
      ((maj_d _).mul (maj_c _)) ((maj_d _).mul (maj_c _)) hN
      ((mul_eq_zero.mp h2).resolve_left (by exact_mod_cast ht.ne'))
  have pairz : ∀ x0, 0 < M.u x0 → ∀ m, co m g = 0 → co m (dF (inl x0) (dF (inl x0) (cF (inr x0) (cF (inr x0) (ab g))))) = 0 ∧
      co m (dF (inr x0) (dF (inr x0) (cF (inl x0) (cF (inl x0) (ab g))))) = 0 := by
    intro x0 hx0 m hm
    have h2 := nn_sum (s := univ) (A := fun x => M.pp x) (fun x _ => M.maj_pp x) hN (h1 m hm).2 x0 (mem_univ x0)
    rw [BH.pp, LinearMap.smul_apply, map_smul, smul_eq_mul] at h2
    have h3 : 0 < M.u x0 / 4 := by positivity
    exact nn_add (A := dF (inl x0) * dF (inl x0) * cF (inr x0) * cF (inr x0))
      (B := dF (inr x0) * dF (inr x0) * cF (inl x0) * cF (inl x0)) (maj_quad _ _) (maj_quad _ _) hN ((mul_eq_zero.mp h2).resolve_left (by exact_mod_cast h3.ne'))
  have ne1 : ∀ n : ℕ, ((n : ℂ) + 1) ≠ 0 := fun n => Nat.cast_add_one_ne_zero n
  have nz : ∀ m, co m (ab g) = 0 → co m g = 0 := fun m h => by rw [co_ab] at h; simpa using h
  refine ⟨fun a x y ht h => ?_, fun a x y ht h => ?_, fun a x0 hx0 => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := (hopz _ x y ht h).1
    rw [co_d_add, co_c] at this
    exact nz _ ((mul_eq_zero.mp this).resolve_left (ne1 _))
  · have := (hopz _ x y ht h).2
    rw [co_d_add, co_c] at this
    exact nz _ ((mul_eq_zero.mp this).resolve_left (ne1 _))
  · have := (pairz x0 hx0 _ h).2
    rw [co_d_add, co_d_add, co_c, co_c] at this
    exact nz _ ((mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (ne1 _))).resolve_left (ne1 _))
  · have := (pairz x0 hx0 _ h).1
    rw [co_d_add, co_d_add, co_c, co_c] at this
    exact nz _ ((mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (ne1 _))).resolve_left (ne1 _))

/-- **Irreducibility of the even sector**: a ground state there has no zero amplitude. -/
theorem BH.even_ne_zero {x0 : Λ} (hx0 : 0 < M.u x0) {N : ℕ} {e : ℝ}
    (hpos : ∀ g ∈ sec (Se N), e * ‖g‖ ^ 2 ≤ en (M.Kz fun _ _ => 1) g) {g : Two Λ} (hg : g ∈ sec (Se N)) (h0 : g ≠ 0)
    (hE : M.Kz (fun _ _ => 1) g = (e : ℂ) • g) : ∀ m ∈ (Se N : Set (Λ ⊕ Λ →₀ ℕ)), co m g ≠ 0 := by
  have hB := M.maj_B (z := fun _ _ => 1) (fun _ _ => by simp)
  have hz : ∀ m, co m g = 0 → co m (M.Bz (fun _ _ => 1) (ab g)) = 0 :=
    (zero_of_min (M.inv_Se N) (M.split_Kz _) hB hpos hg (en_eig hE).le).2 _ 0 (add_zero _).symm hB (fun f g _ => Dom.zero)
  obtain ⟨sL, sR, pq'⟩ := M.zero_steps hz
  have pq := fun a => pq' a x0 hx0
  have sp := spread (Z := fun m => co m g = 0) (r := Sum.elim (fun _ => inl x0) (fun _ => inr x0)) fun a i => by
    rcases i with i | i
    · exact spread_path (Z := fun m => co m g = 0) M.conn inl sL a i x0
    · exact spread_path (Z := fun m => co m g = 0) M.conn inr sR a i x0
  have collapse : ∀ k p, co (Finsupp.single (inl x0) p + Finsupp.single (inr x0) (k + k)) g = 0 ↔
      co (Finsupp.single (inl x0) (p + (k + k))) g = 0 := by
    intro k
    induction k with
    | zero => intro p; simp
    | succ k ih =>
      intro p
      have e1 : Finsupp.single (inl x0) p + Finsupp.single (inr x0) (k + 1 + (k + 1))
          = Finsupp.single (inl x0) p + Finsupp.single (inr x0) (k + k) + Finsupp.single (inr x0) 1 + Finsupp.single (inr x0) 1 := by
        rw [show k + 1 + (k + 1) = k + k + 1 + 1 by ring, Finsupp.single_add, Finsupp.single_add]; abel
      have e2 : Finsupp.single (inl x0) p + Finsupp.single (inr x0) (k + k) + Finsupp.single (inl x0) 1 + Finsupp.single (inl x0) 1
          = Finsupp.single (inl x0) (p + 1 + 1) + Finsupp.single (inr x0) (k + k) := by
        rw [show (Finsupp.single (inl x0) (p + 1 + 1) : Λ ⊕ Λ →₀ ℕ)
          = Finsupp.single (inl x0) p + Finsupp.single (inl x0) 1 + Finsupp.single (inl x0) 1 by
            rw [← Finsupp.single_add, ← Finsupp.single_add]]
        abel
      rw [e1, pq, e2, ih, show p + 1 + 1 + (k + k) = p + (k + 1 + (k + 1)) by ring]
  have all : ∀ m ∈ (Se N : Set (Λ ⊕ Λ →₀ ℕ)), (co m g = 0 ↔ co (Finsupp.single (inl x0) (2 * N)) g = 0) := by
    intro m hm
    have h2 : m.mapDomain (Sum.elim (fun _ => inl x0) (fun _ => inr x0)) = Finsupp.single (inl x0) (nL m) + Finsupp.single (inr x0) (nR m) := by
      rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
      exact congrArg₂ (· + ·) (map_sum (Finsupp.singleAddHom (inl x0)) _ _).symm (map_sum (Finsupp.singleAddHom (inr x0)) _ _).symm
    obtain ⟨k, hk⟩ := hm.2
    have h3 := sp m 0
    simp only [zero_add, h2] at h3
    rw [h3, hk, collapse, ← hk, hm.1]
  intro m hm hzero
  refine h0 (ext_co fun k => ?_)
  rw [map_zero]
  by_cases hk : k ∈ (Se N : Set (Λ ⊕ Λ →₀ ℕ))
  · exact (all k hk).mpr ((all m hm).mp hzero)
  · exact hg k hk

/-! ### The difference of the particle numbers -/

/-- `D = N_1 - N_2` in the rotated basis. -/
noncomputable def Dr : Module.End ℂ (Two Λ) := ∑ x, (rd (inl x) * rc (inl x) - rd (inr x) * rc (inr x))

omit [Fintype Λ] [DecidableEq Λ] in
theorem dr_term [Fintype Λ] (x : Λ) : (rd (inl x) * rc (inl x) - rd (inr x) * rc (inr x) : Module.End ℂ (Two Λ))
    = Complex.I • (dF (inl x) * cF (inr x)) + (-Complex.I) • (dF (inr x) * cF (inl x)) := by
  simp only [rd, rc, Sum.elim_inl, Sum.elim_inr, rt, mul_exp, nII, InI, Function.comp]; module

theorem Dr_sh {G : Type*} [AddCommGroup G] {h : (Λ ⊕ Λ →₀ ℕ) →+ G} {a b c : G} (ha : ∀ x, h (Finsupp.single (inl x) 1) = a)
    (hb : ∀ x, h (Finsupp.single (inr x) 1) = b) (h1 : -b + a = c) (h2 : -a + b = c) : Sh h c (Dr (Λ := Λ)) := by
  refine Sh.sum fun x _ => ?_
  rw [dr_term]
  exact Sh.add (Sh.smul _ (((sh_d _).mul (sh_c _)).congr (by rw [ha, hb, h1]))) (Sh.smul _ (((sh_d _).mul (sh_c _)).congr (by rw [ha, hb, h2])))

theorem rot_D (f : Two Λ) : rot (Num sD f) = Dr (rot f) := by
  simp only [Num, Fintype.sum_sum_type, LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum, LinearMap.smul_apply, map_smul,
    Module.End.mul_apply, rot_d, rot_c, sD, Sum.elim_inl, Sum.elim_inr, Dr, LinearMap.sub_apply, sum_sub_distrib]
  push_cast
  simp only [one_smul, neg_smul, sum_neg_distrib, sub_eq_add_neg]

theorem rot_T (f : Two Λ) : rot (Num sT f) = Num sT (rot f) := by
  have h : (Num sT : Module.End ℂ (Two Λ)) = ∑ x, (rd (inl x) * rc (inl x) + rd (inr x) * rc (inr x)) := by
    have h1 : ∀ x : Λ, (rd (inl x) * rc (inl x) + rd (inr x) * rc (inr x) : Module.End ℂ (Two Λ))
        = dF (inl x) * cF (inl x) + dF (inr x) * cF (inr x) := fun x => fold_hop (cF ∘ inl) (cF ∘ inr) (dF ∘ inl) (dF ∘ inr) x x
    rw [Num, Fintype.sum_sum_type, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [h1]; simp [sT]
  conv_rhs => rw [h]
  simp only [Num, Fintype.sum_sum_type, LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum, LinearMap.smul_apply, map_smul,
    Module.End.mul_apply, rot_d, rot_c, sT, Sum.elim_inl, Sum.elim_inr, sum_add_distrib]
  push_cast
  simp only [one_smul]

theorem rot_T2 {N : ℕ} {f : Two Λ} (hf : f ∈ sec (T2 N)) : rot f ∈ sec (T2 N) := by
  rw [T2_eq, mem_iff_Num] at hf ⊢
  rw [← rot_T, hf, map_smul]

theorem rot_inj {f : Two Λ} (h : rot f = 0) : f = 0 := by
  have := rot_inner f f
  rw [h, inner_zero_left] at this
  exact inner_self_eq_zero.mp this.symm

theorem en_rot (f : Two Λ) : en (M.Kz fun _ _ => 1) (rot f) = en M.K f := by rw [en, ← M.rot_K, rot_inner, en]
theorem norm_rot (f : Two Λ) : ‖rot f‖ = ‖f‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, rot_inner]

/-- `(a_{1x}^* a_{2x}^*)^N |0⟩`. -/
noncomputable def pairs (x : Λ) (N : ℕ) : Two Λ := ((dF (inl x) * dF (inr x) : Module.End ℂ (Two Λ)) ^ N) vac

theorem pairs_D (x : Λ) (N : ℕ) : Num sD (pairs x N) = 0 := by
  have h : ∀ N, pairs x N ∈ sec {m | ch (sD : Λ ⊕ Λ → ℤ) m = 0} := fun N => by
    induction N with
    | zero =>
      rw [mem_iff_Num, pairs, pow_zero, Module.End.one_apply, Int.cast_zero, zero_smul, Num, LinearMap.sum_apply]
      exact sum_eq_zero fun i _ => by rw [LinearMap.smul_apply, Module.End.mul_apply, cF_vac, map_zero, smul_zero]
    | succ N ih =>
      rw [pairs, pow_succ', Module.End.mul_apply]
      exact Sh.mem0 (((sh_d (inl x)).mul (sh_d (inr x))).congr (by rw [ch_single, ch_single]; rfl)) ih
  simpa using mem_iff_Num.mp (h N)

theorem rot_pairs (x : Λ) (N : ℕ) : Dom 0 (rot (pairs x N)) ∧
    co (Finsupp.single (inl x) (2 * N)) (rot (pairs x N)) = (1 / 2 : ℂ) ^ N := by
  have hop : (rd (inl x) * rd (inr x) : Module.End ℂ (Two Λ))
      = ((1 / 2 : ℝ) : ℂ) • (dF (inl x) * dF (inl x) + dF (inr x) * dF (inr x)) := by
    have hd := (fock_ccr (ι := Λ ⊕ Λ)).dd (inr x) (inl x)
    simp only [rd, Sum.elim_inl, Sum.elim_inr, rt, mul_exp, nII, Function.comp, hd]
    push_cast; module
  have hm : Maj (rd (inl x) * rd (inr x) : Module.End ℂ (Two Λ)) (rd (inl x) * rd (inr x)) := by
    rw [hop]; exact maj_real (by norm_num) (((maj_d _).mul (maj_d _)).add ((maj_d _).mul (maj_d _)))
  induction N with
  | zero =>
    have h : rot (pairs x 0) = vac := by rw [pairs, pow_zero, Module.End.one_apply, rot_vac]
    have h1 : ∀ m, co m (vac : Two Λ) = if m = 0 then 1 else 0 := fun m => by
      refine (MvPolynomial.coeff_C m (1 : ℂ)).trans ?_
      simp only [eq_comm]
    rw [h]
    exact ⟨fun m => by rw [h1]; split_ifs <;> simp, by rw [h1]; simp⟩
  | succ N ih =>
    have h : rot (pairs x (N + 1)) = (rd (inl x) * rd (inr x) : Module.End ℂ (Two Λ)) (rot (pairs x N)) := by
      rw [pairs, pow_succ', Module.End.mul_apply, Module.End.mul_apply, rot_d, rot_d, Module.End.mul_apply]; rfl
    rw [h]
    refine ⟨by simpa using hm _ _ ih.1, ?_⟩
    have e : (Finsupp.single (inl x) (2 * (N + 1)) : Λ ⊕ Λ →₀ ℕ) = Finsupp.single (inl x) (2 * N) + Finsupp.single (inl x) 1 + Finsupp.single (inl x) 1 := by
      rw [← Finsupp.single_add, ← Finsupp.single_add]; congr 1
    have h2 : co (Finsupp.single (inl x) (2 * (N + 1))) (dF (inr x) (dF (inr x) (rot (pairs x N)))) = 0 := by
      rw [co_d, if_pos (by simp)]
    rw [hop, LinearMap.smul_apply, map_smul, LinearMap.add_apply, map_add, Module.End.mul_apply, Module.End.mul_apply, h2, e,
      co_d_add, co_d_add, ih.2, smul_eq_mul]
    push_cast; ring

theorem BH.K_D (f : Two Λ) : M.K (Num sD f) = Num sD (M.K f) := Num_comm (M.K_sh 1 (-1)) f

/-- In the even sector the lowest energy is at least `2 E N`, and a state that attains it has `D² = 0`. -/
theorem BH.even_main [Nonempty Λ] {x0 : Λ} (hx0 : 0 < M.u x0) (N : ℕ) :
    ∀ g ∈ sec (Se N), en (M.Kz fun _ _ => 1) g ≤ 2 * M.E N * ‖g‖ ^ 2 → Dr (Dr g) = 0 := by
  set m0 : Λ ⊕ Λ →₀ ℕ := Finsupp.single (inl x0) (2 * N) with hm0
  have hm0S : m0 ∈ (Se N : Set (Λ ⊕ Λ →₀ ℕ)) := by
    have h1 : nL m0 = 2 * N := by simp [nL, hm0, Finsupp.single_apply]
    have h2 : nR m0 = 0 := by simp [nR, hm0]
    exact ⟨by rw [h1, h2, add_zero], by rw [h2]; exact Even.zero⟩
  have hI := M.inv_Se N
  obtain ⟨e, ⟨f0, hf0, hf0n, hf0e⟩, hpos⟩ := hI.exists_min ⟨mon m0, fun m hm => by
      rw [co_mon, if_neg fun e : m0 = m => hm (e ▸ hm0S)], fun h => by
      have := congrArg (co m0) h; rw [co_mon, if_pos rfl, map_zero] at this; exact one_ne_zero this⟩
  have hne := fun g hg h0 hE => M.even_ne_zero hx0 (N := N) (e := e) hpos (g := g) hg h0 hE
  -- the positive ground state
  set g0 := ab f0 with hg0
  have hB := M.maj_B (z := fun _ _ => 1) (fun _ _ => by simp)
  have hg0e : M.Kz (fun _ _ => 1) g0 = (e : ℂ) • g0 := (zero_of_min hI (M.split_Kz _) hB hpos hf0 (en_eig hf0e).le).1
  have hg0S : g0 ∈ sec (Se N) := ab_mem hf0
  have hg0m : co m0 g0 ≠ 0 := by rw [hg0, co_ab]; exact_mod_cast norm_ne_zero_iff.mpr (hne f0 hf0 hf0n hf0e m0 hm0S)
  have uniq : ∀ g ∈ sec (Se N), M.Kz (fun _ _ => 1) g = (e : ℂ) • g → ∃ r : ℂ, g = r • g0 := by
    intro g hg hge
    refine ⟨co m0 g / co m0 g0, ?_⟩
    by_contra h
    refine hne _ ((sec (Se N)).sub_mem hg ((sec (Se N)).smul_mem _ hg0S)) (sub_ne_zero.mpr h) ?_ m0 hm0S ?_
    · rw [map_sub, map_smul, hge, hg0e, smul_sub, smul_comm]
    · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hg0m, sub_self]
  have DD : ∀ F : Two Λ, Dr (Dr (rot F)) = rot (Num sD (Num sD F)) := fun F => by rw [rot_D, rot_D]
  have DS : ∀ g : Two Λ, g ∈ sec (Se N) → Dr (Dr g) ∈ sec (Se N) := by
    intro g hg
    rw [Se_eq, Submodule.mem_inf] at hg ⊢
    have s1 : Sh (ch (sT : Λ ⊕ Λ → ℤ)) 0 (Dr (Λ := Λ)) := Dr_sh (a := 1) (b := 1) (fun x => ch_single _ _) (fun x => ch_single _ _) rfl rfl
    have s2 : Sh (par (Λ := Λ)) 1 (Dr (Λ := Λ)) := Dr_sh (a := 0) (b := 1) (fun x => ch_single _ _) (fun x => ch_single _ _) (by decide) (by decide)
    refine ⟨s1.mem0 (s1.mem0 hg.1), ?_⟩
    have := s2.mem (s2.mem hg.2)
    rwa [show (0 : ZMod 2) + 1 + 1 = 0 by decide] at this
  -- D² vanishes on the ground state
  obtain ⟨F, hF⟩ := rot_surj g0
  have h1 : Dr (Dr g0) = 0 := by
    obtain ⟨r, hr⟩ := uniq _ (DS g0 hg0S) (by
      have h5 : M.K F = (e : ℂ) • F := by
        have : rot (M.K F) = rot ((e : ℂ) • F) := by rw [M.rot_K, hF, hg0e, map_smul, hF]
        exact sub_eq_zero.mp (rot_inj (by rw [map_sub, this, sub_self]))
      rw [← hF, DD, ← M.rot_K, M.K_D, M.K_D, h5, map_smul, map_smul, map_smul])
    have h2 : ⟪rot (pairs x0 N), Dr (Dr g0)⟫_ℂ = 0 := by
      rw [← hF, DD, rot_inner, ← Num_sym, pairs_D, inner_zero_left]
    rw [hr, inner_smul_right] at h2
    have h3 : ⟪rot (pairs x0 N), g0⟫_ℂ ≠ 0 := by
      intro h
      have h4 := congrArg Complex.re h
      have hp := rot_pairs x0 N
      rw [inner_eq _ _ (s := sup (rot (pairs x0 N))) fun m hm => notMem_sup.mp hm, Complex.re_sum, Complex.zero_re] at h4
      have h5 : ∀ m, (conj (co m (rot (pairs x0 N))) * co m g0 * (wt m : ℂ)).re = (co m (rot (pairs x0 N))).re * ‖co m f0‖ * wt m := by
        intro m
        rw [Complex.re_mul_ofReal, hg0, co_ab, Complex.re_mul_ofReal, Complex.conj_re]
      have h6 := (sum_eq_zero_iff_of_nonneg fun m _ => by
        rw [h5]; exact mul_nonneg (mul_nonneg ((norm_nonneg _).trans (hp.1 m).2) (norm_nonneg _)) (wt_pos m).le).mp h4 m0
          (by_contra fun h7 => by have h8 := notMem_sup.mp h7; rw [hp.2] at h8; exact pow_ne_zero _ (by norm_num) h8)
      rw [h5, hp.2] at h6
      have h7 : ((1 / 2 : ℂ) ^ N).re = (1 / 2 : ℝ) ^ N := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [h7] at h6
      have h8 : 0 < ‖co m0 f0‖ := norm_pos_iff.mpr (hne f0 hf0 hf0n hf0e m0 hm0S)
      have h9 := wt_pos m0
      have : 0 < (1 / 2 : ℝ) ^ N * ‖co m0 f0‖ * wt m0 := by positivity
      exact this.ne' h6
    rw [hr, (mul_eq_zero.mp h2).resolve_right h3, zero_smul]
  -- hence N particles in each copy, and e ≥ 2 E N
  have h2 : Num sD F = 0 := by
    have h3 : ⟪Num sD F, Num sD F⟫_ℂ = 0 := by
      rw [Num_sym, ← rot_inner, ← DD, hF, h1, inner_zero_right]
    exact inner_self_eq_zero.mp h3
  have h3 : F ∈ sec (bi N N) := by
    have h4 : F ∈ sec {m | ch (sD : Λ ⊕ Λ → ℤ) m = 0} := mem_iff_Num.mpr (by rw [h2]; simp)
    have h5 : F ∈ sec {m | ch (sT : Λ ⊕ Λ → ℤ) m = ((2 * N : ℕ) : ℤ)} := by
      refine mem_iff_Num.mpr (sub_eq_zero.mp (rot_inj ?_))
      have h6 := mem_iff_Num.mp (Submodule.mem_inf.mp (Se_eq (Λ := Λ) N ▸ hg0S)).1
      rw [map_sub, rot_T, hF, h6, map_smul, hF, sub_self]
    intro m hm
    by_cases h6 : ch (sD : Λ ⊕ Λ → ℤ) m = 0
    · refine h5 m fun h7 => hm ?_
      rw [Set.mem_setOf_eq, sT, ch_elim] at h7
      rw [sD, ch_elim] at h6
      push_cast at h6 h7
      exact ⟨by omega, by omega⟩
    · exact h4 m h6
  have h4 : 2 * M.E N ≤ e := by
    have h5 := M.two_bound h3
    rw [← en_rot, hF, en_eig hg0e, ← norm_rot F, hF, ← two_mul] at h5
    have h6 : g0 ≠ 0 := fun h => hg0m (by rw [h, map_zero])
    exact le_of_mul_le_mul_right h5 (by positivity)
  intro g hg hle
  have h5 : M.Kz (fun _ _ => 1) g = (e : ℂ) • g :=
    hI.eig_of_min hpos hg (hle.trans (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)))
  obtain ⟨r, hr⟩ := uniq g hg h5
  rw [hr, map_smul, map_smul, h1, smul_zero]

/-- **Strict convexity of the energy in the particle number**, on every finite connected graph, with any site potential and with
repulsion at one site at least. -/
theorem BH.convex [Nonempty Λ] (hu : ∃ x, 0 < M.u x) {N m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ N) :
    2 * M.E N < M.E (N + m) + M.E (N - m) := by
  obtain ⟨x0, hx0⟩ := hu
  by_contra hcon
  push_neg at hcon
  obtain ⟨p, hp, hp0, hpe⟩ := (M.E_least (N + m)).1
  obtain ⟨q, hq, hq0, hqe⟩ := (M.E_least (N - m)).1
  set F := tens p q with hF
  have hF0 : F ≠ 0 := fun h => by
    have h3 := tens_inner p q p q
    rw [← hF, h, inner_zero_left] at h3
    rcases mul_eq_zero.mp h3.symm with h4 | h4
    · exact hp0 (inner_self_eq_zero.mp h4)
    · exact hq0 (inner_self_eq_zero.mp h4)
  have hFm := tens_mem hp hq
  have hK : M.K F = ((M.E (N + m) + M.E (N - m) : ℝ) : ℂ) • F := by
    rw [hF, M.K_tens, hpe, hqe, tens, tens, tens, map_smul, map_smul, LinearMap.smul_apply]; push_cast; rw [add_smul]
  have hD : Num sD F = ((2 * m : ℤ) : ℂ) • F := mem_iff_Num.mp fun k hk => hFm k fun h => hk (by
    rw [Set.mem_setOf_eq, sD, ch_elim, h.1, h.2]; push_cast [Nat.cast_sub h2]; ring)
  have hT : rot F ∈ sec {k | ch (sT : Λ ⊕ Λ → ℤ) k = ((2 * N : ℕ) : ℤ)} := by
    rw [mem_iff_Num, ← rot_T, ← map_smul]; congr 1
    refine mem_iff_Num.mp fun k hk => hFm k fun h => hk ?_
    rw [Set.mem_setOf_eq, sT, ch_elim, h.1, h.2]; push_cast [Nat.cast_sub h2]; ring
  set G := rot F with hG
  have hG0 : G ≠ 0 := fun h => hF0 (rot_inj h)
  have hDG : Dr G = ((2 * m : ℤ) : ℂ) • G := by rw [hG, ← rot_D, hD, map_smul]
  have h2m : ((2 * m : ℤ) : ℂ) ≠ 0 := by
    have : (2 * m : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  have pc : ∀ x : Λ, par (Finsupp.single (inl x) 1) = 0 := fun x => ch_single _ _
  have pd : ∀ x : Λ, par (Finsupp.single (inr x) 1) = 1 := fun x => ch_single _ _
  have hKp : Sh par 0 (M.Kz fun _ _ => 1) := M.Kz_sh (a := 0) (b := 1) pc pd (by decide) _
  have hDp : Sh par 1 (Dr (Λ := Λ)) := Dr_sh pc pd (by decide) (by decide)
  set G0 := pr par 0 G with hG0d
  have hz : Dr (Dr G0) = 0 := by
    refine M.even_main hx0 N G0 ?_ ?_
    · rw [Se_eq, Submodule.mem_inf]
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · rw [hG0d, co_pr, hT k hk, ite_self]
      · rw [hG0d, co_pr, if_neg (show ¬ par k = 0 from hk)]
    · have : M.Kz (fun _ _ => 1) G0 = ((M.E (N + m) + M.E (N - m) : ℝ) : ℂ) • G0 := by
        rw [hG0d, ← pr_comm hKp, hG, ← M.rot_K, hK, map_smul]
        exact ext_co fun k => by rw [co_pr, map_smul, map_smul, co_pr]; split_ifs <;> simp
      rw [en_eig this]; exact mul_le_mul_of_nonneg_right hcon (sq_nonneg _)
  have hG0z : G0 = 0 := by
    have hDD : Sh par 0 (Dr * Dr : Module.End ℂ (Two Λ)) := (hDp.mul hDp).congr (by decide)
    have h5 := pr_comm hDD 0 G
    rw [← hG0d, Module.End.mul_apply, Module.End.mul_apply, hz, hDG, map_smul, hDG, smul_smul] at h5
    refine ext_co fun k => ?_
    have h6 := congrArg (co k) h5
    rw [co_pr, map_smul, map_zero, smul_eq_mul] at h6
    rw [hG0d, co_pr, map_zero]
    split_ifs with h7
    · rw [if_pos h7] at h6; exact (mul_eq_zero.mp h6).resolve_left (mul_ne_zero h2m h2m)
    · rfl
  have even0 : ∀ k, par k = 0 → co k G = 0 := fun k hk => by
    have := congrArg (co k) hG0z; rwa [hG0d, co_pr, if_pos hk, map_zero] at this
  refine hG0 (ext_co fun k => ?_)
  rw [map_zero]
  by_cases hk : par k = 0
  · exact even0 k hk
  · have h5 := hDp G k fun k' hk' => even0 k' (by
      have : ∀ a b : ZMod 2, a + 1 = b → b ≠ 0 → a = 0 := by decide
      exact this _ _ hk' hk)
    rw [hDG, map_smul, smul_eq_mul] at h5
    exact (mul_eq_zero.mp h5).resolve_left h2m

/-- The lowest energy of two copies with `2N` particles in total is `2 E N`. -/
theorem BH.K_ge [Nonempty Λ] (hu : ∃ x, 0 < M.u x) (N : ℕ) {f : Two Λ} (hf : f ∈ sec (T2 N)) : 2 * M.E N * ‖f‖ ^ 2 ≤ en M.K f := by
  by_cases hf0 : f = 0
  · subst hf0; simp [en]
  have hI : Inv M.K (sec (T2 N)) :=
    ⟨M.K_sym, fun f hf => by rw [T2_eq] at hf ⊢; exact (M.K_sh 1 1).mem0 hf, sec_fin (T2_fin N)⟩
  obtain ⟨⟨⟨g, hg, hg0, hge⟩, -⟩, hb⟩ := hI.low_spec ⟨f, hf, hf0⟩
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (hb f hf)
  set e := low M.K (sec (T2 N))
  let W : Submodule ℂ (Two Λ) := LinearMap.ker (M.K - (e : ℂ) • (1 : Module.End ℂ (Two Λ))) ⊓ sec (T2 N)
  have hW : ∀ h, h ∈ W ↔ M.K h = (e : ℂ) • h ∧ h ∈ sec (T2 N) := fun h => by
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
  have hnT : Sh (ch (sT : Λ ⊕ Λ → ℤ)) 0 (Num sD : Module.End ℂ (Two Λ)) :=
    Sh.sum fun i _ => Sh.smul _ (((sh_d i).mul (sh_c i)).congr (by abel))
  have hJ : Inv (Num sD) W := by
    refine ⟨Num_sym _, fun h hh => ?_, ?_⟩
    · rw [hW] at hh ⊢
      refine ⟨by rw [M.K_D, hh.1, map_smul], ?_⟩
      have := hh.2
      rw [T2_eq] at this ⊢; exact hnT.mem0 this
    · haveI := hI.fin
      exact Submodule.finiteDimensional_inf_right _ _
  obtain ⟨δ, ⟨h, hhW, hh0, hhD⟩, -⟩ := hJ.exists_min ⟨g, (hW g).mpr ⟨hge, hg⟩, hg0⟩
  rw [hW] at hhW
  obtain ⟨k, hk⟩ : ∃ k, co k h ≠ 0 := by
    by_contra h'; push_neg at h'; exact hh0 (ext_co fun m => by rw [h' m, map_zero])
  have hkT : nL k + nR k = 2 * N := by_contra fun h' => hk (hhW.2 k h')
  have hδ : ∀ m, co m h ≠ 0 → ((ch sD m : ℤ) : ℂ) = δ := fun m hm => by
    have := congrArg (co m) hhD
    rw [co_Num, map_smul, smul_eq_mul] at this
    exact mul_right_cancel₀ hm this
  have hbi : h ∈ sec (bi (nL k) (nR k)) := fun m hm => by
    by_contra h'
    have h3 : (ch sD m : ℤ) = ch sD k := by exact_mod_cast (hδ m h').trans (hδ k hk).symm
    have h4 : nL m + nR m = 2 * N := by_contra fun h'' => h' (hhW.2 m h'')
    rw [sD, ch_elim, ch_elim] at h3
    exact hm ⟨by omega, by omega⟩
  have h5 := M.two_bound hbi
  rw [en_eig hhW.1] at h5
  have h6 : M.E (nL k) + M.E (nR k) ≤ e := le_of_mul_le_mul_right h5 (by positivity)
  refine le_trans ?_ h6
  rcases lt_trichotomy (nL k) (nR k) with h7 | h7 | h7
  · have h8 := (M.convex hu (N := N) (m := N - nL k) (by omega) (by omega)).le
    rwa [show N + (N - nL k) = nR k by omega, show N - (N - nL k) = nL k by omega, add_comm] at h8
  · rw [← h7, show nL k = N by omega, two_mul]
  · have h8 := (M.convex hu (N := N) (m := N - nR k) (by omega) (by omega)).le
    rwa [show N + (N - nR k) = nL k by omega, show N - (N - nR k) = nR k by omega] at h8

/-- **Opposite phases never lower the lowest energy of two copies below `2 E N`.** -/
theorem BH.phase [Nonempty Λ] (hu : ∃ x, 0 < M.u x) {z : Λ → Λ → ℂ} (hz : ∀ x y, ‖z x y‖ ≤ 1) (N : ℕ) {f : Two Λ}
    (hf : f ∈ sec (T2 N)) : 2 * M.E N * ‖f‖ ^ 2 ≤ en (M.Kz z) f := by
  refine le_trans ?_ (M.phase_le hz f)
  obtain ⟨F, hF⟩ := rot_surj (ab f)
  rw [← norm_ab f, ← hF, en_rot, norm_rot]
  refine M.K_ge hu N ?_
  rw [T2_eq, mem_iff_Num]
  refine sub_eq_zero.mp (rot_inj ?_)
  have h1 : ab f ∈ sec (T2 N) := ab_mem hf
  rw [T2_eq, mem_iff_Num] at h1
  rw [map_sub, rot_T, hF, h1, map_smul, hF, sub_self]

end BoseHubbard
