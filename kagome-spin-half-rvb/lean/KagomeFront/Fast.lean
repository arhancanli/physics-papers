/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Long
import Mathlib.Data.Nat.Bitwise

/-! # A fast form of the test for the kernel

Nodes are mapped to numbers below `4096` by `φ (x, y) = 64 x + y mod 4096`; sets of nodes are the bits of a number.  If the numbers differ, the nodes differ; nothing else is used of `φ`
(two different nodes with the same number could only lead to a refusal).  (β), the target line and the ends are tested at the first nodes of the rays only. -/

namespace KagomeFront

def φ (p : ℤ × ℤ) : ℕ := ((64 * p.1 + p.2) % 4096).toNat
def stp (d : ℤ) : ℕ := φ (u d)

theorem φ_add (p : ℤ × ℤ) (d : ℤ) : φ (p + u d) = (φ p + stp d) % 4096 := by
  unfold stp φ
  have h1 : (p + u d).1 = p.1 + (u d).1 := rfl
  have h2 : (p + u d).2 = p.2 + (u d).2 := rfl
  rw [h1, h2]
  omega

/-- the set `s` together with the nodes of a path behind its first one -/
def mask : ℕ → ℕ → List ℤ → ℕ
  | _, s, [] => s
  | c, s, d :: ds => mask ((c + stp d) % 4096) (s ||| 2 ^ ((c + stp d) % 4096)) ds

/-- no node behind the first is in `s` or met twice -/
def fresh : ℕ → ℕ → List ℤ → Bool
  | _, _, [] => true
  | c, s, d :: ds => !(s.testBit ((c + stp d) % 4096)) && fresh ((c + stp d) % 4096) (s ||| 2 ^ ((c + stp d) % 4096)) ds

/-- no node behind the first is in `m` -/
def avoids (m : ℕ) : ℕ → List ℤ → Bool
  | _, [] => true
  | c, d :: ds => !(m.testBit ((c + stp d) % 4096)) && avoids m ((c + stp d) % 4096) ds

theorem bit_keep {s k : ℕ} (c : ℕ) (h : s.testBit k = true) : (s ||| 2 ^ c).testBit k = true := by simp [Nat.testBit_or, h]
theorem bit_new (s c : ℕ) : (s ||| 2 ^ c).testBit c = true := by simp [Nat.testBit_or]

theorem mask_keep : ∀ (ds : List ℤ) (c s k : ℕ), s.testBit k = true → (mask c s ds).testBit k = true
  | [], _, _, _, h => h
  | d :: ds, c, s, k, h => mask_keep ds _ _ k (bit_keep _ h)

theorem mask_node : ∀ (ds : List ℤ) (P : ℤ × ℤ) (s t : ℕ), t < ds.length → (mask (φ P) s ds).testBit (φ (node P ds (t + 1))) = true
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | d :: ds, P, s, 0, _ => by
    simp only [mask, node, node_zero, ← φ_add]
    exact mask_keep _ _ _ _ (bit_new _ _)
  | d :: ds, P, s, t + 1, h => by
    simp only [List.length_cons] at h
    simp only [mask, ← φ_add]
    exact mask_node ds (P + u d) _ t (by omega)

theorem mask_all (ds : List ℤ) (P : ℤ × ℤ) (t : ℕ) (h : t ≤ ds.length) : (mask (φ P) (2 ^ φ P) ds).testBit (φ (node P ds t)) = true := by
  cases t with
  | zero => rw [node_zero]; exact mask_keep _ _ _ _ (by simp)
  | succ t => exact mask_node ds P _ t (by omega)

theorem bit_ne {m : ℕ} {p q : ℤ × ℤ} (h1 : m.testBit (φ p) = true) (h2 : m.testBit (φ q) = false) : p ≠ q := by
  rintro rfl; rw [h1] at h2; cases h2

theorem fresh_sound : ∀ (ds : List ℤ) (P : ℤ × ℤ) (s : ℕ), fresh (φ P) s ds = true →
    (∀ q, s.testBit (φ q) = true → ∀ t, t < ds.length → q ≠ node P ds (t + 1)) ∧
    ∀ i j, i < j → j < ds.length → node P ds (i + 1) ≠ node P ds (j + 1)
  | [], _, _, _ => ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | d :: ds, P, s, h => by
    simp only [fresh, ← φ_add, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := fresh_sound ds (P + u d) _ h.2
    constructor
    · rintro q hq (_ | t) ht
      · simp only [node, node_zero]; exact bit_ne hq h.1
      · simp only [List.length_cons] at ht
        exact h1 q (bit_keep _ hq) t (by omega)
    · rintro (_ | i) (_ | j) hij hj
      · omega
      · simp only [List.length_cons] at hj
        simp only [node, node_zero]; exact h1 _ (bit_new _ _) j (by omega)
      · omega
      · simp only [List.length_cons] at hj
        exact h2 i j (by omega) (by omega)

theorem avoids_sound (m : ℕ) : ∀ (ds : List ℤ) (P : ℤ × ℤ), avoids m (φ P) ds = true → ∀ t, t < ds.length → m.testBit (φ (node P ds (t + 1))) = false
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | d :: ds, P, h, t, ht => by
    simp only [avoids, ← φ_add, Bool.and_eq_true, Bool.not_eq_true'] at h
    cases t with
    | zero => simp only [node, node_zero]; exact h.1
    | succ t =>
      simp only [List.length_cons] at ht
      exact avoids_sound m ds (P + u d) h.2 t (by omega)

/-! ## Rays -/

/-- first node of the ray number `j`; for `j` = number of rays the last node -/
def rayStart : ℤ × ℤ → ℤ → List ℕ → ℕ → ℤ × ℤ
  | P, _, _, 0 => P
  | P, _, [], _ + 1 => P
  | P, d, l :: ls, j + 1 => rayStart (P + ku l d) (d - 1) ls j

@[simp] theorem rayStart_zero (P : ℤ × ℤ) (d : ℤ) (ls : List ℕ) : rayStart P d ls 0 = P := by cases ls <;> rfl

theorem node_cons_right (P : ℤ × ℤ) (d : ℤ) (l : ℕ) (ls : List ℕ) (s : ℕ) :
    node P (dirs d (l :: ls)) (l + s) = node (P + ku l d) (dirs (d - 1) ls) s ∧ (dirs d (l :: ls)).getD (l + s) 0 = (dirs (d - 1) ls).getD s 0 := by
  have h1 := node_append_right (List.replicate l d) (dirs (d - 1) ls) P s
  have h2 := getD_right (List.replicate l d) (dirs (d - 1) ls) s
  rw [List.length_replicate] at h1 h2
  rw [node_replicate _ _ _ _ le_rfl] at h1
  exact ⟨h1, h2⟩

/-- the ray `j` and the place `m` on it of the edge number `s` -/
theorem ray_index : ∀ (ls : List ℕ) (P : ℤ × ℤ) (d : ℤ) (s : ℕ), s < (dirs d ls).length →
    ∃ j m l, j < ls.length ∧ m < l ∧ (dirs d ls).getD s 0 = d - j ∧ node P (dirs d ls) s = rayStart P d ls j + ku m (d - j) ∧
      rayStart P d ls (j + 1) = rayStart P d ls j + ku l (d - j) ∧ (m + 1 < l → (dirs d ls).getD (s + 1) 0 = d - j) ∧
      (m + 1 = l → s + 1 < (dirs d ls).length → j + 1 < ls.length)
  | [], _, _, _, h => by simp [dirs] at h
  | l :: ls, P, d, s, h => by
    have hl : (dirs d (l :: ls)).length = l + (dirs (d - 1) ls).length := by simp [dirs]
    rcases Nat.lt_or_ge s l with h' | h'
    · refine ⟨0, s, l, by simp, h', ?_, ?_, ?_, ?_, ?_⟩
      · rw [dirs, getD_left _ _ (by rw [List.length_replicate]; exact h'), getD_replicate' d h']; simp
      · rw [dirs, node_append_left _ _ _ _ (by rw [List.length_replicate]; omega), node_replicate _ _ _ _ h'.le]; simp
      · simp [rayStart]
      · intro h2
        rw [dirs, getD_left _ _ (by rw [List.length_replicate]; exact h2), getD_replicate' d h2]; simp
      · intro h2 h3
        rw [hl] at h3
        cases ls with
        | nil => simp [dirs] at h3; omega
        | cons a b => simp
    · obtain ⟨s, rfl⟩ : ∃ s', s = l + s' := ⟨s - l, by omega⟩
      obtain ⟨j, m, l', a1, a2, a3, a4, a5, a6, a7⟩ := ray_index ls (P + ku l d) (d - 1) s (by rw [hl] at h; omega)
      have e : d - 1 - (j : ℤ) = d - ((j + 1 : ℕ) : ℤ) := by push_cast; ring
      obtain ⟨n1, n2⟩ := node_cons_right P d l ls s
      obtain ⟨-, n3⟩ := node_cons_right P d l ls (s + 1)
      rw [e] at a3 a4 a5 a6
      refine ⟨j + 1, m, l', by simp; omega, a2, by rw [n2, a3], by rw [n1, a4]; rfl, a5, fun h2 => ?_, fun h2 h3 => ?_⟩
      · rw [show l + s + 1 = l + (s + 1) by omega, n3, a6 h2]
      · rw [hl] at h3
        have := a7 h2 (by omega)
        simp; omega

theorem node_end : ∀ (ls : List ℕ) (P : ℤ × ℤ) (d : ℤ), node P (dirs d ls) (dirs d ls).length = rayStart P d ls ls.length
  | [], P, d => by simp [dirs]
  | l :: ls, P, d => by
    have hl : (dirs d (l :: ls)).length = l + (dirs (d - 1) ls).length := by simp [dirs]
    rw [hl, (node_cons_right P d l ls _).1, node_end ls]; rfl

theorem head_dirs {l : List ℕ} (h : 1 ≤ l.headD 0) (d : ℤ) : 0 < (dirs d l).length ∧ (dirs d l).getD 0 0 = d := by
  cases l with
  | nil => simp at h
  | cons m l =>
    simp only [List.headD_cons] at h
    exact ⟨by simp [dirs]; omega, by rw [dirs, getD_left _ _ (by rw [List.length_replicate]; omega), getD_replicate' d (by omega)]⟩

theorem dirs_right : ∀ (ls : List ℕ) (d : ℤ), (∀ l ∈ ls, 1 ≤ l) → ∀ t, t + 1 < (dirs d ls).length →
    (dirs d ls).getD (t + 1) 0 = (dirs d ls).getD t 0 ∨ (dirs d ls).getD (t + 1) 0 = (dirs d ls).getD t 0 - 1
  | [], _, _, _, h => by simp [dirs] at h
  | l :: ls, d, hp, t, h => by
    have hl : (dirs d (l :: ls)).length = l + (dirs (d - 1) ls).length := by simp [dirs]
    have L : ∀ x, x < l → (dirs d (l :: ls)).getD x 0 = d := fun x hx => by
      rw [dirs, getD_left _ _ (by rw [List.length_replicate]; exact hx), getD_replicate' d hx]
    rcases Nat.lt_or_ge (t + 1) l with h1 | h1
    · left; rw [L _ h1, L _ (by omega)]
    · rcases Nat.lt_or_ge t l with h2 | h2
      · right
        have e : t + 1 = l + 0 := by omega
        rw [L t h2, e, (node_cons_right (0, 0) d l ls 0).2]
        rw [hl] at h
        cases ls with
        | nil => simp [dirs] at h; omega
        | cons a b => exact (head_dirs (by simpa using hp a (by simp)) _).2
      · obtain ⟨s, rfl⟩ : ∃ s, t = l + s := ⟨t - l, by omega⟩
        rw [show l + s + 1 = l + (s + 1) by omega, (node_cons_right (0, 0) d l ls _).2, (node_cons_right (0, 0) d l ls s).2]
        exact dirs_right ls (d - 1) (fun x hx => hp x (by simp [hx])) s (by rw [hl] at h; omega)

theorem dirs_last : ∀ (ls : List ℕ) (d : ℤ), ls ≠ [] → (∀ l ∈ ls, 1 ≤ l) → (dirs d ls).getD ((dirs d ls).length - 1) 0 = d + 1 - ls.length
  | [], _, h, _ => absurd rfl h
  | [l], d, _, hp => by
    have := hp l (by simp)
    simp only [dirs, List.append_nil, List.length_replicate, List.length_singleton]
    rw [getD_replicate' d (by omega)]; push_cast; ring
  | l :: l' :: ls, d, _, hp => by
    have hl : (dirs d (l :: l' :: ls)).length = l + (dirs (d - 1) (l' :: ls)).length := by simp [dirs]
    have hq := (head_dirs (l := l' :: ls) (by simpa using hp l' (by simp)) (d - 1)).1
    rw [hl, show l + (dirs (d - 1) (l' :: ls)).length - 1 = l + ((dirs (d - 1) (l' :: ls)).length - 1) by omega, (node_cons_right (0, 0) d l _ _).2,
      dirs_last (l' :: ls) (d - 1) (by simp) (fun x hx => hp x (by simp at hx ⊢; right; exact hx))]
    simp only [List.length_cons]; push_cast; ring

/-- a bound at the ends of all rays holds on the rays; strictly smaller before the end of a ray that goes up to the bound -/
theorem convex {g A B B' α : ℤ} {m l : ℕ} (hα : α ≤ 1) (hm : m < l) (e : B' = B + l * α) (h1 : B < A) (h2 : B' ≤ A) : B + m * α < A := by
  rcases le_or_gt α 0 with h | h
  · have : (m : ℤ) * α ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) h
    omega
  · obtain rfl : α = 1 := by omega
    omega

/-! ## The test -/

def fastFits (last : Bool) (F : List ℕ) (P : ℤ × ℤ) (d : ℤ) (N : List ℕ) : Bool :=
  let dF := dirs 0 F
  let dN := dirs d N
  let mF := mask (φ (0, 0)) (2 ^ φ (0, 0)) dF
  let mN := mask (φ P) (2 ^ φ P) dN
  let g : ℤ := 1 - F.length
  let E := rayStart (0, 0) 0 F F.length
  F.all (fun l => Nat.ble 1 l) && N.all (fun l => Nat.ble 1 l) && !F.isEmpty && !N.isEmpty && decide (d + 1 - N.length = g) &&
  fresh (φ P) (2 ^ φ P) dN &&
  (List.range (N.length - 1)).all (fun j => !(mN.testBit (φ (rayStart P d N (j + 1) + u (d - j))))) &&
  avoids mF (φ P) (dirs d (N.take d.toNat)) &&
  (List.range F.length).all (fun k => decide (d + k < 0) || Nat.ble N.length (d + k).toNat ||
    decide (advance (-k + 2) (rayStart (0, 0) 0 F k) ≤ advance (-k + 2) (rayStart P d N (d + k).toNat))) &&
  (if last then decide (advance g (rayStart P d N N.length) = advance g E) && (List.range N.length).all (fun j => decide (advance g (rayStart P d N j) < advance g E))
    else decide (rayStart P d N N.length = E))

theorem fastFits_sound {last : Bool} {F N : List ℕ} {P : ℤ × ℤ} {d : ℤ} (h : fastFits last F P d N = true) :
    Fits last (dirs 0 F) P (dirs d N) ∧ 1 ≤ N.headD 0 := by
  unfold fastFits at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.mem_range, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  have nF : F ≠ [] := by rintro rfl; simp at h3
  have nN : N ≠ [] := by rintro rfl; simp at h4
  have hF : 1 ≤ F.headD 0 := by cases F with | nil => exact absurd rfl nF | cons a l => simpa using h1 a (by simp)
  have hN : 1 ≤ N.headD 0 := by cases N with | nil => exact absurd rfl nN | cons a l => simpa using h2 a (by simp)
  have lF := dirs_last F 0 nF h1
  have lN := dirs_last N d nN h2
  have v3 : ∀ e : ℤ, adv (e + 2) (ux e) (uy e) = 0 := fun e => (adv_values e).2.2.1
  obtain ⟨s1, s2⟩ := fresh_sound _ _ _ h6
  refine ⟨⟨(head_dirs hF 0).1, (head_dirs hN d).1, dirs_right F 0 h1, dirs_right N d h2, ?_, by rw [lF, lN, h5]; ring, ?_, ?_, ?_, ?_, ?_⟩, hN⟩
  · rintro (_ | s) (_ | t) hst ht
    · omega
    · rw [node_zero]; exact s1 P (by simp) t (by omega)
    · omega
    · exact s2 s t (by omega) (by omega)
  · intro hl
    subst hl
    rw [node_end, node_end]; simpa using h10
  · intro hl
    subst hl
    simp only [if_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h10
    obtain ⟨t1, t2⟩ := h10
    rw [lF, show (0 : ℤ) + 1 - F.length = 1 - F.length by ring, node_end, node_end]
    refine ⟨t1, fun s hs => ?_⟩
    rw [t1]
    obtain ⟨j, m, l, a1, a2, -, a4, a5, -, -⟩ := ray_index N P d s hs
    rw [a4, advance_ku]
    refine convex (g := 0) (adv_le_one _ _) a2 (by rw [← advance_ku, ← a5]) (t2 j a1) ?_
    rcases Nat.lt_or_ge (j + 1) N.length with h | h
    · exact (t2 _ h).le
    · rw [show j + 1 = N.length by omega, t1]
  · intro s t hs ht hd
    obtain ⟨j, m, l, a1, -, a3, a4, -, -, -⟩ := ray_index N P d s hs
    obtain ⟨k, m', l', b1, -, b3, b4, -, -, -⟩ := ray_index F (0, 0) 0 t ht
    have e : d - (j : ℤ) = 0 - k := by rw [← a3, ← b3, hd]
    rw [b3, a4, b4, e, advance_ku, advance_ku, v3]
    rcases h9 k b1 with (h | h) | h
    · omega
    · omega
    · rw [show (d + (k : ℤ)).toNat = j by omega, show -(k : ℤ) + 2 = 0 - k + 2 by ring] at h
      omega
  · intro s t hs ht hd
    rw [(head_dirs hF 0).2] at hd
    have hp : 0 < d := by
      obtain ⟨j, -, -, -, -, a3, -⟩ := ray_index N P d s hs
      omega
    have sp : dirs d N = dirs d (N.take d.toNat) ++ dirs (d - (N.take d.toNat).length) (N.drop d.toNat) := by
      have : ∀ (a b : List ℕ) (d : ℤ), dirs d (a ++ b) = dirs d a ++ dirs (d - a.length) b := by
        intro a
        induction a with
        | nil => intro b d; simp [dirs]
        | cons l a ih =>
          intro b d
          simp only [List.cons_append, dirs, ih, List.append_assoc, List.length_cons]
          congr 3; push_cast; ring
      rw [← this, List.take_append_drop]
    have hs' : s < (dirs d (N.take d.toNat)).length := by
      by_contra h
      obtain ⟨r, rfl⟩ : ∃ r, s = (dirs d (N.take d.toNat)).length + r := ⟨s - (dirs d (N.take d.toNat)).length, by omega⟩
      rw [sp, getD_right] at hd
      rw [sp, List.length_append] at hs
      obtain ⟨j, _, _, a1, _, a3, -⟩ := ray_index (N.drop d.toNat) (0, 0) (d - (N.take d.toNat).length) r (by omega)
      rw [a3, List.length_take] at hd
      rw [List.length_drop] at a1
      omega
    have := avoids_sound _ _ _ h8 s hs'
    rw [sp, node_append_left _ _ _ _ (by omega)]
    exact (bit_ne (mask_all (dirs 0 F) (0, 0) t ht) this).symm
  · intro s hs hc t ht
    obtain ⟨j, m, l, a1, a2, a3, a4, a5, a6, a7⟩ := ray_index N P d s (by omega)
    have hm : m + 1 = l := by
      by_contra h
      have := a6 (by omega)
      omega
    have e : node P (dirs d N) (s + 1) = rayStart P d N (j + 1) := by
      rw [node_succ _ _ _ (by omega), a3, a4, a5, ← hm, ku_succ]
    rw [e, a3]
    exact bit_ne (mask_all (dirs d N) P t ht) (h7 j (by have := a7 hm hs; omega))

/-- bound on all nodes of a path from the ends of its rays -/
theorem below {g A : ℤ} {P : ℤ × ℤ} {d : ℤ} {N : List ℕ} (h : ∀ k, k < N.length + 1 → advance g (rayStart P d N k) < A) :
    ∀ t, t ≤ (dirs d N).length → advance g (node P (dirs d N) t) < A := by
  intro t ht
  rcases Nat.eq_or_lt_of_le ht with h' | h'
  · rw [h', node_end]; exact h _ (by omega)
  · obtain ⟨j, m, l, a1, a2, -, a4, a5, -, -⟩ := ray_index N P d t h'
    rw [a4, advance_ku]
    exact convex (g := 0) (adv_le_one _ _) a2 (by rw [← advance_ku, ← a5]) (h j (by omega)) (h (j + 1) (by omega)).le

end KagomeFront
