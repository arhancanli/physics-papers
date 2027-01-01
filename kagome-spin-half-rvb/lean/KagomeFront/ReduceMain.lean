/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.ReduceStrip

/-! # Lemma 8.4 for a chain, and `BeginningsT` from a list of beginnings (line A)

`solved_up`: (8.1) for the lengths in the test gives (8.1) for the true lengths.  `beginnings_of`: if a list of beginnings covers all plans (`covAll`), all are decided, and the 28 beginnings "long ray, then
the last ray" are also decided for a last ray that is longer by 2 without the target line (`NoCut.Decided`), then `BeginningsT` holds: every plan of a board has a true beginning with (8.1). -/

namespace KagomeFront.Pic

open Cost

/-! ## Only the last edges of a chain count -/

section
variable {A A' : ℕ → ℤ} {b : Beg}

theorem nd_congr : ∀ {m : ℕ}, (∀ i, i < m → A i = A' i) → nd A m = nd A' m
  | 0, _ => rfl
  | m + 1, h => by rw [nd, nd, nd_congr (fun i hi => h i (by omega)), h m (by omega)]

theorem out_congr : ∀ {m : ℕ}, (∀ i, i < m → A i = A' i) → out A m = out A' m
  | 0, _ => rfl
  | m + 1, h => h m (by omega)

theorem known_congr {m : ℕ} {q : ℤ × ℤ} (h : ∀ i, i < m → A i = A' i) (k : Known b A m q) : Known b A' m q := by
  rcases k with k | ⟨j, j1, j2⟩ | ⟨j, j1, j2, j3⟩
  · exact Or.inl k
  · exact Or.inr (Or.inl ⟨j, j1, by rw [j2]; exact nd_congr (fun i hi => h i (by omega))⟩)
  · refine Or.inr (Or.inr ⟨j, j1, ?_, ?_⟩)
    · rw [← h j j1, ← out_congr (fun i hi => h i (by omega))]; exact j2
    · rw [← h j j1, ← nd_congr (fun i hi => h i (by omega))]; exact j3

theorem legal_congr {m : ℕ} (h : ∀ i, i ≤ m → A i = A' i) (k : Legal b A m) : Legal b A' m := by
  have e1 : A' m = A m := (h m le_rfl).symm
  have e2 : out A' m = out A m := (out_congr (fun i hi => h i (by omega))).symm
  have e3 : nd A' m = nd A m := (nd_congr (fun i hi => h i (by omega))).symm
  have e4 : nd A' (m + 1) = nd A (m + 1) := (nd_congr (fun i hi => h i (by omega))).symm
  have kn : ∀ q, Known b A' m q → Known b A m q := fun q c => known_congr (fun i hi => (h i (by omega)).symm) c
  refine ⟨by rw [e1, e2]; exact k.turn, fun c => k.free (kn _ (by rw [← e4]; exact c)), fun c d => k.line (by rw [← e1, ← e2]; exact c) (kn _ (by rw [← e1, ← e3]; exact d)),
    fun c => ⟨(k.two (by rw [← e1, ← e2]; exact c)).1, fun i hi => ?_⟩, fun c => by rw [e1]; exact k.low c, by rw [e4]; exact k.open_⟩
  rw [← h i (by omega), ← out_congr (fun t ht => h t (by omega))]
  exact (k.two (by rw [← e1, ← e2]; exact c)).2 i hi

theorem NoCut.legal_congr {m : ℕ} (h : ∀ i, i ≤ m → A i = A' i) (k : NoCut.Legal b A m) : NoCut.Legal b A' m := by
  have e1 : A' m = A m := (h m le_rfl).symm
  have e2 : out A' m = out A m := (out_congr (fun i hi => h i (by omega))).symm
  have e3 : nd A' m = nd A m := (nd_congr (fun i hi => h i (by omega))).symm
  have e4 : nd A' (m + 1) = nd A (m + 1) := (nd_congr (fun i hi => h i (by omega))).symm
  have kn : ∀ q, Known b A' m q → Known b A m q := fun q c => known_congr (fun i hi => (h i (by omega)).symm) c
  refine ⟨by rw [e1, e2]; exact k.turn, fun c => k.free (kn _ (by rw [← e4]; exact c)), fun c d => k.line (by rw [← e1, ← e2]; exact c) (kn _ (by rw [← e1, ← e3]; exact d)),
    fun c => ⟨(k.two (by rw [← e1, ← e2]; exact c)).1, fun i hi => ?_⟩, fun c => by rw [e1]; exact k.low c, by rw [e4]; exact k.open_⟩
  rw [← h i (by omega), ← out_congr (fun t ht => h t (by omega))]
  exact (k.two (by rw [← e1, ← e2]; exact c)).2 i hi

theorem plan_congr {m T N i c kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (h : ∀ i, i < m → A i = A' i) (p : Plan b A m T N i c kd P d R) : Plan b A' m T N i c kd P d R := by
  refine ⟨p.fits, p.first, p.two, p.cost_eq, p.long, ?_, p.alive⟩
  rcases p.start with ⟨s1, j, j1, j2, j3⟩ | ⟨s1, j, j1, j2, j3, j4, j5⟩ | ⟨s1, s2, s3, s4, s5, s6⟩
  · refine Or.inl ⟨s1, j, j1, ?_, ?_⟩
    · rw [← nd_congr (fun i hi => h i (by omega))]; exact j2
    · rw [← out_congr (fun i hi => h i (by omega))]; exact j3
  · refine Or.inr (Or.inl ⟨s1, j, j1, ?_, ?_, ?_, fun c => j5 (known_congr (fun i hi => (h i hi).symm) c)⟩)
    · rw [← h j j1, ← out_congr (fun i hi => h i (by omega))]; exact j2
    · rw [← h j j1]; exact j3
    · rw [← h j j1, ← nd_congr (fun i hi => h i (by omega))]; exact j4
  · exact Or.inr (Or.inr ⟨s1, s2, s3, s4, by rw [← nd_congr (fun i hi => h i (by omega))]; exact s5, s6⟩)

theorem solved_congr {m T N : ℕ} (h : ∀ i, i < m → A i = A' i) (s : Solved b A m T N) : Solved b A' m T N := by
  rcases s with s | ⟨cs, l1, l2, l3⟩
  · exact Or.inl s
  · exact Or.inr ⟨cs, l1, fun i hi => by obtain ⟨kd, P, d, R, p⟩ := l2 i hi; exact ⟨kd, P, d, R, plan_congr h p⟩, l3⟩

/-- a decided beginning serves for every class of a board, also for a chain without a corner: put a corner of the type `T` behind its end, which is out of sight -/
theorem _root_.KagomeFront.Board.Cls.use {B : Board} {r T N : ℕ} (C : B.Cls r T N) (far : B.a + 34 ≤ B.o) {Q : (ℕ → ℤ) → ℕ → Prop} (cong : ∀ (A A' : ℕ → ℤ) (m : ℕ), (∀ i, i ≤ m → A i = A' i) → Q A m → Q A' m)
    (leg : ∀ j, j < 34 → Q B.back j)
    (d : ∀ A : ℕ → ℤ, (∀ j, j < 34 → (∀ i, i ≤ j → b.near (nd A i)) → Q A j) → ∀ r T N, Class A r T N → ∃ m, m ≤ 34 ∧ (∀ i, i ≤ m → b.near (nd A i)) ∧ Solved b A m T N) :
    ∃ m, m ≤ 34 ∧ (∀ i, i ≤ m → b.near (nd B.back i)) ∧ Solved b B.back m T N := by
  rcases C with ⟨-, C⟩ | ⟨c1, c2, c3, c4⟩
  · exact d B.back (fun j hj _ => leg j hj) r T N C
  · obtain ⟨A, hA⟩ : ∃ A : ℕ → ℤ, ∀ j, A j = if j < r then B.back j else if T = 1 then 1 else -1 := ⟨_, fun _ => rfl⟩
    have e : ∀ j, j < 34 → B.back j = A j := fun j hj => by rw [hA, if_pos (by omega)]
    have ar : A r = if T = 1 then 1 else -1 := by rw [hA, if_neg (lt_irrefl r)]
    obtain ⟨m, m1, m2, m3⟩ := d A (fun j hj _ => cong B.back A j (fun i hi => e i (by omega)) (leg j hj)) r T N
      { straight := fun j hj => by rw [hA, if_pos hj]; exact c2 j hj
        corner := by rw [ar]; split_ifs <;> norm_num
        N := c4
        T := by
          rw [ar]
          by_cases t : T = 1
          · rw [if_pos t, if_pos rfl]; exact t
          · rw [if_neg t, if_neg (by norm_num)]; omega }
    refine ⟨m, m1, fun i hi => ?_, solved_congr (fun i hi => (e i (by omega)).symm) m3⟩
    rw [nd_congr (A' := A) (fun j hj => e j (by omega))]; exact m2 i hi
end

/-! ## Beginnings of a path -/

theorem nodes_prefix {ds ds' : List ℤ} {P q : ℤ × ℤ} (h : ds <+: ds') (hq : q ∈ nodes P ds) : q ∈ nodes P ds' := by
  obtain ⟨Z, rfl⟩ := h
  rw [mem_nodes_iff] at *
  obtain ⟨t, t1, t2⟩ := hq
  exact ⟨t, by simp; omega, by rw [node_append_left _ _ _ _ t1]; exact t2⟩

theorem tips_prefix {ds ds' : List ℤ} {P q : ℤ × ℤ} (h : ds <+: ds') (hq : q ∈ tips P ds) : q ∈ tips P ds' := by
  obtain ⟨Z, rfl⟩ := h
  rw [mem_tips_iff] at *
  obtain ⟨s, s1, s2, s3⟩ := hq
  exact ⟨s, by simp; omega, by rw [getD_left _ _ s1, getD_left _ _ (by omega)]; exact s2, by rw [node_append_left _ _ _ _ (by omega), getD_left _ _ (by omega)]; exact s3⟩

theorem path_short (p : List ℕ) : Beg.path ⟨false, p, 0⟩ = dirs 0 p ++ List.replicate 2 (er p) := by
  have g : Beg.g ⟨false, p, 0⟩ - 1 = er p := by unfold Beg.g er; ring
  unfold Beg.path
  rw [g]; rfl

theorem path_prefix {p z : List ℕ} {x : ℕ} (hx : 2 ≤ x) : Beg.path ⟨false, p, 0⟩ <+: dirs 0 (p ++ x :: z) := by
  rw [path_short, dirs_append, dirs, zero_sub]
  change dirs 0 p ++ List.replicate 2 (er p) <+: dirs 0 p ++ (List.replicate x (er p) ++ dirs (er p - 1) z)
  refine ⟨List.replicate (x - 2) (er p) ++ dirs (er p - 1) z, ?_⟩
  rw [List.append_assoc, ← List.append_assoc (List.replicate 2 _), List.replicate_append_replicate, show 2 + (x - 2) = x by omega]

theorem Known.mono {b b' : Beg} {A : ℕ → ℤ} {m : ℕ} {q : ℤ × ℤ} (h : ∀ q, q ∈ b.known → q ∈ b'.known) (k : Known b A m q) : Known b' A m q := k.imp_left (h q)

theorem two_cons {la la' : Bool} {x : ℕ} {z z' : List ℕ} {lg lg' : ℕ} (hz : z ≠ []) (h : List.headD (x :: z) 0 ≠ 1 ∨ Beg.lone ⟨la, x :: z, lg⟩ = true) :
    List.headD (x :: z') 0 ≠ 1 ∨ Beg.lone ⟨la', x :: z', lg'⟩ = true := by
  left
  rcases h with h | h
  · simpa using h
  · exfalso
    unfold Beg.lone at h
    obtain ⟨y, w, rfl⟩ := List.exists_cons_of_ne_nil hz
    simp at h

theorem legal_prefix {p z : List ℕ} {x : ℕ} (hx : 2 ≤ x) (hp : p ≠ []) {A : ℕ → ℤ} {m : ℕ} (h : Legal ⟨true, p ++ x :: z, 0⟩ A m) : Legal ⟨false, p, 0⟩ A m := by
  have sub : ∀ q, q ∈ Beg.known ⟨false, p, 0⟩ → q ∈ Beg.known ⟨true, p ++ x :: z, 0⟩ := by
    intro q hq
    rw [mem_known] at *
    have pre : Beg.path ⟨false, p, 0⟩ <+: Beg.path ⟨true, p ++ x :: z, 0⟩ := (path_prefix hx).trans ⟨_, rfl⟩
    exact ⟨hq.1.imp (nodes_prefix pre) (tips_prefix pre), Or.inl rfl⟩
  obtain ⟨y, p', rfl⟩ := List.exists_cons_of_ne_nil hp
  refine ⟨h.turn, fun k => h.free (k.mono sub), fun e k => h.line e (k.mono sub), fun e => ⟨fun m0 => two_cons (by simp) ((h.two e).1 m0), (h.two e).2⟩, fun k => by simp at k, ?_⟩
  rintro (⟨⟨k, -⟩, -⟩ | ⟨k, -⟩)
  · simp at k
  · exact k rfl

/-! ## The chain sees the beginning in the test -/

/-- the chain has the local properties for the beginning in the test, without the target line -/
theorem legal_long {la : Bool} {r q : List ℕ} {L₀ M₀ L : ℕ} (h9 : 9 ≤ L₀) (hL : L₀ ≤ L) (hla : la = true → (r ++ L :: q).length = (r ++ L₀ :: tl M₀).length) {A : ℕ → ℤ} {m : ℕ}
    (h : Legal ⟨true, r ++ L :: q, 0⟩ A m) (no : ¬ Board.InStrip r L (nd A (m + 1))) : NoCut.Legal (LongB la r L₀ (tl M₀)) A m := by
  have sub : ∀ q', q' ∈ (LongB la r L₀ (tl M₀)).known → q' ∈ Beg.known ⟨true, r ++ L :: q, 0⟩ := fun q' hq => known_down (last₁ := true) (t := q) (by omega) hL (tl_len M₀) hq
  refine ⟨h.turn, fun k => h.free (k.mono sub), fun e k => h.line e (k.mono sub), fun e => ⟨fun m0 => ?_, (h.two e).2⟩, fun k => ?_, ?_⟩
  · cases r with
    | nil => left; simp; omega
    | cons y r => exact two_cons (by simp) ((h.two e).1 m0)
  · have := h.low rfl
    have e : Beg.g (LongB la r L₀ (tl M₀)) = Beg.g ⟨true, r ++ L :: q, 0⟩ := by unfold Beg.g; simp only; rw [hla k]
    rw [e]; exact this
  · rintro ⟨-, k1, k2, k3, k4⟩
    rw [cy_long] at k1 k2
    rw [cs_long] at k3 k4
    rw [len_long] at k4
    exact no ⟨k1, k2, k3, by omega⟩

/-- the ends of the plans lie on the same target line -/
theorem end_level (r : List ℕ) (L M : ℕ) : advance (er r - 1) (lastNode (0, 0) (dirs 0 (r ++ L :: tl M))) = advance (er r - 1) (orgR r) + M := by
  have k1 : adv (er r - 1) (ux (er r)) (uy (er r)) = 0 := (adv_values (er r)).2.2.2.2
  have k2 : adv (er r - 1) (ux (er r - 1)) (uy (er r - 1)) = 1 := (adv_values (er r - 1)).2.2.2.1
  rw [lastNode_eq, dirs_form, len_f, node_c le_rfl, ← org_node]
  simp only [advance_ku, k1, k2]; ring

theorem legal_cut {la : Bool} {r q : List ℕ} {L₀ M₀ L : ℕ} (hq : la = true → M₀ ≠ 0 → q = [M₀]) {A : ℕ → ℤ} {m : ℕ} (h : Legal ⟨true, r ++ L :: q, 0⟩ A m) (h' : NoCut.Legal (LongB la r L₀ (tl M₀)) A m) :
    Legal (LongB la r L₀ (tl M₀)) A m := by
  refine ⟨h'.turn, h'.free, h'.line, h'.two, h'.low, ?_⟩
  rintro (⟨⟨k1, k2⟩, k3⟩ | k)
  · have k1 : la = true := k1
    have k2 : r.length + 1 ≠ (r ++ L₀ :: tl M₀).length := k2
    have M0 : M₀ ≠ 0 := by rintro rfl; exact k2 (by simp [tl])
    have hq := hq k1 M0
    have t1 : tl M₀ = [M₀] := if_neg M0
    refine h.open_ (Or.inl ⟨⟨rfl, by simp⟩, ?_⟩)
    have g1 : Beg.g ⟨true, r ++ L :: q, 0⟩ = er r - 1 := by unfold Beg.g er; rw [hq]; simp; ring
    have g2 : Beg.g (LongB la r L₀ (tl M₀)) = er r - 1 := by unfold Beg.g er; rw [t1]; simp; ring
    rw [g2] at k3
    rw [g1]
    simp only at k3 ⊢
    rw [end_level] at k3
    rw [hq, ← t1, end_level]; exact k3
  · exact h'.open_ k

/-! ## From the test to the true lengths -/

section
variable {la : Bool} {r : List ℕ} {L₀ M₀ i₁ i₂ : ℕ}

theorem lone_up (hM : 1 ≤ i₂ → 6 ≤ M₀) : (TrueB la r (L₀ + 2 * i₁) (tl (M₀ + 2 * i₂))).lone = (LongB la r L₀ (tl M₀)).lone := by
  unfold Beg.lone tl
  by_cases M0 : M₀ = 0
  · have : i₂ = 0 := by by_contra h; have := hM (by omega); omega
    subst this; subst M0; simp
  · rw [if_neg M0, if_neg (by omega)]; simp

theorem head_up (h9 : 9 ≤ L₀) : (r ++ (L₀ + 2 * i₁) :: tl (M₀ + 2 * i₂)).headD 0 % 2 = (r ++ L₀ :: tl M₀).headD 0 % 2 ∧
    min ((r ++ (L₀ + 2 * i₁) :: tl (M₀ + 2 * i₂)).headD 0 - 1) 4 = min ((r ++ L₀ :: tl M₀).headD 0 - 1) 4 := by
  cases r with
  | nil => simp only [List.nil_append, List.headD_cons]; omega
  | cons x r => exact ⟨rfl, rfl⟩

theorem unitK_up (h9 : 9 ≤ L₀) (hM : 1 ≤ i₂ → 6 ≤ M₀) (N : ℕ) : unitK (TrueB la r (L₀ + 2 * i₁) (tl (M₀ + 2 * i₂))) N = unitK (LongB la r L₀ (tl M₀)) N := by
  unfold unitK
  rw [lone_up hM, (head_up (r := r) (M₀ := M₀) (i₁ := i₁) (i₂ := i₂) h9).1]

theorem old_up (h9 : 9 ≤ L₀) (hM : 1 ≤ i₂ → 6 ≤ M₀) {T N : ℕ} (hT : T = 0 ∨ T = 1) :
    oldCost (TrueB la r (L₀ + 2 * i₁) (tl (M₀ + 2 * i₂))) T N = oldCost (LongB la r L₀ (tl M₀)) T N + (i₁ + i₂) * 1232354 := by
  have h1 := old_long (LongB la r L₀ (tl M₀)) r.length i₁ T N 0 (by simp) (by simp; omega) hT
  simp only [raise_mid] at h1
  rcases Nat.eq_zero_or_pos i₂ with h0 | h0
  · subst h0; simp only [Nat.mul_zero, Nat.add_zero]; exact h1
  · have M6 := hM h0
    have t1 : tl M₀ = [M₀] := if_neg (by omega)
    have t2 : tl (M₀ + 2 * i₂) = [M₀ + 2 * i₂] := if_neg (by omega)
    have len : (r ++ [L₀ + 2 * i₁]).length = r.length + 1 := by simp
    have h2 := old_long (TrueB la r (L₀ + 2 * i₁) (tl M₀)) (r.length + 1) i₂ T N 0 (by rw [t1]; simp) (by
      change 6 ≤ (r ++ (L₀ + 2 * i₁) :: tl M₀).getD (r.length + 1) 0
      rw [t1, show r ++ (L₀ + 2 * i₁) :: [M₀] = (r ++ [L₀ + 2 * i₁]) ++ [M₀] by simp, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by omega)]
      simp; omega) hT
    have e : raise (r.length + 1) (2 * i₂) (r ++ (L₀ + 2 * i₁) :: tl M₀) = r ++ (L₀ + 2 * i₁) :: tl (M₀ + 2 * i₂) := by
      rw [t1, t2, show r ++ (L₀ + 2 * i₁) :: [M₀] = (r ++ [L₀ + 2 * i₁]) ++ [M₀] by simp, ← len, raise_mid]; simp
    simp only [e] at h2
    rw [h2, h1]; ring

/-! The costs of the new plans of one test are bounded: by (8.1) itself, every probability being at least `10^-24` -/

theorem zip_get (e : ℕ) : ∀ (ps cs : List ℕ), cs.length = ps.length → (∀ p ∈ ps, 0 < p) → ∀ i, i < ps.length → cs.getD i 0 ≤ (List.zipWith (fun p c => p * (c + e)) ps cs).sum
  | [], _, _, _, _, h => absurd h (by simp)
  | _ :: _, [], h, _, _, _ => by simp at h
  | p :: ps, c :: cs, h, hp, i, hi => by
    rw [List.zipWith_cons_cons, List.sum_cons]
    have p0 := hp p List.mem_cons_self
    cases i with
    | zero => rw [List.getD_cons_zero]; have := Nat.le_mul_of_pos_left (c + e) p0; omega
    | succ i =>
      have := zip_get e ps cs (by simpa using h) (fun q hq => hp q (List.mem_cons_of_mem _ hq)) i (by simpa using hi)
      rw [List.getD_cons_succ]; omega

theorem probs_small (K : ℕ) : (∀ p ∈ probs (losses K), 0 < p) ∧ (probs (losses K)).sum ≤ 10 ^ 24 ∧ full (losses K) ≤ 10 ^ 24 := by
  rcases K with _ | _ | _ | K
  · decide
  · decide
  · decide
  · change (∀ p ∈ probs [434, 434, 434], 0 < p) ∧ (probs [434, 434, 434]).sum ≤ 10 ^ 24 ∧ full [434, 434, 434] ≤ 10 ^ 24; decide

theorem H_small (K t n k : ℕ) : H wA K t n k ≤ 2097742 := by
  unfold H
  generalize 24 * K + 12 * t + 3 * min n 3 + min k 4 / 2 = i
  rcases Nat.lt_or_ge i wA.length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    have : ∀ x ∈ wA, x ≤ 2097742 := by decide
    exact this _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]; omega

/-- bound for the costs of all new plans of the test `b` -/
def cap (b : Beg) : ℕ := (∑ i ∈ Finset.range 8, oldCost b (i / 4) (i % 4) + 2097742) * 10 ^ 24

theorem Solved.cap {b : Beg} {A : ℕ → ℤ} {m T N : ℕ} (hT : T = 0 ∨ T = 1) (hN : N ≤ 3) (h : Solved b A m T N) : SolvedR (cap b) b A m T N := by
  rcases h with h | ⟨cs, h1, h2, h3⟩
  · exact Or.inl h
  · refine Or.inr ⟨cs, h1, h2, fun i hi => ?_, h3⟩
    obtain ⟨p0, p1, p2⟩ := probs_small (unitK b N)
    have z := zip_get allow _ cs h1 p0 i hi
    have o : oldCost b T N ≤ ∑ i ∈ Finset.range 8, oldCost b (i / 4) (i % 4) := by
      have := Finset.single_le_sum (f := fun i => oldCost b (i / 4) (i % 4)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show 4 * T + N < 8 by omega))
      simpa [show (4 * T + N) / 4 = T by omega, show (4 * T + N) % 4 = N by omega] using this
    have a1 := Nat.mul_le_mul o p1
    have a2 := Nat.mul_le_mul p2 (H_small (unitK b N) T N (if b.lone then 4 else b.l.headD 0 - 1))
    unfold Pic.cap
    rw [Nat.add_mul, Nat.mul_comm 2097742]
    omega

/-- **Lemma 8.4, line A**: (8.1) for the lengths in the test gives (8.1) for the true lengths. -/
theorem solved_up {C : ℕ} (pre : Pre r) (h9 : 9 ≤ L₀) (hM : 1 ≤ i₂ → 6 ≤ M₀) {A : ℕ → ℤ} {m T N : ℕ} (hT : T = 0 ∨ T = 1) (hN : N ≤ 3)
    (lines : ∀ j, j < m → A j ≠ out A j → nd A j + u (A j) ∉ (LongB la r L₀ (tl M₀)).known) (h : SolvedR C (LongB la r L₀ (tl M₀)) A m T N) :
    SolvedR C (TrueB la r (L₀ + 2 * i₁) (tl (M₀ + 2 * i₂))) A m T N := by
  classical
  have eK := unitK_up (la := la) (r := r) (i₁ := i₁) (i₂ := i₂) h9 hM N
  unfold SolvedR at h ⊢
  simp only at h ⊢
  rw [eK]
  rcases h with h | ⟨cs, l1, l2, l4, l3⟩
  · exact Or.inl h
  · right
    have pl := probs_len (unitK (LongB la r L₀ (tl M₀)) N)
    generalize hps : probs (losses (unitK (LongB la r L₀ (tl M₀)) N)) = ps at *
    have ex : ∀ i, ∃ c', i < ps.length → c' ≤ cs.getD i 0 + (i₁ + i₂) * 1232354 ∧ ∃ kd P d R, Plan (TrueB la r (L₀ + 2 * i₁) (tl (M₀ + 2 * i₂))) A m T N i c' kd P d R := by
      intro i
      by_cases hi : i < ps.length
      · obtain ⟨kd, P, d, R, p⟩ := l2 i hi
        obtain ⟨c', R', c1, c2⟩ := plan_up pre h9 hM hN (by omega) lines p
        exact ⟨c', fun _ => ⟨c1, kd, P, d, R', c2⟩⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose f hf using ex
    have g : ∀ i, i < ps.length → ((List.range ps.length).map f).getD i 0 = f i := fun i hi => by rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp
    refine ⟨(List.range ps.length).map f, by simp, fun i hi => by rw [g i hi]; exact (hf i hi).2, fun i hi => by
      rw [g i hi, old_up h9 hM hT]; have := (hf i hi).1; have := l4 i hi; omega, ?_⟩
    have eH : H wA (unitK (LongB la r L₀ (tl M₀)) N) T N (if (TrueB la r (L₀ + 2 * i₁) (tl (M₀ + 2 * i₂))).lone then 4 else (r ++ (L₀ + 2 * i₁) :: tl (M₀ + 2 * i₂)).headD 0 - 1) =
        H wA (unitK (LongB la r L₀ (tl M₀)) N) T N (if (LongB la r L₀ (tl M₀)).lone then 4 else (r ++ L₀ :: tl M₀).headD 0 - 1) := by
      refine H_cap _ _ rfl ?_
      rw [lone_up hM]
      split_ifs
      · rfl
      · exact (head_up h9).2
    rw [eH]
    exact long_sum l1 (by simp) (fun k hk => by rw [g k hk]; exact (hf k hk).1) (old_up h9 hM hT) l3
end

/-- the lines at the corners of the chain are not on the plan of the test -/
theorem lines_of {b : Beg} {A : ℕ → ℤ} {m : ℕ} (hm : m ≤ 34) (L : ∀ j, j < 34 → (∀ i, i ≤ j → b.near (nd A i)) → NoCut.Legal b A j) (near : ∀ i, i ≤ m → b.near (nd A i)) :
    ∀ j, j < m → A j ≠ out A j → nd A j + u (A j) ∉ b.known :=
  fun j hj e k => (L j (by omega) (fun i hi => near i (by omega))).line e (Or.inl k)

/-! ## The dead nodes as a list: a quick test for `Pre` -/

def deadL : List (ℤ × ℤ) := [(-2, 0), (-2, 1), (-2, 2), (-1, -1), (-1, 0), (-1, 1), (-1, 2), (0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (1, -2), (1, -1), (1, 0), (1, 1), (1, 2), (2, -2), (2, -1), (2, 0), (2, 1), (2, 2), (3, -2), (3, -1), (3, 0), (3, 1), (4, -2), (4, -1), (4, 0)]

theorem deadL_all : ((List.range 4).all fun c => (List.range 6).all fun i => square.all fun q => !(dead c i q) || deadL.contains q) = true := by decide +kernel

def preC (r : List ℕ) : Bool :=
  (nodes (0, 0) (dirs 0 r)).all (fun q => decide (cX r q ≤ 8) && decide (cS r q ≤ 6)) && (tips (0, 0) (dirs 0 r ++ [er r])).all (fun q => decide (cX r q ≤ 8) && decide (cS r q ≤ 8)) &&
    deadL.all (fun q => decide (cS r q ≤ 6)) && r.all (fun x => decide (1 ≤ x))

theorem preC_sound {r : List ℕ} (h : preC r = true) : Pre r := by
  refine preB_sound ?_
  unfold preC at h
  unfold preB
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨⟨h.1.1, ?_⟩, h.2⟩
  have h3 := h.1.2
  have a := deadL_all
  rw [List.all_eq_true] at h3 a ⊢
  intro c hc
  have a := a c hc
  rw [List.all_eq_true] at a ⊢
  intro i hi
  have a := a i hi
  rw [List.all_eq_true] at a ⊢
  intro q hq
  have a := a q hq
  rw [Bool.or_eq_true] at a ⊢
  exact a.imp_right fun k => h3 q (by simpa using k)

end KagomeFront.Pic

namespace KagomeFront

open Pic

/-- the plan of a board does not meet itself nor its tips -/
theorem Board.not_simple {B : Board} {p z : List ℕ} {x : ℕ} (hx : 2 ≤ x) (hl : B.Rays (p ++ x :: z)) (tf : B.TipsFree) : Pic.simpleB p = true := by
  have hpre := path_prefix (p := p) (z := z) hx
  have h0 : 0 < (Beg.path ⟨false, p, 0⟩).length := by rw [path_short]; simp
  have ho := B.o_lt
  have hle := hpre.length_le
  have hn := hl.1
  have nd : ∀ t, t ≤ (Beg.path ⟨false, p, 0⟩).length → node (0, 0) (Beg.path ⟨false, p, 0⟩) t = B.turned.p (B.o + t) := fun t ht => ((setting hl hpre h0).node_F t ht).symm
  have dr : ∀ t, t < (Beg.path ⟨false, p, 0⟩).length → (Beg.path ⟨false, p, 0⟩).getD t 0 = B.turned.D (B.o + t) := fun t ht => ((setting hl hpre h0).known t ht).symm
  unfold Pic.simpleB
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rw [List.nodup_iff_getElem?_ne_getElem?]
    intro i j hij hj
    rw [length_nodes] at hj
    rw [get_nodes _ _ _ (by omega), get_nodes _ _ _ (by omega), nd _ (by omega), nd _ (by omega)]
    intro e
    exact B.turned.simple (B.o + i) (B.o + j) (by omega) (by omega) (Option.some.inj e)
  · intro q hq
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hc
    have hc : q ∈ nodes (0, 0) (Beg.path ⟨false, p, 0⟩) := by simpa using hc
    obtain ⟨s, s1, s2, rfl⟩ := mem_tips_iff.1 hq
    obtain ⟨t, t1, t2⟩ := mem_nodes_iff.1 hc
    rw [nd _ (by omega), nd _ t1, dr _ (by omega)] at t2
    rw [dr _ s1, dr _ (by omega)] at s2
    exact turned_tips tf (B.o + s) (by omega) (by omega) s2 (B.o + t) (by omega) t2.symm

theorem rest_of {p z : List ℕ} {x : ℕ} (hp : p ≠ []) (h : Lengths (p ++ x :: z)) : Rest (x :: z) := by
  obtain ⟨y, p', rfl⟩ := List.exists_cons_of_ne_nil hp
  exact Board.rest_drop (by simp) p' (Board.lengths_tail (by simp) h)

theorem head_left {r S : List ℕ} (h : r ≠ []) : (r ++ S).headD 0 = r.headD 0 := by
  cases r with
  | nil => exact absurd rfl h
  | cons => rfl

/-- `BeginningsT` with the condition that Lemma R needs: at least two rays, or a first ray of at least six edges -/
def _root_.KagomeFront.BeginningsK : Prop := ∃ J₀ : ℕ, ∀ (B : Board) (l : List ℕ), B.Rays l → B.TipsFree → Lengths l → B.a + 34 ≤ B.o → (∀ j, j < 34 → Legal ⟨true, l, 0⟩ B.back j) →
  (∀ j, j < B.o - B.a → Far ⟨true, l, 0⟩ B.back j) → ∀ r T N, B.Cls r T N →
    ((oldCost ⟨true, l, 0⟩ T N + J₀ : ℕ) : ℤ) ≤ 616177 * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) →
    ∃ k, 1 ≤ k ∧ k ≤ l.length ∧ (k = l.length ∨ 2 ≤ k ∨ 6 ≤ l.headD 0) ∧ ∃ m, m ≤ B.o - B.a ∧ SolvedR J₀ ⟨decide (k = l.length), l.take k, 0⟩ B.back m T N

theorem _root_.KagomeFront.BeginningsK.toT (h : BeginningsK) : BeginningsT := by
  obtain ⟨J₀, h⟩ := h
  refine ⟨J₀, fun B l a b c d e f r T N g1 g3 => ?_⟩
  obtain ⟨k, k1, k2, -, m, k3, k4⟩ := h B l a b c d e f r T N g1 g3
  exact ⟨k, k1, k2, m, k3, k4.solved⟩

theorem list_bound (f : Beg → ℕ) : ∀ S : List Beg, ∃ J, ∀ b ∈ S, f b ≤ J
  | [] => ⟨0, by simp⟩
  | b :: S => by
    obtain ⟨J, h⟩ := list_bound f S
    refine ⟨f b + J, fun c hc => ?_⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · omega
    · have := h c hc; omega

/-- the test with a last ray that is longer by two edges -/
def plus (b : Beg) : Beg := ⟨true, b.l.dropLast ++ [b.l.getLastD 0 + 2], b.lg⟩

/-- **Lemmas 8.3, 8.4 and 8.5 together (line A)**, and no new plan is dearer than the old one by more than a constant. -/
theorem beginnings_of (S : List Beg) (cover : covAll S = true) (dec : ∀ b ∈ S, Decided b) (ne : ∀ b ∈ S, b.l ≠ []) (pr : ∀ b ∈ S, b.lg ≠ 0 → Pre (b.l.take (b.lg - 1)))
    (nc : ∀ (r : List ℕ) (L' M' : ℕ), (⟨true, r ++ [L', M'], r.length + 1⟩ : Beg) ∈ S → NoCut.Decided ⟨true, r ++ [L', M' + 2], r.length + 1⟩)
    (two : ∀ b ∈ S, 2 ≤ b.l.length ∨ 6 ≤ b.l.headD 0) : BeginningsK := by
  obtain ⟨J₁, bd⟩ := list_bound (fun b => cap b + cap (plus b)) S
  have cb : ∀ b ∈ S, cap b ≤ 14 * 616177 + J₁ := fun b hb => by have := bd b hb; omega
  refine ⟨14 * 616177 + J₁, fun B l hl tf hL hao leg far r₀ T N C cheap => ?_⟩
  have cheap14 : ((oldCost ⟨true, l, 0⟩ T N + 14 * 616177 : ℕ) : ℤ) ≤ 616177 * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) := by push_cast at cheap ⊢; omega
  have hT := C.type
  have hN := C.le
  have proper : ∀ p : List ℕ, p <+: l → p ≠ l → ∃ x z, l = p ++ x :: z := by
    rintro p ⟨w, rfl⟩ h
    have : w ≠ [] := by rintro rfl; simp at h
    obtain ⟨x, z, rfl⟩ := List.exists_cons_of_ne_nil this
    exact ⟨x, z, rfl⟩
  rcases covAll_sound cover hL with ⟨b, hb, st⟩ | ⟨p, p1, p2, p3⟩
  · rcases st with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨r, L, L', q', h1, h2, h3, h4, h0, h5⟩
    · -- the plan is in the list
      have e : b = ⟨true, l, 0⟩ := by cases b; simp_all
      have d := dec b hb
      rw [e] at d
      obtain ⟨m, m1, -, m3⟩ := C.use hao (Q := Legal ⟨true, l, 0⟩) (fun _ _ _ => legal_congr) leg d
      refine ⟨l.length, List.length_pos_iff.2 (lengths_pos hL).1, le_rfl, Or.inl rfl, m, by omega, ?_⟩
      rw [List.take_length, decide_eq_true rfl]; exact (m3.cap hT hN).mono (by rw [← e]; exact cb b hb)
    · -- a beginning of the plan is in the list
      obtain ⟨x, z, hz⟩ := proper b.l h3 h4
      have hp := ne b hb
      have hx := (Board.rest_last (rest_of hp (by rw [← hz]; exact hL))).1
      have e : b = ⟨false, b.l, 0⟩ := by cases b; simp_all
      have d := dec b hb
      rw [e] at d
      obtain ⟨m, m1, -, m3⟩ := C.use hao (Q := Legal ⟨false, b.l, 0⟩) (fun _ _ _ => legal_congr) (fun j hj => legal_prefix (z := z) hx hp (by rw [← hz]; exact leg j hj)) d
      have hlen : b.l.length < l.length := by rw [hz]; simp
      refine ⟨b.l.length, List.length_pos_iff.2 hp, hlen.le, Or.inr ((two b hb).imp_right fun h => by rw [hz, head_left hp]; exact h), m, by omega, ?_⟩
      rw [decide_eq_false (by omega), show l.take b.l.length = b.l by conv_lhs => rw [hz, List.take_left]]
      exact (m3.cap hT hN).mono (by rw [← e]; exact cb b hb)
    · -- a long ray
      have h1 : b.lg = r.length + 1 := by rw [h1]; simp; omega
      subst h2
      have pre : Pre r := by
        have := pr b hb (by omega)
        rw [h1, Nat.add_sub_cancel] at this
        rcases h5 with ⟨h5, -⟩ | ⟨M, M', q'', -, h5, -⟩ <;> rw [h5, List.take_left] at this <;> exact this
      by_cases str : ∃ i, B.a ≤ i ∧ i ≤ B.o ∧ Board.InStrip r L (B.turned.p i)
      · obtain ⟨k, k1, k2, kw, k3⟩ := Board.channel pre (by omega) hl tf hL (by omega) far C cheap14 str
        exact ⟨k, k1, k2, kw, _, le_rfl, k3.mono (Nat.zero_le _)⟩
      · have no : ∀ j, j < 34 → ¬ Board.InStrip r L (nd B.back (j + 1)) := fun j hj k => str ⟨B.o - (j + 1), by omega, by omega, by rw [← Board.nd_turned B _ (by omega)]; exact k⟩
        obtain ⟨i₁, hi₁⟩ : ∃ i₁, L = L' + 2 * i₁ := ⟨(L - L') / 2, by omega⟩
        rcases h5 with ⟨h5, h6⟩ | ⟨M, M', q'', h5, h6, h7, h8⟩
        · -- decided by the long ray alone
          have e : b = LongB b.last r L' (tl 0) := by cases b; simp_all [tl]
          have d := dec b hb
          rw [e] at d
          have leg0 : ∀ j, j < 34 → NoCut.Legal (LongB b.last r L' (tl 0)) B.back j := fun j hj =>
            legal_long h0 h3 (fun k => by rw [h6.1 k]; simp [tl]) (leg j hj) (no j hj)
          obtain ⟨m, m1, m2, m3⟩ := C.use hao (Q := Legal (LongB b.last r L' (tl 0))) (fun _ _ _ => legal_congr) (fun j hj => legal_cut (fun _ k => absurd rfl k) (leg j hj) (leg0 j hj)) d
          have up := solved_up (i₁ := i₁) (i₂ := 0) pre h0 (by omega) hT hN (lines_of m1 (fun j hj _ => leg0 j hj) m2) (m3.cap hT hN)
          have wide : 2 ≤ r.length + 1 ∨ 6 ≤ (r ++ L :: q').headD 0 := by
            have tw := two b hb
            rw [h5] at tw
            rcases r with _ | ⟨a, r⟩
            · right
              simp only [List.nil_append, List.length_singleton, List.headD_cons] at tw ⊢
              omega
            · left; simp only [List.length_cons]; omega
          refine ⟨r.length + 1, by omega, by simp, Or.inr wide, m, by omega, ?_⟩
          have e1 : decide (r.length + 1 = (r ++ L :: q').length) = b.last := by
            cases hla : b.last with
            | true => rw [h6.1 hla]; simp
            | false =>
              have : q' ≠ [] := fun h => by rw [h6.2 h] at hla; simp at hla
              obtain ⟨x, z, rfl⟩ := List.exists_cons_of_ne_nil this
              simp
          have e2 : (r ++ L :: q').take (r.length + 1) = r ++ (L' + 2 * i₁) :: tl (0 + 2 * 0) := by
            rw [show r ++ L :: q' = (r ++ [L]) ++ q' by simp, List.take_left' (by simp), hi₁]; simp [tl]
          rw [e1, e2]; exact up.mono (by rw [← e]; exact cb b hb)
        · -- decided with the ray behind it
          subst h5
          have M2 := (Board.rest_last (Board.lengths_drop hL)).1
          have M0 : M' ≠ 0 := by rcases h7 with h | h <;> omega
          have t1 : tl M' = [M'] := if_neg M0
          have e : b = LongB b.last r L' (tl M') := by cases b; simp_all
          have fin : ∀ (M₀ i₂ m : ℕ), M = M₀ + 2 * i₂ → M₀ ≠ 0 → m ≤ 34 → SolvedR (14 * 616177 + J₁) (TrueB b.last r (L' + 2 * i₁) (tl (M₀ + 2 * i₂))) B.back m T N →
              ∃ k, 1 ≤ k ∧ k ≤ (r ++ L :: M :: q'').length ∧ (k = (r ++ L :: M :: q'').length ∨ 2 ≤ k ∨ 6 ≤ (r ++ L :: M :: q'').headD 0) ∧ ∃ m, m ≤ B.o - B.a ∧ SolvedR (14 * 616177 + J₁) ⟨decide (k = (r ++ L :: M :: q'').length), (r ++ L :: M :: q'').take k, 0⟩ B.back m T N := by
            intro M₀ i₂ m hM hM0 hm up
            refine ⟨r.length + 2, by omega, by simp, Or.inr (Or.inl (by omega)), m, by omega, ?_⟩
            have e1 : decide (r.length + 2 = (r ++ L :: M :: q'').length) = b.last := by
              cases hla : b.last with
              | true => rw [h8.1 hla]; simp
              | false =>
                have : q'' ≠ [] := fun h => by rw [h8.2 h] at hla; simp at hla
                obtain ⟨x, z, rfl⟩ := List.exists_cons_of_ne_nil this
                simp
            have e2 : (r ++ L :: M :: q'').take (r.length + 2) = r ++ (L' + 2 * i₁) :: tl (M₀ + 2 * i₂) := by
              rw [show r ++ L :: M :: q'' = (r ++ [L, M]) ++ q'' by simp, List.take_left' (by simp), hi₁, hM]; unfold tl; rw [if_neg (by omega)]
            rw [e1, e2]; exact up
          have lng : ∀ M₀, M₀ ≠ 0 → b.last = true → (r ++ L :: M :: q'').length = (r ++ L' :: tl M₀).length := fun M₀ hM0 k => by rw [h8.1 k]; unfold tl; rw [if_neg hM0]; simp
          by_cases cut : b.last = true ∧ M ≠ M'
          · -- the last ray is longer than in the list: the trees without the target line
            obtain ⟨c1, c2⟩ := cut
            obtain ⟨c3, c4, c5⟩ := h7.resolve_left c2
            have be : b = (⟨true, r ++ [L', M'], r.length + 1⟩ : Beg) := by rw [e, c1, t1]
            have cp : cap (LongB true r L' (tl (M' + 2))) ≤ 14 * 616177 + J₁ := by
              have z := bd b hb
              rw [show plus b = LongB true r L' (tl (M' + 2)) by rw [be, show tl (M' + 2) = [M' + 2] from if_neg (by omega)]; simp [plus]] at z
              omega
            have d := nc r L' M' (by
              have : (⟨true, r ++ [L', M'], r.length + 1⟩ : Beg) = b := by rw [e, c1, t1]
              rw [this]; exact hb)
            have t2 : tl (M' + 2) = [M' + 2] := if_neg (by omega)
            obtain ⟨i₂, hi₂⟩ : ∃ i₂, M = M' + 2 + 2 * i₂ := ⟨(M - (M' + 2)) / 2, by omega⟩
            rw [← t2] at d
            have leg0 : ∀ j, j < 34 → NoCut.Legal (LongB true r L' (tl (M' + 2))) B.back j := fun j hj =>
              legal_long h0 h3 (fun _ => lng (M' + 2) (by omega) c1) (leg j hj) (no j hj)
            obtain ⟨m, m1, m2, m3⟩ := C.use hao (Q := NoCut.Legal (LongB true r L' (tl (M' + 2)))) (fun _ _ _ => NoCut.legal_congr) leg0 d
            have up := solved_up (i₁ := i₁) (i₂ := i₂) pre h0 (by omega) hT hN (lines_of m1 (fun j hj _ => leg0 j hj) m2) (m3.cap hT hN)
            exact fin (M' + 2) i₂ m hi₂ (by omega) m1 (by rw [c1]; exact up.mono cp)
          · have d := dec b hb
            rw [e] at d
            obtain ⟨i₂, hi₂⟩ : ∃ i₂, M = M' + 2 * i₂ := ⟨(M - M') / 2, by omega⟩
            have leg0 : ∀ j, j < 34 → NoCut.Legal (LongB b.last r L' (tl M')) B.back j := fun j hj => legal_long h0 h3 (lng M' M0) (leg j hj) (no j hj)
            obtain ⟨m, m1, m2, m3⟩ := C.use hao (Q := Legal (LongB b.last r L' (tl M'))) (fun _ _ _ => legal_congr) (fun j hj => legal_cut (fun k _ => by
              have : M = M' := by by_contra c; exact cut ⟨k, c⟩
              rw [this, h8.1 k]) (leg j hj) (leg0 j hj)) d
            have up := solved_up (i₁ := i₁) (i₂ := i₂) pre h0 (by omega) hT hN (lines_of m1 (fun j hj _ => leg0 j hj) m2) (m3.cap hT hN)
            exact fin M' i₂ m hi₂ M0 m1 (up.mono (by rw [← e]; exact cb b hb))
  · -- the plan does not meet itself
    exfalso
    rw [List.nil_append] at p3
    by_cases hp : p = []
    · subst hp; exact absurd p3 (by decide)
    · obtain ⟨x, z, hz⟩ := proper p p1 p2
      subst hz
      have hx := (Board.rest_last (rest_of hp hL)).1
      rw [Board.not_simple hx hl tf] at p3
      simp at p3

end KagomeFront
