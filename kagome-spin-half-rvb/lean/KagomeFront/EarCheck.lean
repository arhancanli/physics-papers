/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.EarCore
import Mathlib.Tactic.Linarith
/-! # Lemma 9.2 (ears): the finite check in numbers, and why it is enough
A triangle is a number, `sideN n k` the number of its side `k`, a set of sides is one number (its bits).  `chkL M S0 Es`: the rows `Es` are ears one after the other when the sides in `M` are cut.
`kap`: the plan of the glued sides that belongs to an order of the triangles.  `chkL_sound`: the check gives `Good`. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace KagomeFront.Ear
def tb (m n : ℕ) : Bool := Nat.testBit m n
def bits : List ℕ → ℕ
  | [] => 0
  | x :: l => 2 ^ x ||| bits l
theorem tb_or (a b x : ℕ) : tb (a ||| b) x = true ↔ tb a x = true ∨ tb b x = true := by simp [tb, Nat.testBit_or]
theorem tb_pow (a x : ℕ) : tb (2 ^ a) x = true ↔ a = x := by simp [tb, Nat.testBit_two_pow]
theorem tb_zero (x : ℕ) : tb 0 x = true ↔ False := by simp [tb]
theorem tb_bits (x : ℕ) : ∀ l : List ℕ, tb (bits l) x = true ↔ x ∈ l
  | [] => by simp [bits, tb]
  | a :: l => by rw [bits, tb_or, tb_pow, tb_bits x l, List.mem_cons, eq_comm]
def sideN (n k : ℕ) : ℕ :=
  if n % 2 = 1 then (if k = 0 then 3 * (n / 2) else if k = 1 then 3 * (n / 2 + 16) + 2 else 3 * (n / 2) + 1) else (if k = 0 then 3 * (n / 2) + 1 else if k = 1 then 3 * (n / 2 - 15) else 3 * (n / 2) + 2)
def m3 (n : ℕ) : ℕ := 2 ^ sideN n 0 ||| (2 ^ sideN n 1 ||| 2 ^ sideN n 2)
theorem tb_m3 (n x : ℕ) : tb (m3 n) x = true ↔ ∃ k : Fin 3, sideN n k.1 = x := by
  rw [m3, tb_or, tb_or, tb_pow, tb_pow, tb_pow]
  constructor
  · rintro (h | h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  · rintro ⟨k, h⟩; fin_cases k
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
/-- an entry: triangle, closed side, side towards the next triangle, last of its ear -/
def en (e : ℕ) : ℕ := e / 18
def er (e : ℕ) : ℕ := e / 6 % 3
def ec (e : ℕ) : ℕ := e / 2 % 3
def eo (e : ℕ) : ℕ := (3 - er e - ec e) % 3
def rF (e : ℕ) : Fin 3 := ⟨er e, Nat.mod_lt _ (by decide)⟩
def cF (e : ℕ) : Fin 3 := ⟨ec e, Nat.mod_lt _ (by decide)⟩
def oF (e : ℕ) : Fin 3 := ⟨eo e, Nat.mod_lt _ (by decide)⟩
def m3L : List ℕ → ℕ
  | [] => 0
  | e :: l => m3 (en e) ||| m3L l
def chkE (M S0 : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, e, [] => er e != ec e && tb (M ||| S0) (sideN (en e) (ec e))
  | S, e, e' :: L => er e != ec e && !tb (M ||| S) (sideN (en e) (ec e)) && !tb (M ||| S) (sideN (en e) (eo e)) && (sideN (en e') (er e') == sideN (en e) (ec e)) &&
      !tb (m3L (e' :: L)) (sideN (en e) (eo e)) && chkE M S0 (S ||| m3 (en e)) e' L
def chkL (M : ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | _, [] :: _ => false
  | S0, (e :: E) :: Es => tb (M ||| S0) (sideN (en e) (er e)) && chkE M S0 S0 e E && chkL M (S0 ||| m3L (e :: E)) Es
/-- data: one number in the base 2^14 -/
def dec : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, N => if N = 0 then [] else (N % 16384 - 1) :: dec f (N / 16384)
def cutE : List ℕ → List (List ℕ)
  | [] => []
  | e :: l => if e % 2 = 1 then [e] :: cutE l else match cutE l with
    | [] => [[e]]
    | E :: Es => (e :: E) :: Es
def chkN : ℕ → List ℕ → Bool
  | _, [] => true
  | S, n :: l => !tb S n && chkN (S ||| 2 ^ n) l
theorem chkN_sound : ∀ (l : List ℕ) (S : ℕ), chkN S l = true → l.Nodup ∧ ∀ n ∈ l, ¬ tb S n = true
  | [], _, _ => by simp
  | n :: l, S, h => by
    simp only [chkN, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨a, b⟩ := chkN_sound l _ h.2
    refine ⟨List.nodup_cons.2 ⟨fun q => b n q ((tb_or _ _ _).2 (Or.inr ((tb_pow _ _).2 rfl))), a⟩, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [h.1]; decide
    · exact fun q => b x hx ((tb_or _ _ _).2 (Or.inl q))

section
variable {ι : Type} [DecidableEq ι] {cd : ι → ℕ} {M : ℕ} {L0 : List ι}
def sd (cd : ι → ℕ) (p : ι × Fin 3) : ℕ := sideN (cd p.1) p.2.1
open Classical in
noncomputable def kap (cd : ι → ℕ) (M : ℕ) (L0 : List ι) (i : ι) (k : Fin 3) : Kd ι :=
  if tb M (sd cd (i, k)) = true then .cut else if h : ∃ p : ι × Fin 3, sd cd p = sd cd (i, k) ∧ L0.idxOf p.1 < L0.idxOf i then .att h.choose.1 h.choose.2 else .out
theorem kap_cut {i : ι} {k : Fin 3} : kap cd M L0 i k = .cut ↔ tb M (sd cd (i, k)) = true := by
  unfold kap; split_ifs <;> simp_all
theorem kap_att {i j : ι} {k l : Fin 3} (h : kap cd M L0 i k = .att j l) : ¬ tb M (sd cd (i, k)) = true ∧ sd cd (j, l) = sd cd (i, k) ∧ L0.idxOf j < L0.idxOf i := by
  unfold kap at h; split_ifs at h with a b
  have := b.choose_spec
  obtain ⟨e1, e2⟩ := Kd.att.inj h
  rw [← e1, ← e2]; exact ⟨a, this⟩
theorem kap_out {i : ι} {k : Fin 3} : kap cd M L0 i k = .out ↔ ¬ tb M (sd cd (i, k)) = true ∧ ∀ p : ι × Fin 3, sd cd p = sd cd (i, k) → ¬ L0.idxOf p.1 < L0.idxOf i := by
  unfold kap; split_ifs with a b
  · simp [a]
  · simp only [reduceCtorEq, false_iff]; obtain ⟨p, h1, h2⟩ := b; exact fun q => q.2 p h1 h2
  · simp only [true_iff]; exact ⟨a, fun p h1 h2 => b ⟨p, h1, h2⟩⟩
/-- a side belongs to at most two triangles -/
def Two (cd : ι → ℕ) : Prop := ∀ p q s : ι × Fin 3, sd cd p = sd cd q → sd cd p = sd cd s → p ≠ q → p ≠ s → q = s
theorem kap_mk (two : Two cd) {i j : ι} {k l : Fin 3} (a : ¬ tb M (sd cd (i, k)) = true) (b : sd cd (j, l) = sd cd (i, k)) (c : L0.idxOf j < L0.idxOf i) : kap cd M L0 i k = .att j l := by
  rcases e : kap cd M L0 i k with _ | _ | ⟨j', l'⟩
  · exact absurd (kap_cut.1 e) a
  · exact absurd c ((kap_out.1 e).2 (j, l) b)
  · obtain ⟨-, b', c'⟩ := kap_att e
    have := two (i, k) (j, l) (j', l') b.symm b'.symm (fun q => by rw [← (Prod.mk.inj q).1] at c; exact lt_irrefl _ c) (fun q => by rw [← (Prod.mk.inj q).1] at c'; exact lt_irrefl _ c')
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj this; rfl
theorem kap_K1 (two : Two cd) : ∀ j k i l, kap cd M L0 j k = .att i l → kap cd M L0 i l = .out := fun j k i l h => by
  obtain ⟨a, b, c⟩ := kap_att h
  refine kap_out.2 ⟨by rw [b]; exact a, fun p hp q => ?_⟩
  have := two (i, l) p (j, k) hp.symm b (fun e => by rw [← e] at q; exact lt_irrefl _ q) (fun e => by rw [← (Prod.mk.inj e).1] at c; exact lt_irrefl _ c)
  rw [this] at q; exact lt_asymm q c
theorem kap_K2 (two : Two cd) : ∀ j k j' k' i l, kap cd M L0 j k = .att i l → kap cd M L0 j' k' = .att i l → j = j' ∧ k = k' := fun j k j' k' i l h h' => by
  obtain ⟨-, b, c⟩ := kap_att h; obtain ⟨-, b', c'⟩ := kap_att h'
  exact Prod.mk.inj (two (i, l) (j, k) (j', k') b b' (fun e => by rw [← (Prod.mk.inj e).1] at c; exact lt_irrefl _ c) (fun e => by rw [← (Prod.mk.inj e).1] at c'; exact lt_irrefl _ c'))
theorem kap_K3 : ∀ j k i l, kap cd M L0 j k = .att i l → i ≠ j := fun j k i l h e => by
  have := (kap_att h).2.2; rw [e] at this; exact lt_irrefl _ this
theorem idx_lt {P R : List ι} {i j : ι} (nd : (P ++ i :: R).Nodup) : (P ++ i :: R).idxOf j < (P ++ i :: R).idxOf i ↔ j ∈ P := by
  have hi : i ∉ P := fun h => (List.nodup_append.1 nd).2.2 i h i List.mem_cons_self rfl
  rw [List.idxOf_append_of_notMem hi, List.idxOf_cons_self, add_zero]
  by_cases hj : j ∈ P
  · rw [List.idxOf_append_of_mem hj]; exact ⟨fun _ => hj, fun _ => List.idxOf_lt_length_iff.2 hj⟩
  · rw [List.idxOf_append_of_notMem hj]; exact ⟨fun h => absurd h (by omega), fun h => absurd h hj⟩
theorem tb_m3L {g : ℕ → ι} (x : ℕ) : ∀ l : List ℕ, (∀ e ∈ l, cd (g (en e)) = en e) → (tb (m3L l) x = true ↔ ∃ p : ι × Fin 3, p.1 ∈ l.map (fun e => g (en e)) ∧ sd cd p = x)
  | [], _ => by simp [m3L, tb]
  | e :: l, h => by
    rw [m3L, tb_or, tb_m3, tb_m3L x l fun e he => h e (List.mem_cons_of_mem _ he)]
    have he := h e List.mem_cons_self
    constructor
    · rintro (⟨k, hk⟩ | ⟨p, hp, hp'⟩)
      · exact ⟨(g (en e), k), by simp, by unfold sd; rw [he]; exact hk⟩
      · exact ⟨p, by rw [List.map_cons]; exact List.mem_cons_of_mem _ hp, hp'⟩
    · rintro ⟨⟨i, k⟩, hp, hp'⟩
      rw [List.map_cons] at hp
      rcases List.mem_cons.1 hp with q | hp
      · simp only at q; subst q; unfold sd at hp'; rw [he] at hp'; exact Or.inl ⟨k, hp'⟩
      · exact Or.inr ⟨_, hp, hp'⟩
theorem chkE_sound (two : Two cd) (nd : L0.Nodup) {g : ℕ → ι} {S0 : ℕ} {P0 : List ι} (h0 : ∀ x, tb S0 x = true → ∃ p : ι × Fin 3, p.1 ∈ P0 ∧ sd cd p = x) :
    ∀ (L : List ℕ) (e S : ℕ) (P R : List ι), L0 = P ++ ((e :: L).map fun e => g (en e)) ++ R → (∀ x ∈ e :: L, cd (g (en x)) = en x) → (∀ i ∈ P0, i ∈ P) → (∀ p : ι × Fin 3, p.1 ∈ P → tb S (sd cd p) = true) →
      chkE M S0 S e L = true → kap cd M L0 (g (en e)) (rF e) ≠ .out → Ear (kap cd M L0) (g (en e)) (rF e) ((e :: L).map fun e => g (en e)) := by
  intro L
  induction L with
  | nil =>
    intro e S P R hL hg hP hS h hr
    simp only [chkE, Bool.and_eq_true, bne_iff_ne] at h
    have hL' : L0 = P ++ g (en e) :: R := by rw [hL]; simp
    have hs : sd cd (g (en e), cF e) = sideN (en e) (ec e) := by unfold sd; rw [hg e (by simp)]; rfl
    refine Ear.last _ _ (cF e) (fun q => h.1 (congrArg Fin.val q)) hr fun o => ?_
    obtain ⟨o1, o2⟩ := kap_out.1 o
    rw [hs] at o1 o2
    rcases (tb_or _ _ _).1 h.2 with q | q
    · exact o1 q
    · obtain ⟨p, p1, p2⟩ := h0 _ q
      refine o2 p p2 ?_
      have nd' := nd; rw [hL'] at nd' ⊢
      exact (idx_lt nd').2 (hP _ p1)
  | cons e' L ih =>
    intro e S P R hL hg hP hS h hr
    simp only [chkE, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := h
    have hL' : L0 = P ++ g (en e) :: (((e' :: L).map fun e => g (en e)) ++ R) := by rw [hL]; simp
    have hL2 : L0 = (P ++ [g (en e)]) ++ ((e' :: L).map fun e => g (en e)) ++ R := by rw [hL]; simp
    have hL3 : L0 = (P ++ [g (en e)]) ++ g (en e') :: ((L.map fun e => g (en e)) ++ R) := by rw [hL]; simp
    have ge := hg e (by simp); have ge' := hg e' (by simp)
    have sN : ∀ k : Fin 3, sd cd (g (en e), k) = sideN (en e) k.1 := fun k => by unfold sd; rw [ge]
    have nd' := nd; rw [hL'] at nd'
    have nd3 := nd; rw [hL3] at nd3
    have before : ∀ j, L0.idxOf j < L0.idxOf (g (en e)) → j ∈ P := fun j hj => by rw [hL'] at hj; exact (idx_lt nd').1 hj
    have hout : ∀ k : Fin 3, tb (M ||| S) (sideN (en e) k.1) = false → kap cd M L0 (g (en e)) k = .out := fun k hk => by
      have n : ¬ tb (M ||| S) (sideN (en e) k.1) = true := by rw [hk]; decide
      refine kap_out.2 ⟨fun q => n ((tb_or _ _ _).2 (Or.inl (by rw [← sN]; exact q))), fun p hp q => n ((tb_or _ _ _).2 (Or.inr ?_))⟩
      rw [← sN, ← hp]; exact hS p (before _ q)
    have notP : ∀ j ∈ (e' :: L).map (fun e => g (en e)), j ∉ P := fun j hj hj' => (List.nodup_append.1 nd').2.2 j hj' j (List.mem_cons_of_mem _ (List.mem_append_left _ hj)) rfl
    have hi' : kap cd M L0 (g (en e')) (rF e') = .att (g (en e)) (cF e) := by
      have s' : sd cd (g (en e'), rF e') = sideN (en e) (ec e) := by unfold sd; rw [ge']; exact a4
      refine kap_mk two ?_ (by rw [s']; exact sN (cF e)) ?_
      · rw [s']; intro q
        have := (tb_or M S _).2 (Or.inl q); rw [a2] at this; cases this
      · rw [hL3]; exact (idx_lt nd3).2 (by simp)
    have l1 : er e < 3 := Nat.mod_lt _ (by decide)
    have l2 : ec e < 3 := Nat.mod_lt _ (by decide)
    refine Ear.step _ _ (cF e) (oF e) (g (en e')) (rF e') _ (fun q => a1 (congrArg Fin.val q)) (fun q => ?_) (fun q => ?_) hr (hout _ a2) (hout _ a3) hi' ?_ ?_ ?_ ?_
    · have := congrArg Fin.val q; simp only [oF, rF, eo] at this; omega
    · have := congrArg Fin.val q; simp only [oF, cF, eo] at this; omega
    · intro j hj k q
      have s := (kap_att q).2.1
      have := (tb_m3L (cd := cd) (sideN (en e) (eo e)) (e' :: L) fun x hx => hg x (List.mem_cons_of_mem _ hx)).2 ⟨(j, k), hj, by rw [← s]; exact sN (oF e)⟩
      rw [a5] at this; cases this
    · intro q; exact (List.nodup_cons.1 (List.nodup_append.1 nd').2.1).1 (List.mem_append_left _ q)
    · intro j k q hj; exact notP j hj (before _ (kap_att q).2.2)
    · refine ih e' (S ||| m3 (en e)) (P ++ [g (en e)]) R hL2 (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (fun i hi => List.mem_append_left _ (hP i hi)) (fun p hp => ?_) a6 (by rw [hi']; simp)
      rw [tb_or]
      rcases List.mem_append.1 hp with q | q
      · exact Or.inl (hS p q)
      · refine Or.inr ((tb_m3 _ _).2 ⟨p.2, ?_⟩)
        rw [List.mem_singleton] at q; unfold sd; rw [q, ge]
/-- **the check is enough** -/
theorem chkL_sound (two : Two cd) (nd : L0.Nodup) {g : ℕ → ι} : ∀ (Es : List (List ℕ)) (S0 : ℕ) (P : List ι), L0 = P ++ (Es.flatten.map fun e => g (en e)) → (∀ x ∈ Es.flatten, cd (g (en x)) = en x) →
    (∀ x, tb S0 x = true ↔ ∃ p : ι × Fin 3, p.1 ∈ P ∧ sd cd p = x) → chkL M S0 Es = true → Good (kap cd M L0) (Es.flatten.map fun e => g (en e)) := by
  intro Es
  induction Es with
  | nil => intro _ _ _ _ _ _; exact Good.nil
  | cons E Es ih =>
    intro S0 P hL hg hS h
    rcases E with _ | ⟨e, E⟩
    · simp [chkL] at h
    simp only [chkL, Bool.and_eq_true] at h
    obtain ⟨⟨a1, a2⟩, a3⟩ := h
    have hg1 : ∀ x ∈ e :: E, cd (g (en x)) = en x := fun x hx => hg x (by rw [List.flatten_cons]; exact List.mem_append_left _ hx)
    have hg2 : ∀ x ∈ Es.flatten, cd (g (en x)) = en x := fun x hx => hg x (by rw [List.flatten_cons]; exact List.mem_append_right _ hx)
    have fl : (((e :: E) :: Es).flatten.map fun e => g (en e)) = ((e :: E).map fun e => g (en e)) ++ Es.flatten.map fun e => g (en e) := by rw [List.flatten_cons, List.map_append]
    rw [fl] at hL ⊢
    have hL1 : L0 = P ++ ((e :: E).map fun e => g (en e)) ++ (Es.flatten.map fun e => g (en e)) := by rw [hL, List.append_assoc]
    have hL' : L0 = P ++ g (en e) :: ((E.map fun e => g (en e)) ++ Es.flatten.map fun e => g (en e)) := by rw [hL]; simp
    have nd' := nd; rw [hL'] at nd'
    have nd2 := nd; rw [hL] at nd2
    refine Good.cons (g (en e)) (rF e) _ _ (chkE_sound two nd (fun x hx => (hS x).1 hx) E e S0 P _ hL1 hg1 (fun _ h => h) (fun p hp => (hS _).2 ⟨p, hp, rfl⟩) a2 fun o => ?_) ?_ ?_
    · obtain ⟨o1, o2⟩ := kap_out.1 o
      have s : sd cd (g (en e), rF e) = sideN (en e) (er e) := by unfold sd; rw [hg1 e (by simp)]; rfl
      rw [s] at o1 o2
      rcases (tb_or _ _ _).1 a1 with q | q
      · exact o1 q
      · obtain ⟨p, p1, p2⟩ := (hS _).1 q
        refine o2 p p2 ?_
        rw [hL']; exact (idx_lt nd').2 p1
    · intro j hj hj'; exact (List.nodup_append.1 (List.nodup_append.1 nd2).2.1).2.2 j hj j hj' rfl
    · refine ih (S0 ||| m3L (e :: E)) (P ++ (e :: E).map fun e => g (en e)) hL1 hg2 (fun x => ?_) a3
      rw [tb_or, hS, tb_m3L (cd := cd) x (e :: E) hg1]
      constructor
      · rintro (⟨p, h1, h2⟩ | ⟨p, h1, h2⟩)
        · exact ⟨p, List.mem_append_left _ h1, h2⟩
        · exact ⟨p, List.mem_append_right _ h1, h2⟩
      · rintro ⟨p, h1, h2⟩
        rcases List.mem_append.1 h1 with q | q
        · exact Or.inl ⟨p, q, h2⟩
        · exact Or.inr ⟨p, q, h2⟩
theorem kap_pairwise (nd : L0.Nodup) : L0.Pairwise fun i j => ∀ k l, kap cd M L0 i k ≠ .att j l := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab k l h
  have := (kap_att h).2.2
  rw [nd.idxOf_getElem, nd.idxOf_getElem] at this; omega
end
end KagomeFront.Ear
#print axioms KagomeFront.Ear.chkL_sound
