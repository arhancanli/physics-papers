/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.IntervalCases

/-! # The inequalities (E), (a) to (f) of Lemma 7.4 and the cost per edge, for all lengths

The costs of the rays are sums over units of the 96 weights (Section 8.1); integers in units of 1/1000.  From length 6 on two more edges cost `h = 2 η` more (`per`).  So every inequality for all
lengths follows from the lengths below 8 (`legal_of`), and these are computed by the kernel for the three lists of weights of the paper.
A run that goes straight on at a tip has four types (side `t`, number `n = 2, 3` of edges before it); for the old plan every type is allowed, for the new one also. -/

namespace KagomeFront.Cost

/-- weights of line A (`weights_S434.txt`), line B (`weights_L438.txt`), line C (`weights_L440.txt`) -/
def wA : List ℕ :=
  [348538, 277818, 277674, 1060, 1060, 1060, 1060, 1060, 1060, 1060, 1060, 1060,
  415528, 321254, 325514, 1060, 1060, 1060, 1060, 1060, 1060, 1060, 1060, 1060,
  1425452, 959604, 813046, 1060, 1060, 1060, 1060, 1060, 1060, 1060, 1060, 1060,
  1060, 1207922, 1043572, 1060, 1060, 1060, 1060, 1060, 1060, 1060, 1060, 1060,
  1060, 1060, 1060, 1852290, 1272100, 1115044, 1930776, 1350590, 1193266, 1967240, 1387168, 1232354,
  1060, 1060, 1060, 2097742, 1517360, 1366050, 1994490, 1415260, 1260544, 1967240, 1387168, 1232354,
  1060, 1060, 1060, 1060, 1060, 1060, 709918, 579402, 580396, 743336, 616294, 616088,
  1060, 1060, 1060, 1060, 1060, 1060, 776686, 650014, 649972, 743336, 616294, 616088]

def wB : List ℕ :=
  [86198, 68626, 68584, 182, 182, 182, 182, 182, 182, 182, 182, 182,
  102798, 79412, 80490, 182, 182, 182, 182, 182, 182, 182, 182, 182,
  354126, 237744, 200932, 182, 182, 182, 182, 182, 182, 182, 182, 182,
  182, 299804, 258676, 182, 182, 182, 182, 182, 182, 182, 182, 182,
  182, 182, 182, 460672, 315450, 276000, 480308, 335084, 295626, 489492, 344266, 305338,
  182, 182, 182, 522278, 377074, 338986, 496662, 351454, 312514, 489492, 344266, 305338,
  182, 182, 182, 182, 182, 182, 176210, 143526, 143778, 184566, 152802, 152724,
  182, 182, 182, 182, 182, 182, 193102, 161336, 161258, 184566, 152802, 152724]

def wC : List ℕ :=
  [63500, 50372, 50352, 174, 174, 174, 174, 174, 174, 174, 174, 174,
  75628, 58282, 59140, 174, 174, 174, 174, 174, 174, 174, 174, 174,
  271976, 181968, 153276, 174, 174, 174, 174, 174, 174, 174, 174, 174,
  174, 228932, 197158, 174, 174, 174, 174, 174, 174, 174, 174, 174,
  174, 174, 174, 359386, 245554, 214680, 374800, 260968, 230056, 382030, 268198, 237762,
  174, 174, 174, 406972, 293148, 263410, 387770, 273988, 243552, 382030, 268198, 237762,
  174, 174, 174, 174, 174, 174, 137296, 111668, 111866, 143864, 118968, 118934,
  174, 174, 174, 174, 174, 174, 150582, 125684, 125650, 143864, 118968, 118934]

/-- cost of a unit `K` of a ray that began with a corner of type `t`, `n` edges before the unit, `k` edges behind its first one -/
def H (w : List ℕ) (K t n k : ℕ) : ℕ := w.getD (24 * K + 12 * t + 3 * min n 3 + min k 4 / 2) 0

/-- `r / 2` units `K_2` up to the overshoot, from the position `n` -/
def tail (w : List ℕ) (t : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | r + 2, n => H w 2 t n r + tail w t r (n + 2)

/-- the same for the last ray, paid up to the target line; a single edge costs one half of a unit -/
def ltail (w : List ℕ) (t : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, n => H w 2 t n 4 / 2
  | r + 2, n => H w 2 t n 4 + ltail w t r (n + 2)

/-- a ray of `L` edges from a left (`t = 0`) or right (`t = 1`) corner to a right corner, overshoot included -/
def ray (w : List ℕ) (t L : ℕ) : ℕ := if L % 2 = 0 then H w 0 t 0 (L - 1) + tail w t L 1 else H w 1 t 0 (L - 1) + tail w t (L - 1) 2
/-- a run that goes straight on at a tip -/
def tip (w : List ℕ) (t n L : ℕ) : ℕ := if L % 2 = 0 then H w 3 t n (L - 1) + tail w t L (n + 1) else tail w t (L + 1) n
/-- the last ray, from a corner -/
def lray (w : List ℕ) (t L : ℕ) : ℕ := H w 0 t 0 4 + ltail w t (L - 1) 1

/-- all runs: `x = 0` left corner, `x = 1` right corner, `x = 2, ..., 5` straight on at a tip; `l = true`: the last ray -/
def X (w : List ℕ) (l : Bool) (x : Fin 6) (L : ℕ) : ℕ :=
  match l, x.val with
  | false, 0 => ray w 0 L
  | false, 1 => ray w 1 L
  | false, 2 => tip w 0 2 L
  | false, 3 => tip w 0 3 L
  | false, 4 => tip w 1 2 L
  | false, _ => tip w 1 3 L
  | true, 0 => lray w 0 L
  | true, 1 => lray w 1 L
  | true, 2 => ltail w 0 L 2
  | true, 3 => ltail w 0 L 3
  | true, 4 => ltail w 1 L 2
  | true, _ => ltail w 1 L 3

/-- the period: two edges in the middle of a long ray cost `h` -/
def Period (w : List ℕ) (h : ℕ) : Prop := H w 2 0 3 4 = h ∧ H w 2 1 3 4 = h

variable {w : List ℕ} {h : ℕ}

theorem H_cap (K t : ℕ) {n n' k k' : ℕ} (hn : min n 3 = min n' 3) (hk : min k 4 = min k' 4) : H w K t n k = H w K t n' k' := by unfold H; rw [hn, hk]

theorem H_far (P : Period w h) {t n k : ℕ} (ht : t = 0 ∨ t = 1) (hn : 3 ≤ n) (hk : 4 ≤ k) : H w 2 t n k = h := by
  rw [H_cap 2 t (n' := 3) (k' := 4) (by omega) (by omega)]
  rcases ht with rfl | rfl
  · exact P.1
  · exact P.2

theorem tail_n (t : ℕ) : ∀ (r n n' : ℕ), 3 ≤ n → 3 ≤ n' → tail w t r n = tail w t r n'
  | 0, _, _, _, _ => rfl
  | 1, _, _, _, _ => rfl
  | r + 2, n, n', a, b => by
    simp only [tail]
    rw [tail_n t r (n + 2) (n' + 2) (by omega) (by omega), H_cap 2 t (n := n) (n' := n') (by omega) rfl]

theorem ltail_n (t : ℕ) : ∀ (r n n' : ℕ), 3 ≤ n → 3 ≤ n' → ltail w t r n = ltail w t r n'
  | 0, _, _, _, _ => rfl
  | 1, n, n', a, b => by simp only [ltail]; rw [H_cap 2 t (n := n) (n' := n') (by omega) rfl]
  | r + 2, n, n', a, b => by
    simp only [ltail]
    rw [ltail_n t r (n + 2) (n' + 2) (by omega) (by omega), H_cap 2 t (n := n) (n' := n') (by omega) rfl]

theorem tail_far (P : Period w h) {t : ℕ} (ht : t = 0 ∨ t = 1) {r n : ℕ} (hr : 4 ≤ r) (hn : 3 ≤ n) : tail w t (r + 2) n = tail w t r n + h := by
  have e : tail w t (r + 2) n = H w 2 t n r + tail w t r (n + 2) := rfl
  rw [e, H_far P ht hn hr, tail_n t r (n + 2) n (by omega) hn, Nat.add_comm]

theorem tail_per (P : Period w h) {t : ℕ} (ht : t = 0 ∨ t = 1) {r n : ℕ} (hr : 6 ≤ r) (hn : 1 ≤ n) : tail w t (r + 2) n = tail w t r n + h := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  have e1 : tail w t (s + 2 + 2) n = H w 2 t n (s + 2) + tail w t (s + 2) (n + 2) := rfl
  have e2 : tail w t (s + 2) n = H w 2 t n s + tail w t s (n + 2) := rfl
  rw [e1, e2, tail_far P ht (by omega) (by omega), H_cap 2 t (n := n) (n' := n) (k := s + 2) (k' := s) rfl (by omega)]
  omega

theorem ltail_far (P : Period w h) {t : ℕ} (ht : t = 0 ∨ t = 1) {r n : ℕ} (hn : 3 ≤ n) : ltail w t (r + 2) n = ltail w t r n + h := by
  have e : ltail w t (r + 2) n = H w 2 t n 4 + ltail w t r (n + 2) := rfl
  rw [e, H_far P ht hn le_rfl, ltail_n t r (n + 2) n (by omega) hn, Nat.add_comm]

theorem ltail_per (P : Period w h) {t : ℕ} (ht : t = 0 ∨ t = 1) {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) : ltail w t (r + 2) n = ltail w t r n + h := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  have e1 : ltail w t (s + 2 + 2) n = H w 2 t n 4 + ltail w t (s + 2) (n + 2) := rfl
  have e2 : ltail w t (s + 2) n = H w 2 t n 4 + ltail w t s (n + 2) := rfl
  rw [e1, e2, ltail_far P ht (by omega)]
  omega

theorem ray_per (P : Period w h) {t : ℕ} (ht : t = 0 ∨ t = 1) {L : ℕ} (hL : 6 ≤ L) : ray w t (L + 2) = ray w t L + h := by
  unfold ray
  by_cases e : L % 2 = 0
  · rw [if_pos (by omega), if_pos e, tail_per P ht hL le_rfl, H_cap 0 t (n := 0) (n' := 0) (k := L + 2 - 1) (k' := L - 1) rfl (by omega)]
    omega
  · rw [if_neg (by omega), if_neg e, show L + 2 - 1 = L - 1 + 2 by omega, tail_per P ht (by omega) (by omega), H_cap 1 t (n := 0) (n' := 0) (k := L - 1 + 2) (k' := L - 1) rfl (by omega)]
    omega

theorem tip_per (P : Period w h) {t n : ℕ} (ht : t = 0 ∨ t = 1) (hn : 1 ≤ n) {L : ℕ} (hL : 6 ≤ L) : tip w t n (L + 2) = tip w t n L + h := by
  unfold tip
  by_cases e : L % 2 = 0
  · rw [if_pos (by omega), if_pos e, tail_per P ht hL (by omega), H_cap 3 t (n := n) (n' := n) (k := L + 2 - 1) (k' := L - 1) rfl (by omega)]
    omega
  · rw [if_neg (by omega), if_neg e, show L + 2 + 1 = L + 1 + 2 by omega, tail_per P ht (by omega) hn]

theorem per (P : Period w h) (l : Bool) (x : Fin 6) {L : ℕ} (hL : 6 ≤ L) : X w l x (L + 2) = X w l x L + h := by
  have lr : ∀ t, t = 0 ∨ t = 1 → lray w t (L + 2) = lray w t L + h := by
    intro t ht
    unfold lray
    rw [show L + 2 - 1 = L - 1 + 2 by omega, ltail_per P ht (by omega) le_rfl]
    omega
  obtain ⟨x, hx⟩ := x
  cases l <;> interval_cases x
  · exact ray_per P (Or.inl rfl) hL
  · exact ray_per P (Or.inr rfl) hL
  · exact tip_per P (Or.inl rfl) (by omega) hL
  · exact tip_per P (Or.inl rfl) (by omega) hL
  · exact tip_per P (Or.inr rfl) (by omega) hL
  · exact tip_per P (Or.inr rfl) (by omega) hL
  · exact lr 0 (Or.inl rfl)
  · exact lr 1 (Or.inr rfl)
  · exact ltail_per P (Or.inl rfl) (by omega) (by omega)
  · exact ltail_per P (Or.inl rfl) (by omega) (by omega)
  · exact ltail_per P (Or.inr rfl) (by omega) (by omega)
  · exact ltail_per P (Or.inr rfl) (by omega) (by omega)

/-- from the lengths below 8 to all lengths -/
theorem down {P : ℕ → Prop} (base : ∀ L, L < 8 → P L) (step : ∀ L, 6 ≤ L → P L → P (L + 2)) : ∀ L, P L := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    rcases Nat.lt_or_ge L 8 with h | h
    · exact base L h
    · obtain ⟨K, rfl⟩ : ∃ K, L = K + 2 := ⟨L - 2, by omega⟩
      exact step K (by omega) (ih K (by omega))

/-- **The list of Lemma 7.4**, for all lengths.  `E` is the allowance (7.1), `one` a lower bound for a whole ray.  `X l`: the ray in question is the last one (`l = true`) or not. -/
structure Legal (w : List ℕ) (h E one : ℕ) : Prop where
  /-- (E) for `x = 0`, and (b): `i` edges move from the first ray to the next one -/
  b : ∀ (l : Bool) (x : Fin 6) (A i M : ℕ), 1 ≤ A → 1 ≤ i → 2 ≤ M → X w false 0 A + X w l 1 (M + i) ≤ X w false x (A + i) + X w l 1 M + E
  /-- (a): a shorter first ray after a left corner -/
  a : ∀ (l : Bool) (x : Fin 6) (m j : ℕ), 1 ≤ m → 1 ≤ j → X w l 0 m ≤ X w l x (m + j) + E
  a0 : ∀ (l : Bool) (L : ℕ), 2 ≤ L → X w l 0 L ≤ X w l 1 L
  /-- (b): the first ray vanishes -/
  b0 : ∀ (l : Bool) (x : Fin 6) (L M : ℕ), 1 ≤ L → (x.val = 1 → 2 ≤ L) → 2 ≤ M → X w l 0 (M + L) ≤ X w false x L + X w l 1 M + E
  whole : ∀ (x : Fin 6) (L : ℕ), 1 ≤ L → (x.val = 1 → 2 ≤ L) → one ≤ X w false x L
  /-- (c): a whole ray against two more edges on the ray after next; `m + d` edges become `m` -/
  c : ∀ (l : Bool) (d m Q : ℕ), d < 3 → 1 ≤ m → 3 ≤ m + d → 2 ≤ Q → X w false 0 m + X w l 1 (Q + 2) ≤ one + X w false 1 (m + d) + X w l 1 Q + E
  c2 : ∀ (l : Bool) (Q : ℕ), 2 ≤ Q → X w l 0 (Q + 2) ≤ one + X w false 1 2 + X w l 1 Q + E
  /-- (d): two rays against one edge -/
  d : ∀ (l : Bool) (M Q : ℕ), 2 ≤ M → 2 ≤ Q → X w l 0 (Q + 1) ≤ one + X w false 1 M + X w l 1 Q + E
  /-- (e): straight on at a tip, of any type `z`, after at least one edge, or after a saved ray -/
  e : ∀ (l : Bool) (x z : Fin 6) (L j : ℕ), 2 ≤ z.val → 1 ≤ L → 1 ≤ j → X w l z L ≤ X w l x (L + j) + E
  e2 : ∀ (l : Bool) (z : Fin 6) (L : ℕ), 2 ≤ z.val → 2 ≤ L → X w l z L ≤ one + X w l 1 L + E
  /-- (f), with `L = K + 1` -/
  f : ∀ (l : Bool) (x : Fin 6) (K j : ℕ), 2 ≤ K → 2 ≤ j → X w false 0 1 + X w l 1 K ≤ X w l x (K + 1 + j) + E
  f2 : ∀ (l : Bool) (K j : ℕ), 2 ≤ K → X w false 0 1 + X w l 1 K ≤ one + X w l 1 (K + 1 + j) + E
  /-- cost per edge: at least `η = h / 2`, up to a constant -/
  edge : ∀ (l : Bool) (x : Fin 6) (L : ℕ), 1 ≤ L → h * L ≤ 2 * X w l x L + h
  /-- the same without the constant for a ray that is not the last one -/
  edge0 : ∀ (x : Fin 6) (L : ℕ), 1 ≤ L → (x.val = 1 → 2 ≤ L) → h * L ≤ 2 * X w false x L
  /-- the rest of the last ray costs at most `η` per edge, up to a constant -/
  up : ∀ (t n L : ℕ), t < 2 → 1 ≤ n → 2 * ltail w t L n ≤ h * L + h

/-- the same for lengths below 8 -/
abbrev Box (w : List ℕ) (h E one : ℕ) : Prop :=
  (∀ (l : Bool) (x : Fin 6), ∀ A < 8, ∀ i < 8, ∀ M < 8, 1 ≤ A → 1 ≤ i → 2 ≤ M → X w false 0 A + X w l 1 (M + i) ≤ X w false x (A + i) + X w l 1 M + E) ∧
  (∀ (l : Bool) (x : Fin 6), ∀ m < 8, ∀ j < 8, 1 ≤ m → 1 ≤ j → X w l 0 m ≤ X w l x (m + j) + E) ∧
  (∀ (l : Bool), ∀ L < 8, 2 ≤ L → X w l 0 L ≤ X w l 1 L) ∧
  (∀ (l : Bool) (x : Fin 6), ∀ L < 8, ∀ M < 8, 1 ≤ L → (x.val = 1 → 2 ≤ L) → 2 ≤ M → X w l 0 (M + L) ≤ X w false x L + X w l 1 M + E) ∧
  (∀ (x : Fin 6), ∀ L < 8, 1 ≤ L → (x.val = 1 → 2 ≤ L) → one ≤ X w false x L) ∧
  (∀ (l : Bool), ∀ d < 3, ∀ m < 8, ∀ Q < 8, 1 ≤ m → 3 ≤ m + d → 2 ≤ Q → X w false 0 m + X w l 1 (Q + 2) ≤ one + X w false 1 (m + d) + X w l 1 Q + E) ∧
  (∀ (l : Bool), ∀ Q < 8, 2 ≤ Q → X w l 0 (Q + 2) ≤ one + X w false 1 2 + X w l 1 Q + E) ∧
  (∀ (l : Bool), ∀ M < 8, ∀ Q < 8, 2 ≤ M → 2 ≤ Q → X w l 0 (Q + 1) ≤ one + X w false 1 M + X w l 1 Q + E) ∧
  (∀ (l : Bool) (x z : Fin 6), ∀ L < 8, ∀ j < 8, 2 ≤ z.val → 1 ≤ L → 1 ≤ j → X w l z L ≤ X w l x (L + j) + E) ∧
  (∀ (l : Bool) (z : Fin 6), ∀ L < 8, 2 ≤ z.val → 2 ≤ L → X w l z L ≤ one + X w l 1 L + E) ∧
  (∀ (l : Bool) (x : Fin 6), ∀ K < 8, ∀ j < 8, 2 ≤ K → 2 ≤ j → X w false 0 1 + X w l 1 K ≤ X w l x (K + 1 + j) + E) ∧
  (∀ (l : Bool), ∀ K < 8, ∀ j < 8, 2 ≤ K → X w false 0 1 + X w l 1 K ≤ one + X w l 1 (K + 1 + j) + E) ∧
  (∀ (l : Bool) (x : Fin 6), ∀ L < 8, 1 ≤ L → h * L ≤ 2 * X w l x L + h) ∧
  (∀ (x : Fin 6), ∀ L < 8, 1 ≤ L → (x.val = 1 → 2 ≤ L) → h * L ≤ 2 * X w false x L) ∧
  (∀ t < 2, ∀ n < 4, ∀ L < 8, 1 ≤ n → 2 * ltail w t L n ≤ h * L + h)

instance (w : List ℕ) (h : ℕ) : Decidable (Period w h) := by unfold Period; infer_instance

theorem legal_of {E one : ℕ} (P : Period w h) (B : Box w h E one) : Legal w h E one := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := B
  have p := fun (l : Bool) (x : Fin 6) (L : ℕ) (hL : 6 ≤ L) => per P l x hL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l x A
    refine down (P := fun A => ∀ i M, 1 ≤ A → 1 ≤ i → 2 ≤ M → X w false 0 A + X w l 1 (M + i) ≤ X w false x (A + i) + X w l 1 M + E) (fun A hA i => ?_) (fun A hA ih i M h1 h2 h3 => ?_) A
    · refine down (P := fun i => ∀ M, 1 ≤ A → 1 ≤ i → 2 ≤ M → X w false 0 A + X w l 1 (M + i) ≤ X w false x (A + i) + X w l 1 M + E) (fun i hi M => ?_) (fun i hi ih M h1 h2 h3 => ?_) i
      · refine down (P := fun M => 1 ≤ A → 1 ≤ i → 2 ≤ M → X w false 0 A + X w l 1 (M + i) ≤ X w false x (A + i) + X w l 1 M + E) (fun M hM => b1 l x A hA i hi M hM) (fun M hM ih h1 h2 h3 => ?_) M
        have := ih h1 h2 (by omega)
        rw [show M + 2 + i = M + i + 2 by omega, p l 1 (M + i) (by omega), p l 1 M hM]; omega
      · have := ih M h1 (by omega) h3
        rw [← Nat.add_assoc, ← Nat.add_assoc, p l 1 (M + i) (by omega), p false x (A + i) (by omega)]; omega
    · have := ih i M (by omega) h2 h3
      rw [show A + 2 + i = A + i + 2 by omega, p false x (A + i) (by omega), p false 0 A hA]; omega
  · intro l x m
    refine down (P := fun m => ∀ j, 1 ≤ m → 1 ≤ j → X w l 0 m ≤ X w l x (m + j) + E) (fun m hm j => ?_) (fun m hm ih j h1 h2 => ?_) m
    · refine down (P := fun j => 1 ≤ m → 1 ≤ j → X w l 0 m ≤ X w l x (m + j) + E) (fun j hj => b2 l x m hm j hj) (fun j hj ih h1 h2 => ?_) j
      have := ih h1 (by omega)
      rw [← Nat.add_assoc, p l x (m + j) (by omega)]; omega
    · have := ih j (by omega) h2
      rw [show m + 2 + j = m + j + 2 by omega, p l x (m + j) (by omega), p l 0 m hm]; omega
  · intro l
    refine down (b3 l) (fun L hL ih _ => ?_)
    have := ih (by omega)
    rw [p l 0 L hL, p l 1 L hL]; omega
  · intro l x L
    refine down (P := fun L => ∀ M, 1 ≤ L → (x.val = 1 → 2 ≤ L) → 2 ≤ M → X w l 0 (M + L) ≤ X w false x L + X w l 1 M + E) (fun L hL M => ?_) (fun L hL ih M h1 h2 h3 => ?_) L
    · refine down (P := fun M => 1 ≤ L → (x.val = 1 → 2 ≤ L) → 2 ≤ M → X w l 0 (M + L) ≤ X w false x L + X w l 1 M + E) (fun M hM => b4 l x L hL M hM) (fun M hM ih h1 h2 h3 => ?_) M
      have := ih h1 h2 (by omega)
      rw [show M + 2 + L = M + L + 2 by omega, p l 0 (M + L) (by omega), p l 1 M hM]; omega
    · have := ih M (by omega) (by omega) h3
      rw [← Nat.add_assoc, p l 0 (M + L) (by omega), p false x L hL]; omega
  · intro x
    refine down (b5 x) (fun L hL ih h1 h2 => ?_)
    have := ih (by omega) (by omega)
    rw [p false x L hL]; omega
  · intro l d m Q hd
    revert Q
    refine down (P := fun m => ∀ Q, 1 ≤ m → 3 ≤ m + d → 2 ≤ Q → X w false 0 m + X w l 1 (Q + 2) ≤ one + X w false 1 (m + d) + X w l 1 Q + E) (fun m hm Q => ?_) (fun m hm ih Q h1 h2 h3 => ?_) m
    · refine down (P := fun Q => 1 ≤ m → 3 ≤ m + d → 2 ≤ Q → X w false 0 m + X w l 1 (Q + 2) ≤ one + X w false 1 (m + d) + X w l 1 Q + E) (fun Q hQ => b6 l d hd m hm Q hQ) (fun Q hQ ih h1 h2 h3 => ?_) Q
      have := ih h1 h2 (by omega)
      rw [p l 1 (Q + 2) (by omega), p l 1 Q hQ]; rw [p l 1 Q hQ] at this; omega
    · have := ih Q (by omega) (by omega) h3
      rw [show m + 2 + d = m + d + 2 by omega, p false 1 (m + d) (by omega), p false 0 m hm]; omega
  · intro l
    refine down (b7 l) (fun Q hQ ih _ => ?_)
    have := ih (by omega)
    rw [p l 0 (Q + 2) (by omega), p l 1 Q hQ]; omega
  · intro l M
    refine down (P := fun M => ∀ Q, 2 ≤ M → 2 ≤ Q → X w l 0 (Q + 1) ≤ one + X w false 1 M + X w l 1 Q + E) (fun M hM Q => ?_) (fun M hM ih Q h1 h2 => ?_) M
    · refine down (P := fun Q => 2 ≤ M → 2 ≤ Q → X w l 0 (Q + 1) ≤ one + X w false 1 M + X w l 1 Q + E) (fun Q hQ => b8 l M hM Q hQ) (fun Q hQ ih h1 h2 => ?_) Q
      have := ih h1 (by omega)
      rw [show Q + 2 + 1 = Q + 1 + 2 by omega, p l 0 (Q + 1) (by omega), p l 1 Q hQ]; omega
    · have := ih Q (by omega) h2
      rw [p false 1 M hM]; omega
  · intro l x z L j hz
    revert j
    refine down (P := fun L => ∀ j, 1 ≤ L → 1 ≤ j → X w l z L ≤ X w l x (L + j) + E) (fun L hL j => ?_) (fun L hL ih j h1 h2 => ?_) L
    · refine down (P := fun j => 1 ≤ L → 1 ≤ j → X w l z L ≤ X w l x (L + j) + E) (fun j hj => b9 l x z L hL j hj hz) (fun j hj ih h1 h2 => ?_) j
      have := ih h1 (by omega)
      rw [← Nat.add_assoc, p l x (L + j) (by omega)]; omega
    · have := ih j (by omega) h2
      rw [show L + 2 + j = L + j + 2 by omega, p l x (L + j) (by omega), p l z L hL]; omega
  · intro l z L hz
    revert L
    refine down (fun L hL => b10 l z L hL hz) (fun L hL ih _ => ?_)
    have := ih (by omega)
    rw [p l z L hL, p l 1 L hL]; omega
  · intro l x K
    refine down (P := fun K => ∀ j, 2 ≤ K → 2 ≤ j → X w false 0 1 + X w l 1 K ≤ X w l x (K + 1 + j) + E) (fun K hK j => ?_) (fun K hK ih j h1 h2 => ?_) K
    · refine down (P := fun j => 2 ≤ K → 2 ≤ j → X w false 0 1 + X w l 1 K ≤ X w l x (K + 1 + j) + E) (fun j hj => b11 l x K hK j hj) (fun j hj ih h1 h2 => ?_) j
      have := ih h1 (by omega)
      rw [← Nat.add_assoc, p l x (K + 1 + j) (by omega)]; omega
    · have := ih j (by omega) h2
      rw [show K + 2 + 1 + j = K + 1 + j + 2 by omega, p l x (K + 1 + j) (by omega), p l 1 K hK]; omega
  · intro l K
    refine down (P := fun K => ∀ j, 2 ≤ K → X w false 0 1 + X w l 1 K ≤ one + X w l 1 (K + 1 + j) + E) (fun K hK j => ?_) (fun K hK ih j h1 => ?_) K
    · refine down (P := fun j => 2 ≤ K → X w false 0 1 + X w l 1 K ≤ one + X w l 1 (K + 1 + j) + E) (fun j hj => b12 l K hK j hj) (fun j hj ih h1 => ?_) j
      have := ih h1
      rw [← Nat.add_assoc, p l 1 (K + 1 + j) (by omega)]; omega
    · have := ih j (by omega)
      rw [show K + 2 + 1 + j = K + 1 + j + 2 by omega, p l 1 (K + 1 + j) (by omega), p l 1 K hK]; omega
  · intro l x
    refine down (b13 l x) (fun L hL ih _ => ?_)
    have := ih (by omega)
    rw [p l x L hL, Nat.mul_add]; omega
  · intro x
    refine down (b14 x) (fun L hL ih h1 h2 => ?_)
    have := ih (by omega) (by omega)
    rw [p false x L hL, Nat.mul_add]; omega
  · intro t n L ht hn
    have key : ∀ n, n < 4 → 1 ≤ n → 2 * ltail w t L n ≤ h * L + h := by
      intro n hn4 hn1
      refine down (P := fun L => 2 * ltail w t L n ≤ h * L + h) (fun L hL => b15 t ht n hn4 L hL hn1) (fun L hL ih => ?_) L
      have ih' : 2 * ltail w t L n ≤ h * L + h := ih
      change 2 * ltail w t (L + 2) n ≤ h * (L + 2) + h
      rw [ltail_per P (by omega) (by omega) hn1, Nat.mul_add h L 2]; omega
    rcases Nat.lt_or_ge n 4 with h' | h'
    · exact key n h' hn
    · rw [ltail_n t L n 3 (by omega) le_rfl]; exact key 3 (by omega) (by omega)

/-- costs of the rays in the middle of a plan: right corners at both ends, lengths `ms` -/
def mids (w : List ℕ) : List ℕ → ℕ
  | [] => 0
  | m :: ms => X w false 1 m + mids w ms

/-- **A plan costs at least `η = h / 2` per edge, up to `K₁ = η`** (`Rule.Lawful.plan`): first run `x` with `L₀` edges, rays of `ms` edges, last ray with `L` edges.  For a plan that is a single
last ray see `Legal.edge`. -/
theorem plan_cost {E one : ℕ} (G : Legal w h E one) (x : Fin 6) (L₀ L : ℕ) (h0 : 1 ≤ L₀) (hx : x.val = 1 → 2 ≤ L₀) (hL : 1 ≤ L) : ∀ (ms : List ℕ), (∀ m ∈ ms, 2 ≤ m) →
    h * (L₀ + ms.sum + L) ≤ 2 * (X w false x L₀ + mids w ms + X w true 1 L) + h := by
  have a1 := G.edge0 x L₀ h0 hx
  have a2 := G.edge true 1 L hL
  have mid : ∀ ms : List ℕ, (∀ m ∈ ms, 2 ≤ m) → h * ms.sum ≤ 2 * mids w ms := by
    intro ms
    induction ms with
    | nil => intro _; simp [mids]
    | cons m ms ih =>
      intro hm
      have b1 := ih (fun k hk => hm k (List.mem_cons_of_mem _ hk))
      have b2 := hm m List.mem_cons_self
      have b3 := G.edge0 1 m (by omega) (fun _ => b2)
      rw [List.sum_cons, Nat.mul_add]
      simp only [mids]
      omega
  intro ms hm
  have a3 := mid ms hm
  rw [Nat.mul_add, Nat.mul_add]
  omega

set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 1000000

/-- **The inequalities of Lemma 7.4 hold for the three lines of the paper**: `E = 75.548`, `19.450`, `15.802`, `2 η = 1232.354`, `305.338`, `237.762`. -/
theorem lineA : Legal wA 1232354 75548 1425452 := legal_of (by decide +kernel)
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem lineB : Legal wB 305338 19450 354126 := legal_of (by decide +kernel)
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem lineC : Legal wC 237762 15802 271976 := legal_of (by decide +kernel)
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- with an allowance smaller by one unit the list is refused -/
theorem refused : ¬ Box wA 1232354 75547 1425452 ∧ ¬ Box wB 305338 19449 354126 ∧ ¬ Box wC 237762 15801 271976 :=
  ⟨fun B => absurd B.1 (by decide +kernel), fun B => absurd B.1 (by decide +kernel), fun B => absurd B.1 (by decide +kernel)⟩

end KagomeFront.Cost
