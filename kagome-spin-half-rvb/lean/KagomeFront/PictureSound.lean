/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Pictures
import KagomeFront.Cone
import Mathlib.Data.Nat.Bitwise

/-! # The tree of pictures is complete

`tree_sound`: if the program accepts the data of a beginning, then for EVERY chain with the local properties `Legal` there is a place `m ≤ 34` such that (8.1) holds with virtual plans that start at
the last `m` edges of the chain.  The induction goes over all four possible directions of the next older edge, so no case can be forgotten. -/

namespace KagomeFront.Pic

open Cost

/-! ## Nodes as numbers -/

theorem val_spec (g : ℤ) {p : ℤ × ℤ} (hp : box p = true) : ((val (cl g) (cod p) : ℕ) : ℤ) = advance g p + 128 := by
  have hp : -63 ≤ p.1 ∧ p.1 ≤ 63 ∧ -63 ≤ p.2 ∧ p.2 ≤ 63 := by simpa [box, and_assoc] using hp
  have e1 : Nat.div (cod p) 128 = (p.1 + 64).toNat := by change cod p / 128 = _; unfold cod; omega
  have e2 : Nat.mod (cod p) 128 = (p.2 + 64).toNat := by change cod p % 128 = _; unfold cod; omega
  change _ = adv g p.1 p.2 + 128
  rcases adv_cases g p.1 p.2 with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ <;> rw [k] <;> unfold cl <;> rw [h]
  · change ((Nat.div (cod p) 128 + 64 : ℕ) : ℤ) = _; rw [e1]; omega
  · change ((Nat.div (cod p) 128 + Nat.mod (cod p) 128 : ℕ) : ℤ) = _; rw [e1, e2]; omega
  · change ((Nat.mod (cod p) 128 + 64 : ℕ) : ℤ) = _; rw [e2]; omega
  · change ((192 - Nat.div (cod p) 128 : ℕ) : ℤ) = _; rw [e1]; omega
  · change ((256 - (Nat.div (cod p) 128 + Nat.mod (cod p) 128) : ℕ) : ℤ) = _; rw [e1, e2]; omega
  · change ((192 - Nat.mod (cod p) 128 : ℕ) : ℤ) = _; rw [e2]; omega

theorem adv_box (g : ℤ) {p : ℤ × ℤ} (hp : box p = true) : -126 ≤ advance g p ∧ advance g p ≤ 126 := by
  have hp : -63 ≤ p.1 ∧ p.1 ≤ 63 ∧ -63 ≤ p.2 ∧ p.2 ≤ 63 := by simpa [box, and_assoc] using hp
  change -126 ≤ adv g p.1 p.2 ∧ adv g p.1 p.2 ≤ 126
  rcases adv_cases g p.1 p.2 with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ <;> rw [k] <;> omega

theorem box_iff (p : ℤ × ℤ) : box p = true ↔ -63 ≤ p.1 ∧ p.1 ≤ 63 ∧ -63 ≤ p.2 ∧ p.2 ≤ 63 := by simp [box, and_assoc]

theorem cod_inj {p q : ℤ × ℤ} (hp : box p = true) (hq : box q = true) (h : cod p = cod q) : p = q := by
  rw [box_iff] at hp hq
  unfold cod at h
  ext <;> omega

theorem cod_lt {p : ℤ × ℤ} (hp : box p = true) : cod p < 16384 := by rw [box_iff] at hp; unfold cod; omega

theorem bits_spec : ∀ (l : List (ℤ × ℤ)) (v : ℕ), (bits l).testBit v = true ↔ ∃ q ∈ l, box q = true ∧ cod q = v
  | [], v => by simp [bits]
  | p :: ps, v => by
    rw [bits, Nat.testBit_or, Bool.or_eq_true, bits_spec ps v]
    by_cases hb : box p = true
    · rw [if_pos hb, Nat.testBit_two_pow]; simp [hb]
    · rw [if_neg hb]; simp [hb]

theorem clr_iff (occ q : ℕ) : clr occ q = true ↔ ¬ occ.testBit q = true := by
  have h : occ.testBit q = decide (occ / 2 ^ q % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  have e : Nat.land (Nat.shiftRight occ q) 1 = occ / 2 ^ q % 2 := by
    change (occ >>> q) &&& 1 = _
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  unfold clr
  rw [e, h, Nat.beq_eq]
  simp only [decide_eq_true_eq]
  omega

theorem look_eq (w T j : ℕ) : look w T j = T / 2 ^ (w * j) % 2 ^ w := by
  change (T >>> (w * j)) % 2 ^ w = _
  rw [Nat.shiftRight_eq_div_pow]

theorem look_cons (w h e a : ℕ) (he : e < 2 ^ w) : look w (h * 2 ^ w + e) (a + 1) = look w h a := by
  rw [look_eq, look_eq, show w * (a + 1) = w + w * a by ring, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_comm (h * 2 ^ w), Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt he, zero_add]

theorem look_head (w h e : ℕ) (he : e < 2 ^ w) : look w (h * 2 ^ w + e) 0 = e := by
  rw [look_eq, mul_zero, pow_zero, Nat.div_one, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]

theorem look_hist (h e : ℕ) (he : e < 2 ^ 26) : look 26 (h * 67108864 + e) 0 = e ∧ ∀ a, look 26 (h * 67108864 + e) (a + 1) = look 26 h a := by
  have q : (2 : ℕ) ^ 26 = 67108864 := by norm_num
  have h1 := look_head 26 h e he
  have h2 := fun a => look_cons 26 h e a he
  rw [q] at h1
  refine ⟨h1, fun a => ?_⟩
  have := h2 a
  rw [q] at this
  exact this

theorem lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem pow_eq' (a b : ℕ) : Nat.pow a b = a ^ b := rfl

theorem fw_eq (D p : ℕ) : fw D p = p + (if D % 6 = 0 then 256 else if D % 6 = 1 then 129 else if D % 6 = 2 then 1 else if D % 6 = 3 then 0 else if D % 6 = 4 then 127 else 255) - 128 := by
  have key : ∀ k, k < 6 → Nat.mod (Nat.div 8980742256526080 (Nat.pow 512 k)) 512 =
      (if k = 0 then 256 else if k = 1 then 129 else if k = 2 then 1 else if k = 3 then 0 else if k = 4 then 127 else 255) := by decide
  have h := key (D % 6) (Nat.mod_lt _ (by norm_num))
  unfold fw
  change p + Nat.mod (Nat.div _ (Nat.pow 512 (D % 6))) 512 - 128 = _
  rw [← h]

theorem fw_spec {D : ℕ} {d : ℤ} (hD : (D : ℤ) = d + 600) {p : ℤ × ℤ} (hp : box p = true) : fw D (cod p) = cod (p + u d) := by
  rw [box_iff] at hp
  rw [fw_eq]
  have e1 : (p + u d).1 = p.1 + ux d := rfl
  have e2 : (p + u d).2 = p.2 + uy d := rfl
  unfold cod
  rw [e1, e2]
  unfold ux uy
  split_ifs <;> omega

theorem gate_spec {b : Beg} (sm : b.small) {q : ℤ × ℤ} (hq : box q = true) (h : ¬ b.shut q) : gate b.par (cod q) = true := by
  have v1 := val_spec b.g hq
  have v2 := val_spec (b.way + 1) hq
  have v3 := val_spec (b.way + 2) hq
  have w1 := adv_box b.g hq
  have w2 := adv_box (b.way + 1) hq
  have w3 := adv_box (b.way + 2) hq
  unfold Beg.shut Beg.cy Beg.cs at h
  rw [not_or] at h
  obtain ⟨h1, h2⟩ := h
  unfold gate
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true]
  constructor
  · by_cases f : b.fixed
    · right
      have h1 : ¬ advance b.g (lastNode (0, 0) (dirs 0 b.l)) < advance b.g q + 8 := fun x => h1 ⟨f, x⟩
      change Nat.ble (val (cl b.g) (cod q) + 8) (advance b.g (lastNode (0, 0) (dirs 0 b.l)) + 128).toNat = true
      rw [Nat.ble_eq]
      omega
    · left
      change Nat.beq (if b.fixed then 1 else 0) 0 = true
      rw [if_neg f]; rfl
  · by_cases f : b.lg = 0
    · left
      change Nat.beq (if b.lg = 0 then 0 else 1) 0 = true
      rw [if_pos f]; rfl
    · right
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      intro hh
      simp only [Bool.and_eq_true, Nat.ble_eq] at hh
      obtain ⟨k1, k2, k3, k4⟩ := hh
      change (advance (b.way + 2) b.org + 128).toNat + 1 ≤ val (cl (b.way + 2)) (cod q) at k1
      change val (cl (b.way + 2)) (cod q) ≤ (advance (b.way + 2) b.org + 128).toNat + 4 at k2
      change (advance (b.way + 1) b.org + 7 + 128).toNat ≤ val (cl (b.way + 1)) (cod q) at k3
      change val (cl (b.way + 1)) (cod q) ≤ (advance (b.way + 1) b.org + b.len + 128).toNat at k4
      obtain ⟨m1, m2⟩ := sm.resolve_left f
      exact h2 ⟨f, by omega, by omega, by omega, by omega⟩

theorem stay_spec {b : Beg} {q : ℤ × ℤ} (hq : box q = true) (h : stay b.par (cod q) = true) : b.near q := by
  have v1 := val_spec b.way hq
  have v2 := val_spec (b.way + 1) hq
  unfold stay at h
  rw [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  unfold Beg.near Beg.cx Beg.cs
  rcases h with h | ⟨h1, h2⟩
  · left
    change Nat.beq (if b.lg = 0 then 0 else 1) 0 = true at h
    by_contra f
    rw [if_neg f] at h; exact absurd h (by decide)
  · right
    change val (cl b.way) (cod q) + 1 ≤ (advance b.way b.org + b.len + 128).toNat at h1
    change val (cl (b.way + 1)) (cod q) + 1 ≤ (advance (b.way + 1) b.org + b.len + 128).toNat at h2
    constructor <;> omega

/-! ## Bounds along a legal chain -/

variable {b : Beg} {A : ℕ → ℤ}

theorem nd_bound (A : ℕ → ℤ) : ∀ m : ℕ, -(m : ℤ) ≤ (nd A m).1 ∧ (nd A m).1 ≤ m ∧ -(m : ℤ) ≤ (nd A m).2 ∧ (nd A m).2 ≤ m
  | 0 => by simp [nd]
  | m + 1 => by
    have h := nd_bound A m
    have e1 : (nd A (m + 1)).1 = (nd A m).1 - ux (A m) := rfl
    have e2 : (nd A (m + 1)).2 = (nd A m).2 - uy (A m) := rfl
    rw [e1, e2]
    push_cast
    rcases u_cases (A m) with k | k | k | k | k | k <;> omega

theorem add_bound {p : ℤ × ℤ} {M : ℤ} (h : -M ≤ p.1 ∧ p.1 ≤ M ∧ -M ≤ p.2 ∧ p.2 ≤ M) (d : ℤ) : -(M + 1) ≤ (p + u d).1 ∧ (p + u d).1 ≤ M + 1 ∧ -(M + 1) ≤ (p + u d).2 ∧ (p + u d).2 ≤ M + 1 := by
  have e1 : (p + u d).1 = p.1 + ux d := rfl
  have e2 : (p + u d).2 = p.2 + uy d := rfl
  rw [e1, e2]
  rcases u_cases d with k | k | k | k | k | k <;> omega

theorem out_bound {M : ℕ} (L : ∀ k, k < M → Legal b A k) : ∀ m, m ≤ M → -(2 * (m : ℤ)) ≤ out A m ∧ out A m ≤ m
  | 0, _ => by simp [out]
  | m + 1, h => by
    have h1 := out_bound L m (by omega)
    have h2 := (L m (by omega)).turn
    have e : out A (m + 1) = A m := rfl
    rw [e]; push_cast; omega

theorem nd_back (A : ℕ → ℤ) (m : ℕ) : nd A (m + 1) = nd A m + u (A m + 3) := by
  have e : u (A m + 3) = -u (A m) := by
    unfold u; rw [ux_add_three, uy_add_three]; rfl
  rw [e]; change nd A m - u (A m) = _; exact sub_eq_add_neg _ _

theorem class_unique {r r' T T' N N' : ℕ} (h : Class A r T N) (h' : Class A r' T' N') : T = T' ∧ N = N' := by
  have e : r = r' := by
    rcases Nat.lt_trichotomy r r' with l | l | l
    · exact absurd (h'.straight r l) h.corner
    · exact l
    · exact absurd (h.straight r' l) h'.corner
  subst e
  exact ⟨h.T.trans h'.T.symm, h.N.trans h'.N.symm⟩

theorem nd_straight {n : ℕ} (h : ∀ j, j < n → A j = 0) : ∀ m, m ≤ n → nd A m = (-(m : ℤ), 0)
  | 0, _ => rfl
  | m + 1, hm => by
    have e := nd_straight h m (by omega)
    change nd A m - u (A m) = _
    rw [e, h m (by omega)]
    ext
    · change -(m : ℤ) - ux 0 = _
      have : ux 0 = 1 := by decide
      rw [this]; push_cast; ring
    · change (0 : ℤ) - uy 0 = 0
      have : uy 0 = 0 := by decide
      rw [this]; ring

/-! ## The state of the program -/

/-- entry of `hist` -/
def ent (A : ℕ → ℤ) (k : ℕ) : ℕ := cod (nd A k) + 16384 * (out A k + 600).toNat

structure Inv (b : Beg) (A : ℕ → ℤ) (m p cu occ hist : ℕ) (pr : Bool) (n t : ℕ) : Prop where
  p : p = cod (nd A m)
  cu : (cu : ℤ) = out A m + 600
  occ : ∀ v, occ.testBit v = true ↔ ∃ q, box q = true ∧ cod q = v ∧ Known b A m q
  hist : ∀ a, a ≤ m → look 26 hist a = ent A (m - a)
  pr : pr = true → (m = 0 ∧ b.l.headD 0 = 1 ∧ b.lone = false) ∨ ∃ j, m = j + 1 ∧ A j = out A j + 1
  nt : (t = 2 ∧ n = min m 3 ∧ ∀ j, j < m → A j = 0) ∨ (t < 2 ∧ ∃ r, r < m ∧ Class A r t n)

theorem occ_iff {m p cu occ hist n t : ℕ} {pr : Bool} (I : Inv b A m p cu occ hist pr n t) {q : ℤ × ℤ} (hq : box q = true) : clr occ (cod q) = true ↔ ¬ Known b A m q := by
  rw [clr_iff, I.occ]
  constructor
  · intro h k; exact h ⟨q, hq, rfl, k⟩
  · rintro h ⟨q', h1, h2, h3⟩; rw [cod_inj h1 hq h2] at h3; exact h h3

theorem ent_parts {M k : ℕ} (L : ∀ j, j < M → Legal b A j) (hM : M ≤ 40) (hk : k ≤ M) : ent A k < 2 ^ 26 ∧ ent A k % 16384 = cod (nd A k) ∧ ((ent A k / 16384 : ℕ) : ℤ) = out A k + 600 := by
  have h1 := out_bound L k hk
  have h2 := nd_bound A k
  have h3 := cod_lt (p := nd A k) (by rw [box_iff]; omega)
  unfold ent
  norm_num
  omega

/-! ## The table of plans -/

theorem mem_square {q : ℤ × ℤ} (h1 : -8 ≤ q.1) (h2 : q.1 < 8) (h3 : -8 ≤ q.2) (h4 : q.2 < 8) : q ∈ square := by
  unfold square
  rw [List.mem_map]
  refine ⟨((q.1 + 8) * 16 + (q.2 + 8)).toNat, by rw [List.mem_range]; omega, ?_⟩
  ext
  · change (((((q.1 + 8) * 16 + (q.2 + 8)).toNat / 16 : ℕ) : ℤ)) - 8 = q.1; omega
  · change (((((q.1 + 8) * 16 + (q.2 + 8)).toNat % 16 : ℕ) : ℤ)) - 8 = q.2; omega

theorem dead_near {c i : ℕ} {q : ℤ × ℤ} (hi : i < 6) (h : dead c i q = true) : -8 ≤ q.1 ∧ q.1 < 8 ∧ -8 ≤ q.2 ∧ q.2 < 8 := by
  unfold dead at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩, -⟩ := h
  split_ifs at h1 h2 h5 h6 <;> omega

/-- the masks do not meet: no node of the list is dead -/
theorem alive_of {l : List (ℤ × ℤ)} {c : ℕ} (hc : c < 24) (h : bits l / 2 ^ 7168 &&& zoneT.getD c 0 = 0) {q : ℤ × ℤ} (hq : q ∈ l) : dead (c / 6) (c % 6) q = false := by
  by_contra hd
  have hd : dead (c / 6) (c % 6) q = true := by simpa using hd
  obtain ⟨n1, n2, n3, n4⟩ := dead_near (Nat.mod_lt _ (by norm_num)) hd
  have hb : box q = true := by rw [box_iff]; omega
  have z := (List.all_eq_true.1 zoneT_ok) c (List.mem_range.mpr hc)
  rw [beq_iff_eq] at z
  have b1 : (zone c).testBit (cod q) = true := (bits_spec _ _).mpr ⟨q, List.mem_filter.mpr ⟨mem_square n1 n2 n3 n4, hd⟩, hb, rfl⟩
  have b2 : (bits l).testBit (cod q) = true := (bits_spec _ _).mpr ⟨q, hq, hb, rfl⟩
  have big : 7168 ≤ cod q := by unfold cod; omega
  obtain ⟨v, hv⟩ : ∃ v, cod q = v + 7168 := ⟨cod q - 7168, by omega⟩
  rw [← z, hv, Nat.testBit_mul_two_pow] at b1
  have b1 : (zoneT.getD c 0).testBit v = true := by simpa using b1
  have b3 : (bits l / 2 ^ 7168).testBit v = true := by rw [Nat.testBit_div_two_pow, ← hv]; exact b2
  have := congrArg (fun x => x.testBit v) h
  simp only [Nat.testBit_and, b1, b3, Nat.zero_testBit] at this
  exact absurd this (by decide)

/-- fields of an entry -/
def eP (E : ℕ) : ℤ × ℤ := (((E / 2 ^ 56 % 16384 / 128 : ℕ) : ℤ) - 64, ((E / 2 ^ 56 % 16384 % 128 : ℕ) : ℤ) - 64)
def eD (E : ℕ) : ℤ := ((E / 2 ^ 70 % 4096 : ℕ) : ℤ) - 600

theorem cod_eP (E : ℕ) : cod (eP E) = E / 2 ^ 56 % 16384 := by unfold cod eP; simp only; omega

theorem ent_sound {E r : ℕ} (h : entB b E r = true) : Fits b.last (dirs 0 b.l) (eP E) (dirs (eD E) (digs 20 r)) ∧ 1 ≤ (digs 20 r).headD 0 ∧ box (eP E) = true ∧
    newCost (min 2 (E / 2 ^ 82)) b.last (b.place (eD E)) (digs 20 r) = E % 2 ^ 32 ∧ (∀ q ∈ (digs 20 r).tail, 2 ≤ q) ∧
    (b.lg ≠ 0 → 1 ≤ eD E + b.lg ∧ (∀ q ∈ nodes (eP E) (dirs (eD E) ((digs 20 r).take (b.place (eD E) - 1))), b.near q) ∧
      ∀ q, Fits b.last (dirs 0 (raise (b.lg - 1) q b.l)) (eP E) (dirs (eD E) (raise (b.place (eD E) - 1) q (digs 20 r)))) ∧
    ∀ c, c < 24 → (E / 2 ^ 32).testBit c = true → (∀ q ∈ (nodes (eP E) (dirs (eD E) (digs 20 r))).tail ++ tips (eP E) (dirs (eD E) (digs 20 r) ++ [b.g - 1]), dead (c / 6) (c % 6) q = false) ∧
      (min 2 (E / 2 ^ 82) ≠ 2 → dead (c / 6) (c % 6) (eP E) = false) ∧
      (min 2 (E / 2 ^ 82) = 2 → c / 6 + c % 6 / 3 ≤ 1 ∨ c / 6 + c % 6 / 3 = 2 ∧ c % 6 % 3 = 0) := by
  unfold entB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hw⟩, h0⟩, h4⟩ := h
  obtain ⟨f2, f1, f3⟩ := Item.sound h1
  refine ⟨f1, f2, h2, beq_iff_eq.mp h3, fun q hq => Nat.ble_eq.mp (List.all_eq_true.1 hw q hq), fun hl => ?_, fun c hc hm => ?_⟩
  · rw [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h0
    obtain ⟨k1, k2⟩ := h0.resolve_left hl
    refine ⟨k1, fun q hq => by simpa using k2 q hq, fun q => ?_⟩
    have := f3 (b.lg - 1) (by change b.lg = _; omega) q
    have e : (eD E + ((b.lg - 1 : ℕ) : ℤ)).toNat = b.place (eD E) - 1 := by unfold Beg.place; rw [if_neg hl]; omega
    change Fits b.last (dirs 0 (raise (b.lg - 1) q b.l)) (eP E) (dirs (eD E) (raise (eD E + ((b.lg - 1 : ℕ) : ℤ)).toNat q (digs 20 r))) at this
    rwa [e] at this
  have h5 := (List.all_eq_true.1 h4) c (List.mem_range.mpr hc)
  rw [hm] at h5
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h5
  obtain ⟨h6, h7⟩ := h5
  refine ⟨fun q hq => alive_of hc h6 (by rw [List.append_assoc]; exact List.mem_append_right _ hq), fun hk => alive_of hc h6 ?_, fun hk => ?_⟩
  · rw [if_neg hk]; simp [eP]
  · rw [hk] at h7
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h7
    exact h7

theorem start_sound {M m p cu occ hist n t T N E a i r : ℕ} {pr : Bool} (L : ∀ j, j < M → Legal b A j) (hM : M ≤ 34) (hm : m ≤ M) (I : Inv b A m p cu occ hist pr n t)
    (C : Class A r T N) (hb : box (eP E) = true)
    (sh : min 2 (E / 2 ^ 82) = 2 → T = 1 → N + i / 3 ≤ 1 ∨ N + i / 3 = 2 ∧ i % 3 = 0)
    (h : startB m hist occ T N E a = true) :
    (min 2 (E / 2 ^ 82) = 0 ∧ ∃ j, j ≤ m ∧ eP E = nd A j ∧ out A j < eD E ∧ eD E ≤ out A j + 3) ∨
    (min 2 (E / 2 ^ 82) = 1 ∧ ∃ j, j < m ∧ A j = out A j + 1 ∧ eD E = A j ∧ eP E = nd A j + u (A j) ∧ ¬ Known b A m (eP E + u (eD E))) ∨
    (min 2 (E / 2 ^ 82) = 2 ∧ T = 1 ∧ N ≤ 2 ∧ N ≤ m ∧ eP E = nd A N ∧ (eD E = 2 ∨ eD E = 3) ∧ (N + i / 3 ≤ 1 ∨ N + i / 3 = 2 ∧ i % 3 = 0)) := by
  unfold startB at h
  simp only [force_eq] at h
  have s1 : Nat.shiftRight E 56 = E / 2 ^ 56 := Nat.shiftRight_eq_div_pow _ _
  have s2 : Nat.shiftRight E 70 = E / 2 ^ 70 := Nat.shiftRight_eq_div_pow _ _
  have s3 : Nat.shiftRight E 82 = E / 2 ^ 82 := Nat.shiftRight_eq_div_pow _ _
  rw [s1, s2, s3] at h
  have cP := cod_eP E
  have eDn : ((E / 2 ^ 70 % 4096 : ℕ) : ℤ) = eD E + 600 := by unfold eD; ring
  have boxnd : ∀ j, j ≤ m + 1 → box (nd A j) = true := fun j hj => by have := nd_bound A j; rw [box_iff]; omega
  change (match E / 2 ^ 82 with
    | 0 => Nat.ble a m && (Nat.beq (look 26 hist a % 16384) (E / 2 ^ 56 % 16384) && (Nat.ble (Nat.succ (look 26 hist a / 16384)) (E / 2 ^ 70 % 4096) && Nat.ble (E / 2 ^ 70 % 4096) (look 26 hist a / 16384 + 3)))
    | 1 => Nat.ble 1 a && (Nat.ble a m && (Nat.beq (look 26 hist (a - 1) / 16384) (E / 2 ^ 70 % 4096) && (Nat.beq (Nat.succ (look 26 hist a / 16384)) (E / 2 ^ 70 % 4096) &&
        (Nat.beq (fw (E / 2 ^ 70 % 4096) (look 26 hist a % 16384)) (E / 2 ^ 56 % 16384) && clr occ (fw (E / 2 ^ 70 % 4096) (E / 2 ^ 56 % 16384))))))
    | _ => Nat.beq T 1 && (Nat.ble N 2 && (Nat.ble N m && (Nat.beq (E / 2 ^ 56 % 16384) (8256 - 128 * N) && (Nat.beq (E / 2 ^ 70 % 4096) 602 || Nat.beq (E / 2 ^ 70 % 4096) 603))))) = true at h
  rw [← cP] at h
  rcases hk : E / 2 ^ 82 with _ | _ | k
  · left
    rw [hk] at h
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [I.hist a h1] at h2 h3 h4
    obtain ⟨-, e2, e3⟩ := ent_parts L (by omega) (show m - a ≤ M by omega)
    rw [e2] at h2
    exact ⟨rfl, m - a, by omega, (cod_inj (boxnd _ (by omega)) hb h2).symm, by omega, by omega⟩
  · right; left
    rw [hk] at h
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    rw [I.hist a h1] at h3 h4
    rw [I.hist (a - 1) (by omega), show m - (a - 1) = m - a + 1 by omega] at h2
    obtain ⟨-, e2, e3⟩ := ent_parts L (by omega) (show m - a ≤ M by omega)
    obtain ⟨-, -, e4⟩ := ent_parts L (by omega) (show m - a + 1 ≤ M by omega)
    have o : out A (m - a + 1) = A (m - a) := rfl
    rw [o] at e4
    have d1 : eD E = A (m - a) := by omega
    have nb := add_bound (nd_bound A (m - a)) (eD E)
    rw [e2, fw_spec eDn (boxnd _ (by omega))] at h4
    have hP : eP E = nd A (m - a) + u (A (m - a)) := by rw [← d1]; exact (cod_inj (by rw [box_iff]; omega) hb h4).symm
    have pb : -((m : ℤ) + 1) ≤ (eP E).1 ∧ (eP E).1 ≤ m + 1 ∧ -((m : ℤ) + 1) ≤ (eP E).2 ∧ (eP E).2 ≤ m + 1 := by rw [hP, ← d1]; omega
    have pb2 := add_bound pb (eD E)
    rw [fw_spec eDn hb] at h5
    exact ⟨rfl, m - a, by omega, by omega, d1, hP, (occ_iff I (by rw [box_iff]; omega)).mp h5⟩
  · right; right
    rw [hk] at h sh
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have e : min 2 (k + 1 + 1) = 2 := by omega
    have rN : N = r := by have := C.N; omega
    have st := nd_straight (A := A) (n := r) C.straight N (by omega)
    refine ⟨e, h1, h2, h3, ?_, by omega, sh e h1⟩
    rw [st]
    refine cod_inj hb (by rw [box_iff]; simp only; omega) (h4.trans ?_)
    unfold cod; simp only; omega

/-! ## The sum -/

theorem sum_sound {T' len m hist occ ty n base rhs : ℕ} : ∀ (ps : List ℕ) (i v acc : ℕ), sumB T' len m hist occ ty n base rhs ps i v acc = true →
    ∃ cs : List ℕ, cs.length = ps.length ∧ acc + (List.zipWith (· * ·) ps cs).sum ≤ rhs ∧
      ∀ k, k < ps.length → ∃ j a, j < len ∧ (look 84 T' j / 2 ^ 32).testBit (base + (i + k)) = true ∧ startB m hist occ ty n (look 84 T' j) a = true ∧ cs.getD k 0 = look 84 T' j % 2 ^ 32
  | [], i, v, acc, h => ⟨[], rfl, by simpa [sumB, Nat.ble_eq] using h, fun k hk => absurd hk (by simp)⟩
  | p :: ps, i, v, acc, h => by
    simp only [sumB, force_eq, Bool.cond_eq_ite, Bool.and_eq_true, Nat.ble_eq] at h
    split_ifs at h with hc
    · obtain ⟨c1, c2, c3⟩ := hc
      obtain ⟨cs, l1, l2, l3⟩ := sum_sound ps _ _ _ h
      refine ⟨look 84 T' (Nat.div (Nat.mod v 65536) 32) % 2 ^ 32 :: cs, by simp [l1], ?_, fun k hk => ?_⟩
      · rw [List.zipWith_cons_cons, List.sum_cons]
        have e : Nat.add acc (Nat.mul p (Nat.mod (look 84 T' (Nat.div (Nat.mod v 65536) 32)) 4294967296)) = acc + p * (look 84 T' (Nat.div (Nat.mod v 65536) 32) % 2 ^ 32) := rfl
        rw [e] at l2
        omega
      · cases k with
        | zero =>
          refine ⟨_, _, c1, ?_, c3, by simp⟩
          have q : ¬ clr (Nat.shiftRight (look 84 T' (Nat.div (Nat.mod v 65536) 32)) 32) (Nat.add base i) = true := by simpa using c2
          rw [clr_iff, not_not] at q
          have s : Nat.shiftRight (look 84 T' (Nat.div (Nat.mod v 65536) 32)) 32 = look 84 T' (Nat.div (Nat.mod v 65536) 32) / 2 ^ 32 := Nat.shiftRight_eq_div_pow _ _
          rw [s] at q
          exact q
        | succ k =>
          obtain ⟨j, a, j1, j2, j3, j4⟩ := l3 k (by simpa using hk)
          refine ⟨j, a, j1, ?_, j3, by simpa using j4⟩
          rw [show i + (k + 1) = Nat.succ i + k by omega]; exact j2

theorem sum_allow (e : ℕ) : ∀ (ps cs : List ℕ), cs.length = ps.length → (List.zipWith (fun p c => p * (c + e)) ps cs).sum = (List.zipWith (· * ·) ps cs).sum + e * ps.sum
  | [], cs, h => by simp
  | p :: ps, [], h => by simp at h
  | p :: ps, c :: cs, h => by
    have := sum_allow e ps cs (by simpa using h)
    simp only [List.zipWith_cons_cons, List.sum_cons, this]
    ring

theorem probs_len (K : ℕ) : (probs (losses K)).length ≤ 6 := by
  rcases K with _ | _ | _ | K
  · decide
  · decide
  · decide
  · change (probs [434, 434, 434]).length ≤ 6; decide

theorem fam_sound {D : Data} (h1 : checkPlans D = true) (h2 : checkSides D = true) {M m p cu occ hist n t T N v r : ℕ} {pr : Bool} (L : ∀ j, j < M → Legal D.b A j) (hM : M ≤ 34) (hm : m ≤ M)
    (I : Inv D.b A m p cu occ hist pr n t) (C : Class A r T N) (h : famB D m hist occ T N v = true) : Solved D.b A m T N := by
  have hN : N ≤ 3 := by have := C.N; omega
  have hT : T < 2 := by have := C.T; split_ifs at this <;> omega
  have hs := (List.all_eq_true.1 h2) (4 * T + N) (List.mem_range.mpr (by omega))
  rw [show (4 * T + N) / 4 = T + N / 4 by omega, show (4 * T + N) % 4 = N % 4 by omega] at hs
  unfold Solved
  simp only
  by_cases hu : unitK D.b N = 3 ∧ N = 1
  · exact Or.inl hu
  right
  rcases Nat.lt_or_ge N 4 with h4 | h4
  swap
  · omega
  rw [Nat.mod_eq_of_lt h4, Nat.div_eq_of_lt h4, add_zero, Bool.and_eq_true] at hs
  obtain ⟨s1, s2⟩ := hs
  have hu' : (unitK D.b N == 3 && N == 1) = false := by
    rw [Bool.eq_false_iff]; intro hh; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hh; exact hu hh
  unfold psB at s1
  unfold rhsB at s2
  rw [hu'] at s1 s2
  simp only [Bool.false_eq_true, if_false, beq_iff_eq, Bool.false_or, Nat.ble_eq] at s1 s2
  unfold famB at h
  simp only [force_eq] at h
  change sumB D.T D.len m hist occ T N (6 * (cond (Nat.beq T 1) N 3)) (D.rhs.getD (4 * T + N) 0) (D.ps.getD (4 * T + N) []) 0 v 0 = true at h
  rw [s1] at h
  obtain ⟨cs, l1, l2, l3⟩ := sum_sound _ _ _ _ h
  refine ⟨cs, l1, fun i hi => ?_, ?_⟩
  · obtain ⟨j, a, j1, j2, j3, j4⟩ := l3 i hi
    have hi6 := lt_of_lt_of_le hi (probs_len _)
    have ej := (List.all_eq_true.1 h1) j (List.mem_range.mpr j1)
    obtain ⟨f1, f2, f3, f4, fw, f6, f5⟩ := ent_sound ej
    have cl : cond (Nat.beq T 1) N 3 = if T = 1 then N else 3 := by
      by_cases e : T = 1
      · subst e; rfl
      · rw [if_neg e]; have : Nat.beq T 1 = false := by rw [Bool.eq_false_iff]; intro hh; exact e (Nat.beq_eq ▸ hh)
        rw [this]; rfl
    rw [cl, zero_add] at j2
    set K := if T = 1 then N else 3 with hK
    have K3 : K ≤ 3 := by rw [hK]; split_ifs <;> omega
    obtain ⟨g1, g2, g3⟩ := f5 (6 * K + i) (by omega) j2
    have e1 : (6 * K + i) / 6 = K := by omega
    have e2 : (6 * K + i) % 6 = i := by omega
    rw [e1, e2] at g1 g2 g3
    refine ⟨min 2 (look 84 D.T j / 2 ^ 82), eP (look 84 D.T j), eD (look 84 D.T j), _, f1, f2, fw, f4.trans j4.symm, f6, ?_, g1, g2⟩
    exact start_sound L hM hm I C f3 (fun a1 a2 => by have := g3 a1; rw [hK, if_pos a2] at this; exact this) j3
  · rw [sum_allow allow _ _ l1]
    omega

theorem leaf_sound {D : Data} (h1 : checkPlans D = true) (h2 : checkSides D = true) {M m p cu occ hist n t T N v r : ℕ} {pr : Bool} (L : ∀ j, j < M → Legal D.b A j) (hM : M ≤ 34) (hm : m ≤ M)
    (I : Inv D.b A m p cu occ hist pr n t) (C : Class A r T N) (h : leaf D m hist occ n t v = true) : Solved D.b A m T N := by
  unfold leaf at h
  rcases I.nt with ⟨t2, n2, z⟩ | ⟨t2, r', -, C'⟩
  · rw [t2] at h
    change (Nat.beq n 3 && (famB D m hist occ 0 3 (Nat.mod v 79228162514264337593543950336) && famB D m hist occ 1 3 (Nat.div v 79228162514264337593543950336))) = true at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨q1, q2, q3⟩ := h
    have rm : m ≤ r := by
      by_contra hh
      exact C.corner (z r (by omega))
    have eN : N = 3 := by have := C.N; omega
    have hT : T = 0 ∨ T = 1 := by have := C.T; split_ifs at this <;> omega
    rcases hT with rfl | rfl
    · subst eN; exact fam_sound h1 h2 L hM hm I C q2
    · subst eN; exact fam_sound h1 h2 L hM hm I C q3
  · have : Nat.beq t 2 = false := by rw [Bool.eq_false_iff]; intro hh; have := Nat.beq_eq ▸ hh; omega
    rw [this, cond_false] at h
    obtain ⟨e1, e2⟩ := class_unique C' C
    subst e1 e2
    exact fam_sound h1 h2 L hM hm I C h

/-! ## One step backwards -/

theorem inv_next {M m p cu occ hist n t : ℕ} {pr : Bool} (L : ∀ j, j < M → Legal b A j) (hM : M ≤ 34) (hm : m < M) (I : Inv b A m p cu occ hist pr n t) {kind Dn : ℕ}
    (hD : (Dn : ℤ) = A m + 600) (hk : (kind = 0 ∧ A m = out A m) ∨ (kind = 1 ∧ A m = out A m + 1) ∨ (kind = 2 ∧ A m ≠ out A m ∧ A m ≠ out A m + 1)) :
    Inv b A (m + 1) (fw (Dn + 3) p) Dn (Nat.lor (Nat.lor occ (Nat.pow 2 (fw (Dn + 3) p))) (cond (Nat.beq kind 0) 0 (Nat.pow 2 (fw Dn p))))
      (hist * 67108864 + (fw (Dn + 3) p + 16384 * Dn)) (Nat.beq kind 1) (cond (Nat.beq t 2) (cond (Nat.beq kind 0) (cond (Nat.beq n 3) 3 (Nat.succ n)) n) n)
      (cond (Nat.beq t 2) (cond (Nat.beq kind 0) 2 (cond (Nat.beq kind 1) 1 0)) t) := by
  have b0 := nd_bound A m
  have b1 := nd_bound A (m + 1)
  have b2 := add_bound b0 (A m)
  push_cast at b1
  have x0 : box (nd A m) = true := by rw [box_iff]; omega
  have x1 : box (nd A (m + 1)) = true := by rw [box_iff]; omega
  have x2 : box (nd A m + u (A m)) = true := by rw [box_iff]; omega
  have q1 : fw (Dn + 3) p = cod (nd A (m + 1)) := by rw [I.p, nd_back, fw_spec (D := Dn + 3) (d := A m + 3) (by push_cast; omega) x0]
  have q2 : fw Dn p = cod (nd A m + u (A m)) := by rw [I.p, fw_spec hD x0]
  have ob := out_bound L (m + 1) hm
  have oe : out A (m + 1) = A m := rfl
  have ek : fw (Dn + 3) p + 16384 * Dn = ent A (m + 1) := by
    unfold ent; rw [q1, oe, ← hD]; rfl
  have el : ent A (m + 1) < 2 ^ 26 := (ent_parts L (by omega) hm).1
  refine ⟨q1, by rw [oe]; exact hD, fun v => ?_, fun a ha => ?_, fun h => ?_, ?_⟩
  · have e1 : (Nat.lor (Nat.lor occ (Nat.pow 2 (fw (Dn + 3) p))) (cond (Nat.beq kind 0) 0 (Nat.pow 2 (fw Dn p)))).testBit v = true ↔
        (occ.testBit v = true ∨ fw (Dn + 3) p = v) ∨ (kind ≠ 0 ∧ fw Dn p = v) := by
      rw [lor_eq, lor_eq, pow_eq', pow_eq']
      rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
      by_cases k0 : kind = 0
      · subst k0
        change (_ ∨ _) ∨ Nat.testBit 0 v = true ↔ _
        rw [Nat.zero_testBit]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact absurd h (by decide)
        · rintro (h | ⟨h, -⟩)
          · exact Or.inl h
          · exact absurd rfl h
      · have : Nat.beq kind 0 = false := by rw [Bool.eq_false_iff]; intro hh; exact k0 (Nat.beq_eq ▸ hh)
        rw [this, cond_false, Nat.testBit_two_pow, decide_eq_true_eq]
        exact or_congr Iff.rfl ⟨fun h => ⟨k0, h⟩, fun h => h.2⟩
    rw [e1, I.occ v, q1, q2]
    have knd : kind ≠ 0 ↔ A m ≠ out A m := by omega
    constructor
    · rintro ((⟨q, h1, h2, h3⟩ | h) | ⟨h, h'⟩)
      · refine ⟨q, h1, h2, ?_⟩
        rcases h3 with h3 | ⟨j, j1, j2⟩ | ⟨j, j1, j2⟩
        · exact Or.inl h3
        · exact Or.inr (Or.inl ⟨j, by omega, j2⟩)
        · exact Or.inr (Or.inr ⟨j, by omega, j2⟩)
      · exact ⟨_, x1, h, Or.inr (Or.inl ⟨m + 1, le_rfl, rfl⟩)⟩
      · exact ⟨_, x2, h', Or.inr (Or.inr ⟨m, by omega, knd.mp h, rfl⟩)⟩
    · rintro ⟨q, h1, h2, h3⟩
      rcases h3 with h3 | ⟨j, j1, j2⟩ | ⟨j, j1, j2, j3⟩
      · exact Or.inl (Or.inl ⟨q, h1, h2, Or.inl h3⟩)
      · rcases Nat.lt_or_ge j (m + 1) with h | h
        · exact Or.inl (Or.inl ⟨q, h1, h2, Or.inr (Or.inl ⟨j, by omega, j2⟩)⟩)
        · obtain rfl : j = m + 1 := by omega
          rw [j2] at h2; exact Or.inl (Or.inr h2)
      · rcases Nat.lt_or_ge j m with h | h
        · exact Or.inl (Or.inl ⟨q, h1, h2, Or.inr (Or.inr ⟨j, h, j2, j3⟩)⟩)
        · obtain rfl : j = m := by omega
          rw [j3] at h2; exact Or.inr ⟨knd.mpr j2, h2⟩
  · rw [ek]
    obtain ⟨g1, g2⟩ := look_hist hist (ent A (m + 1)) el
    cases a with
    | zero => rw [g1, Nat.sub_zero]
    | succ a => rw [g2 a, I.hist a (by omega), show m + 1 - (a + 1) = m - a by omega]
  · refine Or.inr ⟨m, rfl, ?_⟩
    have : kind = 1 := Nat.eq_of_beq_eq_true h
    omega
  · rcases I.nt with ⟨t2, n2, z⟩ | ⟨t2, r, r1, C⟩
    · have o0 : out A m = 0 := by
        cases m with
        | zero => rfl
        | succ m => exact z m (by omega)
      subst t2
      rcases hk with ⟨k, e⟩ | ⟨k, e⟩ | ⟨k, e, e'⟩
      · left
        subst k
        refine ⟨rfl, ?_, fun j hj => ?_⟩
        · by_cases n3 : n = 3
          · subst n3; change 3 = _; omega
          · have : Nat.beq n 3 = false := by rw [Bool.eq_false_iff]; intro hh; exact n3 (Nat.beq_eq ▸ hh)
            change cond (Nat.beq n 3) 3 (n + 1) = _
            rw [this, cond_false]; omega
        · rcases Nat.lt_or_ge j m with h | h
          · exact z j h
          · rw [show j = m by omega, e, o0]
      · right
        subst k
        refine ⟨by change 1 < 2; norm_num, m, by omega, z, by omega, n2, ?_⟩
        rw [e, o0]; rfl
      · right
        subst k
        refine ⟨by change 0 < 2; norm_num, m, by omega, z, by omega, n2, ?_⟩
        rw [if_neg (by omega)]; rfl
    · right
      have : Nat.beq t 2 = false := by rw [Bool.eq_false_iff]; intro hh; have := Nat.beq_eq ▸ hh; omega
      rw [this, cond_false, cond_false]
      exact ⟨t2, r, by omega, C⟩

theorem child_sound {D : Data} (h1 : checkPlans D = true) (h2 : checkSides D = true) (sm : D.b.small)
    {M m p cu occ hist n t T N r : ℕ} {pr : Bool} (L : ∀ j, j < M → Legal D.b A j) (hM : M ≤ 34) (hm : m < M)
    (I : Inv D.b A m p cu occ hist pr n t) (near : ∀ i, i ≤ m → D.b.near (nd A i)) (C : Class A r T N) {rec : Run} {kind Dn : ℕ} {ok : Bool} {hs : List ℕ}
    (hD : (Dn : ℤ) = A m + 600) (hk : (kind = 0 ∧ A m = out A m) ∨ (kind = 1 ∧ A m = out A m + 1) ∨ (kind = 2 ∧ A m ≠ out A m ∧ A m ≠ out A m + 1)) (hok : ok = true)
    (hrec : ∀ p cu occ hist pr n t hs, Inv D.b A (m + 1) p cu occ hist pr n t → (∀ i, i ≤ m + 1 → D.b.near (nd A i)) → (rec (m + 1) p cu occ hist pr n t hs).isSome = true → ∃ k, k ≤ 34 ∧ (∀ i, i ≤ k → D.b.near (nd A i)) ∧ Solved D.b A k T N)
    (h : (child D D.b.par rec m p occ hist n t kind ok Dn hs).isSome = true) : ∃ k, k ≤ 34 ∧ (∀ i, i ≤ k → D.b.near (nd A i)) ∧ Solved D.b A k T N := by
  have J := inv_next L hM hm I hD hk
  have l := L m hm
  have b0 := nd_bound A m
  have b1 := nd_bound A (m + 1)
  have b2 := add_bound b0 (A m)
  push_cast at b1
  have x0 : box (nd A m) = true := by rw [box_iff]; omega
  have x1 : box (nd A (m + 1)) = true := by rw [box_iff]; omega
  have x2 : box (nd A m + u (A m)) = true := by rw [box_iff]; omega
  have q2 : fw Dn p = cod (nd A m + u (A m)) := by rw [I.p, fw_spec hD x0]
  have c1 : clr occ (fw (Dn + 3) p) = true := by rw [J.p]; exact (occ_iff I x1).mpr l.free
  have c2 : (Nat.beq kind 0 || clr occ (fw Dn p)) = true := by
    rcases hk with ⟨k, e⟩ | hk
    · subst k; rfl
    · rw [Bool.or_eq_true]; right
      rw [q2]; exact (occ_iff I x2).mpr (l.line (by omega))
  have c3 : Nat.ble D.b.par.gl Dn = true := by
    rw [Nat.ble_eq]
    change (if D.b.last then (D.b.g + 599).toNat else 0) ≤ Dn
    cases hl : D.b.last with
    | true => have := l.low hl; rw [if_pos rfl]; omega
    | false => rw [if_neg (by simp)]; omega
  have c4 : gate D.b.par (fw (Nat.add Dn 3) p) = true := by
    have e : fw (Nat.add Dn 3) p = cod (nd A (m + 1)) := J.p
    rw [e]; exact gate_spec sm x1 l.open_
  unfold child at h
  simp only [force_eq] at h
  have c1 : clr occ (fw (Nat.add Dn 3) p) = true := c1
  rw [hok, c1, c2, c3, c4] at h
  simp only [Bool.and_self, cond_true] at h
  by_cases st : stay D.b.par (fw (Nat.add Dn 3) p) = true
  swap
  · rw [Bool.not_eq_true] at st
    rw [st] at h; simp at h
  rw [st, cond_true] at h
  have near' : ∀ i, i ≤ m + 1 → D.b.near (nd A i) := by
    intro i hi
    rcases Nat.lt_or_ge i (m + 1) with h | h
    · exact near i (by omega)
    · obtain rfl : i = m + 1 := by omega
      have e : fw (Nat.add Dn 3) p = cod (nd A (m + 1)) := J.p
      rw [e] at st; exact stay_spec x1 st
  cases hs with
  | nil => simp at h
  | cons h0 ht =>
    simp only at h
    by_cases hz : Nat.beq (Nat.mod h0 4096) 0 = true
    · rw [hz, cond_true] at h
      by_cases hl : leaf D (Nat.succ m) (Nat.add (Nat.mul hist 67108864) (Nat.add (fw (Nat.add Dn 3) p) (Nat.mul 16384 Dn)))
          (Nat.lor (Nat.lor occ (Nat.pow 2 (fw (Nat.add Dn 3) p))) (cond (Nat.beq kind 0) 0 (Nat.pow 2 (fw Dn p))))
          (cond (Nat.beq t 2) (cond (Nat.beq kind 0) (cond (Nat.beq n 3) 3 (Nat.succ n)) n) n) (cond (Nat.beq t 2) (cond (Nat.beq kind 0) 2 (cond (Nat.beq kind 1) 1 0)) t) (Nat.div h0 4096) = true
      · exact ⟨m + 1, by omega, near', leaf_sound h1 h2 L hM hm J C hl⟩
      · rw [Bool.not_eq_true] at hl
        rw [hl] at h; simp at h
    · rw [Bool.not_eq_true] at hz
      rw [hz, cond_false] at h
      exact hrec _ _ _ _ _ _ _ _ J near' h

theorem run_sound {D : Data} (h1 : checkPlans D = true) (h2 : checkSides D = true) (sm : D.b.small)
    (L : ∀ j, j < 34 → (∀ i, i ≤ j → D.b.near (nd A i)) → Legal D.b A j) {T N r : ℕ} (C : Class A r T N) : ∀ (fuel m p cu occ hist : ℕ) (pr : Bool) (n t : ℕ) (hs : List ℕ), m + fuel ≤ 34 → Inv D.b A m p cu occ hist pr n t → (∀ i, i ≤ m → D.b.near (nd A i)) →
      (run D D.b.par fuel m p cu occ hist pr n t hs).isSome = true → ∃ k, k ≤ 34 ∧ (∀ i, i ≤ k → D.b.near (nd A i)) ∧ Solved D.b A k T N := by
  intro fuel
  induction fuel with
  | zero => intro m p cu occ hist pr n t hs _ _ _ h; exact absurd h (by simp [run])
  | succ fuel ih =>
    intro m p cu occ hist pr n t hs hf I near h
    have L : ∀ j, j < m + 1 → Legal D.b A j := fun j hj => L j (by omega) (fun i hi => near i (by omega))
    change ((child D D.b.par (run D D.b.par fuel) m p occ hist n t 0 true cu hs).bind fun h1 => (child D D.b.par (run D D.b.par fuel) m p occ hist n t 1 (!pr) (Nat.succ cu) h1).bind fun h2 =>
      (child D D.b.par (run D D.b.par fuel) m p occ hist n t 2 true (Nat.pred cu) h2).bind fun h3 => child D D.b.par (run D D.b.par fuel) m p occ hist n t 2 true (Nat.pred (Nat.pred cu)) h3).isSome = true at h
    have rec' : ∀ p cu occ hist pr n t hs, Inv D.b A (m + 1) p cu occ hist pr n t → (∀ i, i ≤ m + 1 → D.b.near (nd A i)) → (run D D.b.par fuel (m + 1) p cu occ hist pr n t hs).isSome = true → ∃ k, k ≤ 34 ∧ (∀ i, i ≤ k → D.b.near (nd A i)) ∧ Solved D.b A k T N :=
      fun p cu occ hist pr n t hs J near' hh => ih (m + 1) p cu occ hist pr n t hs (by omega) J near' hh
    have ob := out_bound L m (by omega)
    have cu' := I.cu
    have l := L m (by omega)
    cases e0 : child D D.b.par (run D D.b.par fuel) m p occ hist n t 0 true cu hs with
    | none => rw [e0] at h; simp at h
    | some a0 =>
    rw [e0, Option.bind_some] at h
    cases e1 : child D D.b.par (run D D.b.par fuel) m p occ hist n t 1 (!pr) (Nat.succ cu) a0 with
    | none => rw [e1] at h; simp at h
    | some a1 =>
    rw [e1, Option.bind_some] at h
    cases e2 : child D D.b.par (run D D.b.par fuel) m p occ hist n t 2 true (Nat.pred cu) a1 with
    | none => rw [e2] at h; simp at h
    | some a2 =>
    rw [e2, Option.bind_some] at h
    rcases l.turn with e | e | e | e
    · exact child_sound h1 h2 sm L (by omega) (by omega) I near C (Dn := cu) (by omega) (Or.inl ⟨rfl, e⟩) rfl rec' (by rw [e0]; rfl)
    · refine child_sound h1 h2 sm L (by omega) (by omega) I near C (Dn := Nat.succ cu) (by change ((cu + 1 : ℕ) : ℤ) = _; push_cast; omega) (Or.inr (Or.inl ⟨rfl, e⟩)) ?_ rec' (by rw [e1]; rfl)
      cases pr with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨t1, t2⟩ := l.two e
        rcases I.pr rfl with ⟨m0, k1, k2⟩ | ⟨j, j1, j2⟩
        · rcases t1 m0 with h | h
          · exact h k1
          · rw [k2] at h; exact absurd h (by simp)
        · exact t2 j j1 j2
    · exact child_sound h1 h2 sm L (by omega) (by omega) I near C (Dn := Nat.pred cu) (by change ((cu - 1 : ℕ) : ℤ) = _; omega) (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)) rfl rec' (by rw [e2]; rfl)
    · exact child_sound h1 h2 sm L (by omega) (by omega) I near C (Dn := Nat.pred (Nat.pred cu)) (by change ((cu - 1 - 1 : ℕ) : ℤ) = _; omega) (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)) rfl rec' h

/-- **The tree of pictures of one beginning is complete, and (8.1) holds in every picture.**  `A` is any chain, read backwards from the front, with the properties `Legal` for its last 34 edges, as long as
its nodes are near (for `lg = 0` all nodes are near); `r` is the number of edges since its last corner. -/
theorem tree_sound {D : Data} (h1 : checkPlans D = true) (h2 : checkSides D = true) (h3 : checkTree D = true) (h4 : D.b.near (0, 0)) (A : ℕ → ℤ)
    (L : ∀ j, j < 34 → (∀ i, i ≤ j → D.b.near (nd A i)) → Legal D.b A j) {r T N : ℕ} (C : Class A r T N) :
    ∃ m, m ≤ 34 ∧ (∀ i, i ≤ m → D.b.near (nd A i)) ∧ Solved D.b A m T N := by
  unfold checkTree at h3
  rw [Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨sm, h3⟩ := h3
  simp only [forcePar_eq, force_eq] at h3
  have near : ∀ i, i ≤ 0 → D.b.near (nd A i) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    exact h4
  refine run_sound h1 h2 sm L C 34 0 _ _ _ _ _ _ _ _ (by omega) ?_ near h3
  refine ⟨by change 8256 = cod (0, 0); decide, by change ((600 : ℕ) : ℤ) = 0 + 600; norm_num, fun v => ?_, fun a ha => ?_, fun h => Or.inl ⟨rfl, by simpa using h⟩,
    Or.inl ⟨rfl, by decide, fun j hj => absurd hj (by omega)⟩⟩
  · rw [bits_spec]
    constructor
    · rintro ⟨q, q1, q2, q3⟩; exact ⟨q, q2, q3, Or.inl q1⟩
    · rintro ⟨q, q2, q3, q1 | ⟨j, j1, j2⟩ | ⟨j, j1, -⟩⟩
      · exact ⟨q, q1, q2, q3⟩
      · obtain rfl : j = 0 := by omega
        refine ⟨q, ?_, q2, q3⟩
        rw [j2]
        unfold Beg.known
        rw [List.mem_filter]
        refine ⟨List.mem_append_left _ ?_, decide_eq_true h4⟩
        have := mem_nodes D.b.path (0, 0) 0 (by omega)
        rwa [node_zero] at this
      · omega
  · obtain rfl : a = 0 := by omega
    change look 26 9838656 0 = cod (0, 0) + 16384 * ((0 : ℤ) + 600).toNat
    decide

end KagomeFront.Pic
