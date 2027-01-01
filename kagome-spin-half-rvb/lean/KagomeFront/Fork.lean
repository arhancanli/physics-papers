/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Grid

/-! # Two walks that separate

`Fork`: two self-avoiding walks, `v` (the path `Γ` = chain and old plan) and `w` (the chain up to `p y`, then a new plan), agree up to the node number
`y` the base `p 0` is not in front of any node.  `w` leaves `v` at `p y` to the left if
`v.D y < w.D y`, to the right if `w.D y < v.D y`.  The three theorems replace all "simple polygon" arguments:
`polygon`, `comes_from_its_side`, `ends_on_its_side`. -/

namespace KagomeFront

/-- `Θ i j` is the lifted angle of `p j - p i` -/
def IsLift {n : ℕ} (w : Walk n) (Θ : ℕ → ℕ → ℤ) : Prop :=
  (∀ i, i < n → Θ i (i + 1) = 2 * w.D i) ∧
  (∀ i j, i < j → j ≤ n → (Θ i j - dc (w.p i) (w.p j)) % 12 = 0) ∧
  (∀ i j, i < j → j + 1 ≤ n → -2 ≤ Θ i (j + 1) - Θ i j ∧ Θ i (j + 1) - Θ i j ≤ 2) ∧
  (∀ i j, i + 1 < j → j ≤ n → -2 ≤ Θ (i + 1) j - Θ i j ∧ Θ (i + 1) j - Θ i j ≤ 2)

theorem Walk.exists_lift {n : ℕ} (w : Walk n) : ∃ Θ, IsLift w Θ := w.lifted_angle

/-- seen from a base that is behind all nodes, all angles belong to one half turn -/
theorem base_sheet {n : ℕ} (w : Walk n) {Θ : ℕ → ℕ → ℤ} (h : IsLift w Θ) (g : ℤ)
    (low : ∀ i, i ≤ n → advance g (w.p 0) ≤ advance g (w.p i)) :
    ∀ j, 1 ≤ j → j ≤ n → (Θ 0 j - (2 * g - 4)) / 12 = (2 * w.D 0 - (2 * g - 4)) / 12 ∧ (Θ 0 j - (2 * g - 4)) % 12 ≤ 6 := by
  obtain ⟨h1, h2, h3, _⟩ := h
  have res : ∀ j, 1 ≤ j → j ≤ n → (Θ 0 j - (2 * g - 4)) % 12 ≤ 6 := by
    intro j hj hn
    have a1 := h2 0 j (by omega) hn
    have a2 := dc_half g (w.simple 0 j (by omega) hn) (low j hn)
    omega
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro hn; have := h1 0 (by omega); have := res 1 le_rfl hn; simp only [Nat.zero_add] at *; omega
  | succ j hj ih =>
    intro hn
    have a1 := ih (by omega)
    have a2 := res (j + 1) (by omega) hn
    have a3 := h3 0 j (by omega) hn
    omega

/-- an end that is in front of all nodes is seen from all of them within the same half turn -/
theorem end_sheet {n : ℕ} (w : Walk n) {Θ : ℕ → ℕ → ℤ} (h : IsLift w Θ) (g : ℤ)
    (low : ∀ i, i ≤ n → advance g (w.p 0) ≤ advance g (w.p i))
    (high : ∀ i, i ≤ n → advance g (w.p i) ≤ advance g (w.p n)) :
    ∀ i, i < n → (Θ i n - (2 * g - 4)) / 12 = (2 * w.D 0 - (2 * g - 4)) / 12 ∧ (Θ i n - (2 * g - 4)) % 12 ≤ 6 := by
  have b := base_sheet w h g low n
  obtain ⟨_, h2, _, h4⟩ := h
  intro i
  induction i with
  | zero => intro hn; exact b (by omega) le_rfl
  | succ i ih =>
    intro hn
    have a1 := ih (by omega)
    have a2 := h2 (i + 1) n hn le_rfl
    have a3 := dc_half g (w.simple (i + 1) n hn le_rfl) (high (i + 1) (by omega))
    have a4 := h4 i n hn le_rfl
    omega

structure Fork (g : ℤ) (n₁ n₂ y : ℕ) where
  /-- the path `Γ`: chain and old plan -/
  v : Walk n₁
  /-- chain up to the node number `y`, then the new plan -/
  w : Walk n₂
  pos : 1 ≤ y
  lt_v : y < n₁
  lt_w : y < n₂
  same_p : ∀ i, i ≤ y → w.p i = v.p i
  same_D : ∀ i, i < y → w.D i = v.D i
  base_v : ∀ i, i ≤ n₁ → advance g (v.p 0) ≤ advance g (v.p i)
  base_w : ∀ i, i ≤ n₂ → advance g (w.p 0) ≤ advance g (w.p i)

namespace Fork

variable {g : ℤ} {n₁ n₂ y : ℕ} (f : Fork g n₁ n₂ y) {Θ₁ Θ₂ : ℕ → ℕ → ℤ}

/-- the sign of the side: `6` on the left, `-6` on the right -/
def Side (s : ℤ) : Prop := (s = 6 ∧ f.v.D y < f.w.D y) ∨ (s = -6 ∧ f.w.D y < f.v.D y)

/-- no node of either walk is in front of the end of `v` (which lies on the target line) -/
def Target : Prop :=
  (∀ i, i ≤ n₁ → advance g (f.v.p i) ≤ advance g (f.v.p n₁)) ∧ (∀ i, i ≤ n₂ → advance g (f.w.p i) ≤ advance g (f.v.p n₁))

theorem D_zero : f.w.D 0 = f.v.D 0 := f.same_D 0 f.pos

/-- a common later node is seen from `p y` under the same lifted angle along both walks -/
theorem same_view (h₁ : IsLift f.v Θ₁) (h₂ : IsLift f.w Θ₂) {a b : ℕ} (ha : y < a) (ha' : a ≤ n₁) (hb : y < b) (hb' : b ≤ n₂)
    (meet : f.w.p b = f.v.p a) : Θ₂ y b = Θ₁ y a := by
  have b1 := base_sheet f.v h₁ g f.base_v a (by omega) ha'
  have b2 := base_sheet f.w h₂ g f.base_w b (by omega) hb'
  rw [f.D_zero] at b2
  have m : ∀ k, k ≤ y → (Θ₂ k b - Θ₁ k a) % 12 = 0 := by
    intro k hk
    have a1 := h₁.2.1 k a (by omega) ha'
    have a2 := h₂.2.1 k b (by omega) hb'
    rw [f.same_p k hk, meet] at a2
    omega
  have m0 := m 0 (by omega)
  have r := near (fun k => Θ₂ k b) (fun k => Θ₁ k a) (a := 0) (b := y) (m := 0)
    (fun k _ hk => h₂.2.2.2 k b (by omega) hb') (fun k _ hk => h₁.2.2.2 k a (by omega) ha')
    (fun k _ hk => by have := m k hk; omega) le_rfl (by omega) (by omega) y (by omega) le_rfl
  have my := m y le_rfl
  omega

/-- the lifted angles of `w.p j - v.p i` behind the node `p y` -/
theorem core (h₁ : IsLift f.v Θ₁) (h₂ : IsLift f.w Θ₂) {m B : ℕ} (hm : y + 1 ≤ m) (hm' : m ≤ n₁) (hB : y + 1 ≤ B) (hB' : B ≤ n₂)
    (apart : ∀ i j, y ≤ i → i ≤ m → y + 1 ≤ j → j ≤ B → f.v.p i ≠ f.w.p j) {s : ℤ} (hs : f.Side s) :
    ∃ Φ : ℕ → ℕ → ℤ,
      (∀ i j, y ≤ i → i ≤ m → y + 1 ≤ j → j ≤ B → (Φ i j - dc (f.v.p i) (f.w.p j)) % 12 = 0) ∧
      (∀ i j, y ≤ i → i ≤ m → y + 1 ≤ j → j + 1 ≤ B → -2 ≤ Φ i (j + 1) - Φ i j ∧ Φ i (j + 1) - Φ i j ≤ 2) ∧
      (∀ i j, y ≤ i → i + 1 ≤ m → y + 1 ≤ j → j ≤ B → -2 ≤ Φ (i + 1) j - Φ i j ∧ Φ (i + 1) j - Φ i j ≤ 2) ∧
      (∀ j, y + 1 ≤ j → j ≤ B → Φ y j = Θ₂ y j) ∧
      (∀ i, y + 1 ≤ i → i ≤ m → -2 ≤ Φ i (y + 1) - (Θ₁ y i + s) ∧ Φ i (y + 1) - (Θ₁ y i + s) ≤ 2) := by
  have e2 := h₂.1 y f.lt_w
  have e1 := h₁.1 y f.lt_v
  obtain ⟨Φ, k0, k1, k2, k3⟩ := lift_grid (fun i j => dc (f.v.p i) (f.w.p j)) y m (y + 1) B
    (fun i j a1 a2 a3 a4 => dc_right (apart i j a1 a2 a3 (by omega)) (apart i (j + 1) a1 a2 (by omega) a4) (f.w.step j (by omega)))
    (fun i j a1 a2 a3 a4 => dc_left (apart i j a1 (by omega) a3 a4) (apart (i + 1) j (by omega) a2 a3 a4) (f.v.step i (by omega)))
    (2 * f.w.D y) (by have := h₂.2.1 y (y + 1) (by omega) (by omega); rw [f.same_p y le_rfl] at this; omega)
    (by omega) hB
  refine ⟨Φ, k1, k2, k3, ?_, ?_⟩
  · intro j hj hjB
    have md : ∀ k, y + 1 ≤ k → k ≤ B → (Φ y k - Θ₂ y k) % 12 = 0 := by
      intro k a1 a2
      have b1 := k1 y k le_rfl (by omega) a1 a2
      have b2 := h₂.2.1 y k (by omega) (by omega)
      rw [f.same_p y le_rfl] at b2
      omega
    have r := near (fun k => Φ y k) (fun k => Θ₂ y k) (a := y + 1) (b := B) (m := y + 1)
      (fun k a1 a2 => k2 y k le_rfl (by omega) a1 a2) (fun k a1 a2 => h₂.2.2.1 y k (by omega) (by omega))
      (fun k a1 a2 => by have := md k a1 a2; omega) le_rfl hB (by omega) j hj hjB
    have := md j hj hjB
    omega
  · have start := k3 y (y + 1) le_rfl hm le_rfl hB
    have t1 := f.v.turn (y - 1) (by have := f.pos; have := f.lt_v; omega)
    have t2 := f.w.turn (y - 1) (by have := f.pos; have := f.lt_w; omega)
    have ey : y - 1 + 1 = y := by have := f.pos; omega
    rw [ey] at t1 t2
    rw [f.same_D (y - 1) (by have := f.pos; omega)] at t2
    have md : ∀ k, y + 1 ≤ k → k ≤ m → (Φ k (y + 1) - (Θ₁ y k + s) + 2) % 12 ≤ 4 := by
      intro k a1 a2
      have ne1 := f.v.simple y k (by omega) (by omega)
      have b1 := k1 k (y + 1) (by omega) a2 le_rfl hB
      have b2 := h₁.2.1 y k (by omega) (by omega)
      have b3 := dc_neg ne1
      have b4 := dc_right ne1.symm (apart k (y + 1) (by omega) a2 le_rfl hB)
        (by rw [f.w.step y f.lt_w, f.same_p y le_rfl] : f.w.p (y + 1) = f.v.p y + u (f.w.D y))
      rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have md1 := md (y + 1) le_rfl hm
    exact near (fun k => Φ k (y + 1)) (fun k => Θ₁ y k + s) (a := y + 1) (b := m) (m := y + 1)
      (fun k a1 a2 => k3 k (y + 1) (by omega) a2 le_rfl hB)
      (fun k a1 a2 => by have := h₁.2.2.1 y k (by omega) (by omega); omega)
      md le_rfl hm (by rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)

/-- the angle at which the common node `B` is left backwards along `w`, seen in the grid -/
theorem at_meeting (h₁ : IsLift f.v Θ₁) (h₂ : IsLift f.w Θ₂) {a b m : ℕ} (ha : y ≤ a) (hm : a + 1 ≤ m) (hm' : m ≤ n₁)
    (hb : y + 1 ≤ b) (hb' : b + 1 ≤ n₂) (meet : f.w.p (b + 1) = f.v.p (a + 1))
    (apart : ∀ i j, y ≤ i → i ≤ m → y + 1 ≤ j → j ≤ b → f.v.p i ≠ f.w.p j) {s : ℤ} (hs : f.Side s) {Φ : ℕ → ℕ → ℤ}
    (k1 : ∀ i j, y ≤ i → i ≤ m → y + 1 ≤ j → j ≤ b → (Φ i j - dc (f.v.p i) (f.w.p j)) % 12 = 0)
    (k2 : ∀ i j, y ≤ i → i ≤ m → y + 1 ≤ j → j + 1 ≤ b → -2 ≤ Φ i (j + 1) - Φ i j ∧ Φ i (j + 1) - Φ i j ≤ 2)
    (k5 : ∀ i, y + 1 ≤ i → i ≤ m → -2 ≤ Φ i (y + 1) - (Θ₁ y i + s) ∧ Φ i (y + 1) - (Θ₁ y i + s) ≤ 2) :
    Φ (a + 1) b = 2 * f.w.D b + s := by
  have vw := f.same_view h₁ h₂ (by omega : y < a + 1) (by omega) (by omega : y < b + 1) hb' meet
  have md : ∀ k, y + 1 ≤ k → k ≤ b → (Φ (a + 1) k - (Θ₂ k (b + 1) + s)) % 12 = 0 := by
    intro k a1 a2
    have b1 := k1 (a + 1) k (by omega) hm a1 a2
    have b2 := h₂.2.1 k (b + 1) (by omega) hb'
    have b3 := dc_neg (f.w.simple k (b + 1) (by omega) hb')
    rw [meet] at b2 b3
    rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have s1 := k5 (a + 1) (by omega) hm
  have s2 := h₂.2.2.2 y (b + 1) (by omega) hb'
  have s3 := md (y + 1) le_rfl hb
  have r := near (fun k => Φ (a + 1) k) (fun k => Θ₂ k (b + 1) + s) (a := y + 1) (b := b) (m := y + 1)
    (fun k a1 a2 => k2 (a + 1) k (by omega) hm a1 a2)
    (fun k a1 a2 => by have := h₂.2.2.2 k (b + 1) (by omega) hb'; omega)
    (fun k a1 a2 => by have := md k a1 a2; omega) le_rfl hb (by omega) b hb le_rfl
  have e := h₂.1 b (by omega)
  have := md b hb le_rfl
  omega

/-- **First meeting.**  If the two walks separate at `p y` and meet next at `w.p (b+1) = v.p (a+1)`, the order of their directions there
is the reverse of the order at `p y`, and the directions, counted with winding, differ by `1, ..., 5`. -/
theorem polygon {a b : ℕ} (ha : y ≤ a) (ha' : a + 1 ≤ n₁) (hb : y + 1 ≤ b) (hb' : b + 1 ≤ n₂)
    (meet : f.w.p (b + 1) = f.v.p (a + 1))
    (apart : ∀ i j, y ≤ i → i ≤ a + 1 → y + 1 ≤ j → j ≤ b → f.v.p i ≠ f.w.p j) :
    (f.v.D y < f.w.D y → 1 ≤ f.v.D a - f.w.D b ∧ f.v.D a - f.w.D b ≤ 5) ∧
    (f.w.D y < f.v.D y → 1 ≤ f.w.D b - f.v.D a ∧ f.w.D b - f.v.D a ≤ 5) := by
  obtain ⟨Θ₁, h₁⟩ := f.v.exists_lift
  obtain ⟨Θ₂, h₂⟩ := f.w.exists_lift
  have key : ∀ s, f.Side s → -4 ≤ 2 * f.v.D a - (2 * f.w.D b + s) ∧ 2 * f.v.D a - (2 * f.w.D b + s) ≤ 4 := by
    intro s hs
    obtain ⟨Φ, k1, k2, k3, k4, k5⟩ := f.core h₁ h₂ (by omega : y + 1 ≤ a + 1) ha' hb (by omega) apart hs
    have r1 := f.at_meeting h₁ h₂ ha le_rfl ha' hb hb' meet apart hs k1 k2 k5
    have vw := f.same_view h₁ h₂ (by omega : y < a + 1) ha' (by omega : y < b + 1) hb' meet
    have s1 := k4 b hb le_rfl
    have s2 := h₂.2.2.1 y b (by omega) hb'
    have r2 := near (fun k => Φ k b) (fun k => Θ₁ k (a + 1)) (a := y) (b := a) (m := y)
      (fun k a1 a2 => k3 k b a1 (by omega) hb le_rfl) (fun k a1 a2 => h₁.2.2.2 k (a + 1) (by omega) ha')
      (fun k a1 a2 => by
        have b1 := k1 k b a1 (by omega) hb le_rfl
        have b2 := h₁.2.1 k (a + 1) (by omega) ha'
        have b3 := dc_right (apart k b a1 (by omega) hb le_rfl) (f.v.simple k (a + 1) (by omega) ha')
          (by rw [← meet, f.w.step b (by omega)] : f.v.p (a + 1) = f.w.p b + u (f.w.D b))
        omega) le_rfl ha (by omega) a ha le_rfl
    have e := h₁.1 a (by omega)
    have s3 := k3 a b ha le_rfl hb le_rfl
    omega
  constructor
  · intro h
    have := key 6 (Or.inl ⟨rfl, h⟩)
    omega
  · intro h
    have := key (-6) (Or.inr ⟨rfl, h⟩)
    omega

/-- **The side of the arrival.**  If moreover the piece of `w` between `p y` and the meeting has no node on `v` at all, `w` comes from the side to which it had left: its
direction differs by at most two units from the direction in which `v` goes on. -/
theorem comes_from_its_side (T : f.Target) {a b : ℕ} (ha : y ≤ a) (ha' : a + 1 < n₁) (hb : y + 1 ≤ b) (hb' : b + 1 ≤ n₂)
    (meet : f.w.p (b + 1) = f.v.p (a + 1))
    (apart : ∀ i j, y ≤ i → i ≤ n₁ → y + 1 ≤ j → j ≤ b → f.v.p i ≠ f.w.p j) (hne : f.v.D y ≠ f.w.D y) :
    -2 ≤ f.v.D (a + 1) - f.w.D b ∧ f.v.D (a + 1) - f.w.D b ≤ 2 := by
  obtain ⟨Θ₁, h₁⟩ := f.v.exists_lift
  obtain ⟨Θ₂, h₂⟩ := f.w.exists_lift
  obtain ⟨s, hs⟩ : ∃ s, f.Side s := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨6, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨-6, Or.inr ⟨rfl, h⟩⟩
  obtain ⟨Φ, k1, k2, k3, k4, k5⟩ := f.core h₁ h₂ (by omega : y + 1 ≤ n₁) le_rfl hb (by omega) apart hs
  have r1 := f.at_meeting h₁ h₂ ha (by omega) le_rfl hb hb' meet apart hs k1 k2 k5
  have back : ∀ j, y + 1 ≤ j → j ≤ b → (Φ n₁ j - (2 * g - 4) - 6) % 12 ≤ 6 := by
    intro j a1 a2
    have ne1 := apart n₁ j (by omega) le_rfl a1 a2
    have b1 := k1 n₁ j (by omega) le_rfl a1 a2
    have b2 := dc_neg ne1.symm
    have b3 := dc_half g ne1.symm (T.2 j (by omega))
    omega
  have flo : ∀ j, y + 1 ≤ j → j ≤ b → (Φ n₁ j - (2 * g - 4) - 6) / 12 = (Φ n₁ (y + 1) - (2 * g - 4) - 6) / 12 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; rfl
    | succ j hj ih =>
      intro h
      have := ih (by omega)
      have := back j hj (by omega)
      have := back (j + 1) (by omega) h
      have := k2 n₁ j (by omega) le_rfl hj h
      omega
  have e1 := end_sheet f.v h₁ g f.base_v T.1 y f.lt_v
  have e2 := end_sheet f.v h₁ g f.base_v T.1 (a + 1) ha'
  have md : ∀ k, a + 1 + 1 ≤ k → k ≤ n₁ → (Φ k b - (Θ₁ (a + 1) k + s) + 2) % 12 ≤ 4 := by
    intro k a1 a2
    have ne1 := f.v.simple (a + 1) k (by omega) a2
    have b1 := k1 k b (by omega) a2 hb le_rfl
    have b2 := h₁.2.1 (a + 1) k (by omega) a2
    have b3 := dc_neg ne1
    have b4 := dc_right (apart k b (by omega) a2 hb le_rfl) ne1.symm
      (by rw [← meet, f.w.step b (by omega)] : f.v.p (a + 1) = f.w.p b + u (f.w.D b))
    rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have r2 := near (fun k => Φ k b) (fun k => Θ₁ (a + 1) k + s) (a := a + 1 + 1) (b := n₁) (m := n₁)
    (fun k a1 a2 => k3 k b (by omega) a2 hb le_rfl)
    (fun k a1 a2 => by have := h₁.2.2.1 (a + 1) k (by omega) a2; omega) md (by omega) le_rfl
    (by
      have b1 := md n₁ (by omega) le_rfl
      have b2 := flo b hb le_rfl
      have b3 := back b hb le_rfl
      have b4 := back (y + 1) le_rfl hb
      have b5 := k5 n₁ (by omega) le_rfl
      rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) (a + 1 + 1) le_rfl (by omega)
  have e := h₁.1 (a + 1) ha'
  have s3 := k3 (a + 1) b (by omega) (by omega) hb le_rfl
  omega

theorem side_of_class (g x y : ℤ) (h : ¬(x = 0 ∧ y = 0)) :
    ((cls x y - (2 * g + 2)) % 12 = 0 → 0 < adv (g + 2) x y) ∧ ((cls x y - (2 * g - 4)) % 12 = 0 → adv (g + 2) x y < 0) := by
  unfold adv
  split_ifs <;> rcases cls_cases x y h with k | k | k | k | k | k | k | k | k | k | k | k <;> omega

/-- **No further meeting.**  Then `w` ends on the target line strictly on the side to which it had left (`advance (g+2)` measures how far a point is
to the left of a line of direction `g`). -/
theorem ends_on_its_side (T : f.Target) (hT : advance g (f.w.p n₂) = advance g (f.v.p n₁))
    (apart : ∀ i j, y ≤ i → i ≤ n₁ → y + 1 ≤ j → j ≤ n₂ → f.v.p i ≠ f.w.p j) :
    (f.v.D y < f.w.D y → advance (g + 2) (f.v.p n₁) < advance (g + 2) (f.w.p n₂)) ∧
    (f.w.D y < f.v.D y → advance (g + 2) (f.w.p n₂) < advance (g + 2) (f.v.p n₁)) := by
  obtain ⟨Θ₁, h₁⟩ := f.v.exists_lift
  obtain ⟨Θ₂, h₂⟩ := f.w.exists_lift
  have lv := f.lt_v
  have lw := f.lt_w
  have key : ∀ s, f.Side s → (dc (f.v.p n₁) (f.w.p n₂) - (2 * g - 4) - (s + 6) / 2) % 12 = 0 := by
    intro s hs
    obtain ⟨Φ, k1, k2, k3, k4, k5⟩ := f.core h₁ h₂ (by omega : y + 1 ≤ n₁) le_rfl (by omega : y + 1 ≤ n₂) le_rfl apart hs
    have back : ∀ j, y + 1 ≤ j → j ≤ n₂ → (Φ n₁ j - (2 * g - 4) - 6) % 12 ≤ 6 := by
      intro j a1 a2
      have ne1 := apart n₁ j (by omega) le_rfl a1 a2
      have b1 := k1 n₁ j (by omega) le_rfl a1 a2
      have b2 := dc_neg ne1.symm
      have b3 := dc_half g ne1.symm (T.2 j (by omega))
      omega
    have flo : ∀ j, y + 1 ≤ j → j ≤ n₂ → (Φ n₁ j - (2 * g - 4) - 6) / 12 = (Φ n₁ (y + 1) - (2 * g - 4) - 6) / 12 := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => intro _; rfl
      | succ j hj ih =>
        intro h
        have := ih (by omega)
        have := back j hj (by omega)
        have := back (j + 1) (by omega) h
        have := k2 n₁ j (by omega) le_rfl hj h
        omega
    have forw : ∀ i, y ≤ i → i ≤ n₁ → (Φ i n₂ - (2 * g - 4)) % 12 ≤ 6 := by
      intro i a1 a2
      have b1 := k1 i n₂ a1 a2 (by omega) le_rfl
      have b3 := dc_half g (apart i n₂ a1 a2 (by omega) le_rfl) (by rw [hT]; exact T.1 i a2)
      omega
    have flo' : ∀ i, y ≤ i → i ≤ n₁ → (Φ i n₂ - (2 * g - 4)) / 12 = (Φ y n₂ - (2 * g - 4)) / 12 := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => intro _; rfl
      | succ i hi ih =>
        intro h
        have := ih (by omega)
        have := forw i hi (by omega)
        have := forw (i + 1) (by omega) h
        have := k3 i n₂ hi h (by omega) le_rfl
        omega
    have e1 := end_sheet f.v h₁ g f.base_v T.1 y f.lt_v
    have e2 := end_sheet f.w h₂ g f.base_w (fun i h => by rw [hT]; exact T.2 i h) y f.lt_w
    rw [f.D_zero] at e2
    have b1 := flo n₂ (by omega) le_rfl
    have b2 := flo' n₁ (by omega) le_rfl
    have b3 := back n₂ (by omega) le_rfl
    have b4 := forw n₁ (by omega) le_rfl
    have b5 := back (y + 1) le_rfl (by omega)
    have b6 := k5 n₁ (by omega) le_rfl
    have b7 := k4 n₂ (by omega) le_rfl
    have b8 := k1 n₁ n₂ (by omega) le_rfl (by omega) le_rfl
    rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have ne1 := apart n₁ n₂ (by omega) le_rfl (by omega) le_rfl
  have sc := side_of_class g _ _ (diff_ne ne1)
  rw [adv_sub] at sc
  unfold advance
  constructor
  · intro h
    have k := key 6 (Or.inl ⟨rfl, h⟩)
    unfold dc at k
    have := sc.1 (by omega)
    omega
  · intro h
    have k := key (-6) (Or.inr ⟨rfl, h⟩)
    unfold dc at k
    have := sc.2 (by omega)
    omega

end Fork

end KagomeFront
