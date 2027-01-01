/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.ReducePath
import KagomeFront.PictureLong

/-! # A long ray: what the chain can meet

The plan has the rays `r`, then a ray of `L` edges of direction `e = -r.length` that is long, then the rays `t`.  Coordinates as in Lemma 8.3: `cX`, `cS = cX + cY`, `cY`, seen from the first node of the
long ray.  `known_down`, `known_up`: near the front the nodes and tips of the plan are the same for the length in the test and for the true length. -/

namespace KagomeFront.Pic

def er (r : List ℕ) : ℤ := -(r.length : ℤ)
def orgR (r : List ℕ) : ℤ × ℤ := lastNode (0, 0) (dirs 0 r)
def cX (r : List ℕ) (q : ℤ × ℤ) : ℤ := advance (er r) q - advance (er r) (orgR r)
def cS (r : List ℕ) (q : ℤ × ℤ) : ℤ := advance (er r + 1) q - advance (er r + 1) (orgR r)
def cY (r : List ℕ) (q : ℤ × ℤ) : ℤ := advance (er r + 2) q - advance (er r + 2) (orgR r)

/-- the beginning in the test: the ray behind `r` is long -/
abbrev LongB (last : Bool) (r : List ℕ) (L : ℕ) (t : List ℕ) : Beg := ⟨last, r ++ L :: t, r.length + 1⟩
/-- the same with true lengths -/
abbrev TrueB (last : Bool) (r : List ℕ) (L : ℕ) (t : List ℕ) : Beg := ⟨last, r ++ L :: t, 0⟩

section
variable (last : Bool) (r : List ℕ) (L : ℕ) (t : List ℕ)

theorem way_long : (LongB last r L t).way = er r := by unfold Beg.way er; push_cast; ring
theorem org_long : (LongB last r L t).org = orgR r := by unfold Beg.org orgR; simp
theorem len_long : (LongB last r L t).len = L := by unfold Beg.len; simp
theorem cx_long (q : ℤ × ℤ) : (LongB last r L t).cx q = cX r q := by unfold Beg.cx cX; rw [way_long, org_long]
theorem cs_long (q : ℤ × ℤ) : (LongB last r L t).cs q = cS r q := by unfold Beg.cs cS; rw [way_long, org_long]
theorem cy_long (q : ℤ × ℤ) : (LongB last r L t).cy q = cY r q := by unfold Beg.cy cY; rw [way_long, org_long]
theorem near_long (q : ℤ × ℤ) : (LongB last r L t).near q ↔ cX r q < L ∧ cS r q < L := by
  unfold Beg.near; rw [cx_long, cs_long, len_long]
  exact ⟨fun h => h.resolve_left (by simp), Or.inr⟩
end

theorem advU (g : ℤ) (P : ℤ × ℤ) (d : ℤ) : advance g (P + u d) = advance g P + adv g (ux d) (uy d) := advance_add g P (u d)

theorem adv_mod {g g' : ℤ} (h : g % 6 = g' % 6) {x y : ℤ} : adv g x y = adv g' x y := by unfold adv; rw [h]
theorem ux_mod {d d' : ℤ} (h : d % 6 = d' % 6) : ux d = ux d' := by unfold ux; rw [h]
theorem uy_mod {d d' : ℤ} (h : d % 6 = d' % 6) : uy d = uy d' := by unfold uy; rw [h]

theorem uvals (e : ℤ) : adv e (ux e) (uy e) = 1 ∧ adv e (ux (e - 1)) (uy (e - 1)) = 1 ∧ adv e (ux (e - 2)) (uy (e - 2)) = 0 ∧ adv (e + 1) (ux e) (uy e) = 1 ∧
    adv (e + 1) (ux (e - 1)) (uy (e - 1)) = 0 ∧ adv (e + 2) (ux e) (uy e) = 0 ∧ adv (e + 2) (ux (e - 1)) (uy (e - 1)) = -1 ∧ adv (e + 2) (ux (e - 2)) (uy (e - 2)) = -1 := by
  obtain ⟨k, c, h, rfl⟩ : ∃ k c : ℤ, (c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5) ∧ e = 6 * k + c := ⟨e / 6, e % 6, by omega, by omega⟩
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · have a0 : ∀ x y, adv (6 * k + 0) x y = adv 0 x y := fun x y => adv_mod (by omega)
    have a1 : ∀ x y, adv (6 * k + 0 + 1) x y = adv 1 x y := fun x y => adv_mod (by omega)
    have a2 : ∀ x y, adv (6 * k + 0 + 2) x y = adv 2 x y := fun x y => adv_mod (by omega)
    rw [a0, a0, a0, a1, a1, a2, a2, a2, ux_mod (d := 6 * k + 0) (d' := 0) (by omega), uy_mod (d := 6 * k + 0) (d' := 0) (by omega), ux_mod (d := 6 * k + 0 - 1) (d' := 5) (by omega),
      uy_mod (d := 6 * k + 0 - 1) (d' := 5) (by omega), ux_mod (d := 6 * k + 0 - 2) (d' := 4) (by omega), uy_mod (d := 6 * k + 0 - 2) (d' := 4) (by omega)]
    decide
  · have a0 : ∀ x y, adv (6 * k + 1) x y = adv 1 x y := fun x y => adv_mod (by omega)
    have a1 : ∀ x y, adv (6 * k + 1 + 1) x y = adv 2 x y := fun x y => adv_mod (by omega)
    have a2 : ∀ x y, adv (6 * k + 1 + 2) x y = adv 3 x y := fun x y => adv_mod (by omega)
    rw [a0, a0, a0, a1, a1, a2, a2, a2, ux_mod (d := 6 * k + 1) (d' := 1) (by omega), uy_mod (d := 6 * k + 1) (d' := 1) (by omega), ux_mod (d := 6 * k + 1 - 1) (d' := 0) (by omega),
      uy_mod (d := 6 * k + 1 - 1) (d' := 0) (by omega), ux_mod (d := 6 * k + 1 - 2) (d' := 5) (by omega), uy_mod (d := 6 * k + 1 - 2) (d' := 5) (by omega)]
    decide
  · have a0 : ∀ x y, adv (6 * k + 2) x y = adv 2 x y := fun x y => adv_mod (by omega)
    have a1 : ∀ x y, adv (6 * k + 2 + 1) x y = adv 3 x y := fun x y => adv_mod (by omega)
    have a2 : ∀ x y, adv (6 * k + 2 + 2) x y = adv 4 x y := fun x y => adv_mod (by omega)
    rw [a0, a0, a0, a1, a1, a2, a2, a2, ux_mod (d := 6 * k + 2) (d' := 2) (by omega), uy_mod (d := 6 * k + 2) (d' := 2) (by omega), ux_mod (d := 6 * k + 2 - 1) (d' := 1) (by omega),
      uy_mod (d := 6 * k + 2 - 1) (d' := 1) (by omega), ux_mod (d := 6 * k + 2 - 2) (d' := 0) (by omega), uy_mod (d := 6 * k + 2 - 2) (d' := 0) (by omega)]
    decide
  · have a0 : ∀ x y, adv (6 * k + 3) x y = adv 3 x y := fun x y => adv_mod (by omega)
    have a1 : ∀ x y, adv (6 * k + 3 + 1) x y = adv 4 x y := fun x y => adv_mod (by omega)
    have a2 : ∀ x y, adv (6 * k + 3 + 2) x y = adv 5 x y := fun x y => adv_mod (by omega)
    rw [a0, a0, a0, a1, a1, a2, a2, a2, ux_mod (d := 6 * k + 3) (d' := 3) (by omega), uy_mod (d := 6 * k + 3) (d' := 3) (by omega), ux_mod (d := 6 * k + 3 - 1) (d' := 2) (by omega),
      uy_mod (d := 6 * k + 3 - 1) (d' := 2) (by omega), ux_mod (d := 6 * k + 3 - 2) (d' := 1) (by omega), uy_mod (d := 6 * k + 3 - 2) (d' := 1) (by omega)]
    decide
  · have a0 : ∀ x y, adv (6 * k + 4) x y = adv 4 x y := fun x y => adv_mod (by omega)
    have a1 : ∀ x y, adv (6 * k + 4 + 1) x y = adv 5 x y := fun x y => adv_mod (by omega)
    have a2 : ∀ x y, adv (6 * k + 4 + 2) x y = adv 0 x y := fun x y => adv_mod (by omega)
    rw [a0, a0, a0, a1, a1, a2, a2, a2, ux_mod (d := 6 * k + 4) (d' := 4) (by omega), uy_mod (d := 6 * k + 4) (d' := 4) (by omega), ux_mod (d := 6 * k + 4 - 1) (d' := 3) (by omega),
      uy_mod (d := 6 * k + 4 - 1) (d' := 3) (by omega), ux_mod (d := 6 * k + 4 - 2) (d' := 2) (by omega), uy_mod (d := 6 * k + 4 - 2) (d' := 2) (by omega)]
    decide
  · have a0 : ∀ x y, adv (6 * k + 5) x y = adv 5 x y := fun x y => adv_mod (by omega)
    have a1 : ∀ x y, adv (6 * k + 5 + 1) x y = adv 0 x y := fun x y => adv_mod (by omega)
    have a2 : ∀ x y, adv (6 * k + 5 + 2) x y = adv 1 x y := fun x y => adv_mod (by omega)
    rw [a0, a0, a0, a1, a1, a2, a2, a2, ux_mod (d := 6 * k + 5) (d' := 5) (by omega), uy_mod (d := 6 * k + 5) (d' := 5) (by omega), ux_mod (d := 6 * k + 5 - 1) (d' := 4) (by omega),
      uy_mod (d := 6 * k + 5 - 1) (d' := 4) (by omega), ux_mod (d := 6 * k + 5 - 2) (d' := 3) (by omega), uy_mod (d := 6 * k + 5 - 2) (d' := 3) (by omega)]
    decide

/-- two of the coordinates fix the node -/
theorem point_eq {e : ℤ} {p q : ℤ × ℤ} (h1 : advance e p = advance e q) (h2 : advance (e + 2) p = advance (e + 2) q) : p = q := by
  unfold advance adv at h1 h2
  apply Prod.ext <;> split_ifs at h1 h2 <;> omega

/-- the ray behind `r`, and what follows it -/
structure Tail (r : List ℕ) (W : List ℤ) : Prop where
  dir : ∀ j, j < W.length → W.getD j 0 = er r ∨ W.getD j 0 = er r - 1 ∨ W.getD j 0 = er r - 2

theorem path_long (last : Bool) (r : List ℕ) (L : ℕ) (t : List ℕ) (lg : ℕ) : Beg.path ⟨last, r ++ L :: t, lg⟩ =
    dirs 0 r ++ (List.replicate L (er r) ++ (dirs (er r - 1) t ++ if last then List.replicate 25 (er r - t.length) else List.replicate 2 (er r - t.length - 1))) := by
  have g : Beg.g ⟨last, r ++ L :: t, lg⟩ = er r - t.length := by unfold Beg.g er; rw [List.length_append, List.length_cons]; push_cast; ring
  unfold Beg.path
  rw [g, dirs_append, dirs, zero_sub]
  simp only [List.append_assoc]
  rfl

theorem tail_long (last : Bool) (r : List ℕ) {t : List ℕ} (ht : t.length ≤ 1) : Tail r (dirs (er r - 1) t ++ if last then List.replicate 25 (er r - t.length) else List.replicate 2 (er r - t.length - 1)) := by
  refine ⟨fun j hj => ?_⟩
  match t, ht with
  | [], _ =>
    cases last with
    | true => left; simp only [dirs, List.nil_append, if_true, List.length_replicate] at hj ⊢; rw [getD_replicate' _ hj]; simp
    | false => right; left; simp only [dirs, List.nil_append, Bool.false_eq_true, if_false, List.length_replicate] at hj ⊢; rw [getD_replicate' _ hj]; simp
  | [M], _ =>
    simp only [dirs, List.append_nil, List.length_append, List.length_replicate] at hj ⊢
    rcases Nat.lt_or_ge j M with h | h
    · right; left; rw [getD_left _ _ (by simpa using h), getD_replicate' _ h]
    · obtain ⟨s, rfl⟩ : ∃ s, j = (List.replicate M (er r - 1)).length + s := ⟨j - M, by simp; omega⟩
      rw [getD_right]
      cases last with
      | true => right; left; simp only [if_true, List.length_replicate] at hj ⊢; rw [getD_replicate' _ (by omega)]; simp
      | false => right; right; simp only [Bool.false_eq_true, if_false, List.length_replicate] at hj ⊢; rw [getD_replicate' _ (by omega)]; simp; ring

section
variable {r : List ℕ} {L : ℕ} {W : List ℤ}

theorem on_ray {k : ℕ} (hk : k ≤ L) : node (0, 0) (dirs 0 r ++ (List.replicate L (er r) ++ W)) ((dirs 0 r).length + k) = orgR r + ku k (er r) := by
  rw [node_append_right, node_append_left _ _ _ _ (by simpa using hk), node_replicate _ _ _ _ hk]
  unfold orgR; rw [lastNode_eq]

theorem dir_ray {k : ℕ} (hk : k < L) : (dirs 0 r ++ (List.replicate L (er r) ++ W)).getD ((dirs 0 r).length + k) 0 = er r := by
  rw [getD_right, getD_left _ _ (by simpa using hk), getD_replicate' _ hk]

theorem dir_tail (j : ℕ) : (dirs 0 r ++ (List.replicate L (er r) ++ W)).getD ((dirs 0 r).length + (L + j)) 0 = W.getD j 0 := by
  have := getD_right (List.replicate L (er r)) W j
  rw [List.length_replicate] at this
  rw [getD_right, this]

theorem coords (k : ℕ) : cX r (orgR r + ku k (er r)) = k ∧ cS r (orgR r + ku k (er r)) = k ∧ cY r (orgR r + ku k (er r)) = 0 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := uvals (er r)
  unfold cX cS cY
  rw [advance_ku, advance_ku, advance_ku, a1, a4, a6]
  refine ⟨by ring, by ring, by ring⟩

/-- behind the long ray -/
theorem beyond (hW : Tail r W) : ∀ j, j ≤ W.length → (L : ℤ) ≤ cX r (node (0, 0) (dirs 0 r ++ (List.replicate L (er r) ++ W)) ((dirs 0 r).length + (L + j))) ∧
    cY r (node (0, 0) (dirs 0 r ++ (List.replicate L (er r) ++ W)) ((dirs 0 r).length + (L + j))) ≤ 0
  | 0, _ => by
    rw [Nat.add_zero, on_ray le_rfl]
    obtain ⟨h1, -, h3⟩ := coords (r := r) L
    omega
  | j + 1, hj => by
    obtain ⟨h1, h2⟩ := beyond hW j (by omega)
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := uvals (er r)
    rw [show (dirs 0 r).length + (L + (j + 1)) = (dirs 0 r).length + (L + j) + 1 by omega, node_succ _ _ _ (by simp; omega), dir_tail]
    generalize node (0, 0) (dirs 0 r ++ (List.replicate L (er r) ++ W)) ((dirs 0 r).length + (L + j)) = p at *
    unfold cX cY at *
    rw [advU, advU]
    rcases hW.dir j (by omega) with h | h | h <;> rw [h] <;> omega

end

/-- the plans before the long ray are short: every node and tip of them, and every dead node, is near, for a long ray of at least 9 edges -/
structure Pre (r : List ℕ) : Prop where
  node : ∀ t, t ≤ (dirs 0 r).length → cX r (node (0, 0) (dirs 0 r) t) ≤ 8 ∧ cS r (node (0, 0) (dirs 0 r) t) ≤ 6
  tip : ∀ q ∈ tips (0, 0) (dirs 0 r ++ [er r]), cX r q ≤ 8 ∧ cS r q ≤ 8
  dead : ∀ c i q, c < 4 → i < 6 → dead c i q = true → cS r q ≤ 6
  pos : ∀ x ∈ r, 1 ≤ x

def preB (r : List ℕ) : Bool :=
  (nodes (0, 0) (dirs 0 r)).all (fun q => decide (cX r q ≤ 8) && decide (cS r q ≤ 6)) && (tips (0, 0) (dirs 0 r ++ [er r])).all (fun q => decide (cX r q ≤ 8) && decide (cS r q ≤ 8)) &&
    (List.range 4).all (fun c => (List.range 6).all fun i => square.all fun q => !(dead c i q) || decide (cS r q ≤ 6)) && r.all (fun x => decide (1 ≤ x))

theorem preB_sound {r : List ℕ} (h : preB r = true) : Pre r := by
  unfold preB at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun t ht => h1 _ (mem_nodes _ _ _ ht), h2, fun c i q hc hi hd => ?_, h4⟩
  obtain ⟨a1, a2, a3, a4⟩ := dead_near hi hd
  rcases h3 c hc i hi q (mem_square a1 a2 a3 a4) with h | h
  · rw [hd] at h; simp at h
  · exact h

theorem mem_known {b : Beg} {q : ℤ × ℤ} : q ∈ b.known ↔ (q ∈ nodes (0, 0) b.path ∨ q ∈ tips (0, 0) b.path) ∧ b.near q := by
  unfold Beg.known; rw [List.mem_filter, List.mem_append, decide_eq_true_eq]

/-- what the test knows of the plan is there for every longer ray, whatever follows it -/
theorem known_down {last last₁ : Bool} {r t₀ t : List ℕ} {L₀ L : ℕ} (h0 : 1 ≤ L₀) (hL : L₀ ≤ L) (ht : t₀.length ≤ 1) {q : ℤ × ℤ} (h : q ∈ (LongB last r L₀ t₀).known) : q ∈ (TrueB last₁ r L t).known := by
  rw [mem_known] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, Or.inl rfl⟩
  rw [near_long] at h2
  have hW := tail_long last r ht
  rw [path_long] at h1 ⊢
  generalize dirs (er r - 1) t₀ ++ (if last then List.replicate 25 (er r - t₀.length) else List.replicate 2 (er r - t₀.length - 1)) = W at *
  generalize dirs (er r - 1) t ++ (if last₁ then List.replicate 25 (er r - t.length) else List.replicate 2 (er r - t.length - 1)) = W'
  have e : dirs 0 r ++ (List.replicate L (er r) ++ W') = (dirs 0 r ++ List.replicate L₀ (er r)) ++ (List.replicate (L - L₀) (er r) ++ W') := by
    rw [List.append_assoc, ← List.append_assoc (List.replicate L₀ _), List.replicate_append_replicate, Nat.add_sub_cancel' hL]
  have e₀ : dirs 0 r ++ (List.replicate L₀ (er r) ++ W) = (dirs 0 r ++ List.replicate L₀ (er r)) ++ W := by rw [List.append_assoc]
  have l0 : (dirs 0 r ++ List.replicate L₀ (er r)).length = (dirs 0 r).length + L₀ := by simp
  generalize dirs 0 r ++ List.replicate L₀ (er r) = Q at e e₀ l0
  rcases h1 with h1 | h1
  · left
    rw [mem_nodes_iff] at h1 ⊢
    obtain ⟨k, k1, rfl⟩ := h1
    rcases Nat.lt_or_ge ((dirs 0 r).length + L₀) k with c | c
    · exfalso
      obtain ⟨j, rfl⟩ : ∃ j, k = (dirs 0 r).length + (L₀ + j) := ⟨k - (dirs 0 r).length - L₀, by omega⟩
      have := (beyond (L := L₀) hW j (by simp at k1; omega)).1
      omega
    · exact ⟨k, by rw [e]; simp; omega, by rw [e, e₀, node_append_left Q _ _ _ (by omega), node_append_left Q _ _ _ (by omega)]⟩
  · right
    rw [mem_tips_iff] at h1 ⊢
    obtain ⟨s, s1, s2, rfl⟩ := h1
    rcases Nat.lt_or_ge (s + 1) ((dirs 0 r).length + L₀) with c | c
    · refine ⟨s, by rw [e]; simp; omega, ?_, ?_⟩
      · rw [e₀, getD_left Q _ (by omega), getD_left Q _ (by omega)] at s2
        rw [e, getD_left Q _ (by omega), getD_left Q _ (by omega)]; exact s2
      · rw [e, e₀, node_append_left Q _ _ _ (by omega), node_append_left Q _ _ _ (by omega), getD_left Q _ (by omega), getD_left Q _ (by omega)]
    · exfalso
      obtain ⟨j, hj⟩ : ∃ j, s + 1 = (dirs 0 r).length + (L₀ + j) := ⟨s + 1 - (dirs 0 r).length - L₀, by omega⟩
      have b1 := (beyond (L := L₀) hW j (by simp at s1; omega)).1
      rw [← hj] at b1
      have dd : (dirs 0 r ++ (List.replicate L₀ (er r) ++ W)).getD s 0 = er r ∨ (dirs 0 r ++ (List.replicate L₀ (er r) ++ W)).getD s 0 = er r - 1 ∨
          (dirs 0 r ++ (List.replicate L₀ (er r) ++ W)).getD s 0 = er r - 2 := by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · left; rw [show s = (dirs 0 r).length + (L₀ - 1) by omega]; exact dir_ray (by omega)
        · rw [show s = (dirs 0 r).length + (L₀ + (j - 1)) by omega, dir_tail]; exact hW.dir _ (by simp at s1; omega)
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := uvals (er r)
      have h3 := h2.1
      unfold cX at b1 h3
      rw [advU] at h3
      rcases dd with k | k | k <;> rw [k] at h3 <;> omega

/-- near the front, or on the left of the long ray, there is nothing new -/
theorem known_up {last : Bool} {r t₀ t : List ℕ} {L₀ L : ℕ} (pre : Pre r) (h0 : 9 ≤ L₀) (hL : L₀ ≤ L) (ht : t.length ≤ 1) {q : ℤ × ℤ} (h : q ∈ (TrueB last r L t).known)
    (hq : (LongB last r L₀ t₀).near q ∨ 1 ≤ cY r q) : q ∈ (LongB last r L₀ t₀).known := by
  rw [mem_known] at h ⊢
  have h1 := h.1
  clear h
  have hW := tail_long last r ht
  rw [near_long] at hq ⊢
  rw [path_long] at h1 ⊢
  generalize dirs (er r - 1) t ++ (if last then List.replicate 25 (er r - t.length) else List.replicate 2 (er r - t.length - 1)) = W at *
  generalize dirs (er r - 1) t₀ ++ (if last then List.replicate 25 (er r - t₀.length) else List.replicate 2 (er r - t₀.length - 1)) = W'
  rcases h1 with h1 | h1
  · rw [mem_nodes_iff] at h1
    obtain ⟨k, k1, rfl⟩ := h1
    rcases Nat.lt_or_ge (dirs 0 r).length k with c | c
    · rcases Nat.lt_or_ge ((dirs 0 r).length + L) k with c' | c'
      · exfalso
        obtain ⟨j, rfl⟩ : ∃ j, k = (dirs 0 r).length + (L + j) := ⟨k - (dirs 0 r).length - L, by omega⟩
        have := beyond (L := L) hW j (by simp at k1; omega)
        omega
      · obtain ⟨j, rfl⟩ : ∃ j, k = (dirs 0 r).length + j := ⟨k - (dirs 0 r).length, by omega⟩
        rw [on_ray (by omega)] at hq ⊢
        obtain ⟨x1, x2, x3⟩ := coords (r := r) j
        rw [x1, x2, x3] at hq
        rw [x1, x2]
        refine ⟨Or.inl ?_, by omega⟩
        rw [mem_nodes_iff]
        exact ⟨(dirs 0 r).length + j, by simp; omega, by rw [on_ray (by omega)]⟩
    · rw [node_append_left _ _ _ _ c]
      have := pre.node k c
      refine ⟨Or.inl ?_, by omega⟩
      rw [mem_nodes_iff]
      exact ⟨k, by simp; omega, by rw [node_append_left _ _ _ _ c]⟩
  · rw [mem_tips_iff] at h1
    obtain ⟨s, s1, s2, rfl⟩ := h1
    rcases Nat.lt_or_ge s (dirs 0 r).length with c | c
    · have d2 : ∀ (L₁ : ℕ) (W₁ : List ℤ), 1 ≤ L₁ → (dirs 0 r ++ (List.replicate L₁ (er r) ++ W₁)).getD (s + 1) 0 = (dirs 0 r ++ [er r]).getD (s + 1) 0 := by
        intro L₁ W₁ h1
        rcases Nat.lt_or_ge (s + 1) (dirs 0 r).length with c' | c'
        · rw [getD_left _ _ c', getD_left _ _ c']
        · rw [show s + 1 = (dirs 0 r).length + 0 by omega, dir_ray (by omega), getD_right]; rfl
      have d1 : ∀ Z : List ℤ, (dirs 0 r ++ Z).getD s 0 = (dirs 0 r).getD s 0 := fun Z => getD_left _ _ c
      have p1 : ∀ Z : List ℤ, node (0, 0) (dirs 0 r ++ Z) (s + 1) = node (0, 0) (dirs 0 r) (s + 1) := fun Z => node_append_left _ _ _ _ (by omega)
      rw [d2 L W (by omega), d1] at s2
      rw [p1, d1]
      have t0 : node (0, 0) (dirs 0 r) (s + 1) + u ((dirs 0 r).getD s 0) ∈ tips (0, 0) (dirs 0 r ++ [er r]) := by
        rw [mem_tips_iff]; exact ⟨s, by simp; omega, by rw [d1]; exact s2, by rw [p1, d1]⟩
      have := pre.tip _ t0
      refine ⟨Or.inr ?_, by omega⟩
      rw [mem_tips_iff]
      exact ⟨s, by simp; omega, by rw [d2 L₀ W' (by omega), d1]; exact s2, by rw [p1, d1]⟩
    · exfalso
      have big : (dirs 0 r).length + L ≤ s + 1 := by
        by_contra c'
        obtain ⟨j, rfl⟩ : ∃ j, s = (dirs 0 r).length + j := ⟨s - (dirs 0 r).length, by omega⟩
        rw [Nat.add_assoc, dir_ray (by omega), dir_ray (by omega)] at s2; omega
      obtain ⟨j, hj⟩ : ∃ j, s + 1 = (dirs 0 r).length + (L + j) := ⟨s + 1 - (dirs 0 r).length - L, by omega⟩
      have b1 := beyond (L := L) hW j (by simp at s1; omega)
      rw [← hj] at b1
      have dd : (dirs 0 r ++ (List.replicate L (er r) ++ W)).getD s 0 = er r ∨ (dirs 0 r ++ (List.replicate L (er r) ++ W)).getD s 0 = er r - 1 ∨
          (dirs 0 r ++ (List.replicate L (er r) ++ W)).getD s 0 = er r - 2 := by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · left; rw [show s = (dirs 0 r).length + (L - 1) by omega]; exact dir_ray (by omega)
        · rw [show s = (dirs 0 r).length + (L + (j - 1)) by omega, dir_tail]; exact hW.dir _ (by simp at s1; omega)
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := uvals (er r)
      unfold cX cY at b1 hq
      rw [advU, advU] at hq
      rcases dd with k | k | k <;> rw [k] at hq <;> omega

end KagomeFront.Pic
