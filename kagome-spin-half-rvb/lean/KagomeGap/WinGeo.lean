import KagomeGap.WinForm
import KagomeGap.Lose
import KagomeFront.Ears

/-! **Place, direction and mirror image of a window**. `pt p d mir`: the point map that takes `(0,0)` to `p`, the direction `0` to `d` and the direction `e` to `d + e`
or, for the mirror image, to `d - e`; `GS`, `GT`: the same for steps and triangles. -/

namespace KagomeGap.Geo
open KagomeFront KagomeFront.Win

def tn (d : ℕ) (mir : Bool) (e : ℕ) : ℕ := if mir = true then (d + 6 - e) % 6 else (d + e) % 6
def pt (p : ℤ × ℤ) (d : ℕ) (mir : Bool) (q : ℤ × ℤ) : ℤ × ℤ := go (go p d q.1) (tn d mir 1) q.2
def GS (p : ℤ × ℤ) (d : ℕ) (mir : Bool) (s : Step) : Step := Win.stp (pt p d mir s.1) (tn d mir s.2)
/-- the triangle at `P` between the directions `e` and `e + 1` -/
def triAt (P : ℤ × ℤ) (e : ℕ) : Tri := if e = 0 then (P, true) else if e = 1 then (P, false) else if e = 2 then (go P 3 1, true) else if e = 3 then (go P 4 1, false) else if e = 4 then (go P 4 1, true) else (go P 5 1, false)
def GT (p : ℤ × ℤ) (d : ℕ) (mir : Bool) (T : Tri) : Tri := triAt (pt p d mir T.1) (if T.2 = true then tn d mir (if mir = true then 1 else 0) else tn d mir (if mir = true then 2 else 1))

theorem tn_lt (d : ℕ) (mir : Bool) (e : ℕ) : tn d mir e < 6 := by unfold tn; split_ifs <;> omega
theorem U_tn : ∀ d < 6, ∀ mir : Bool, ∀ e < 6, U (tn d mir e) = ((U e).1 * (U d).1 + (U e).2 * (U (tn d mir 1)).1, (U e).1 * (U d).2 + (U e).2 * (U (tn d mir 1)).2) := by decide
variable {p : ℤ × ℤ} {d : ℕ} {mir : Bool}
theorem pt_go (hd : d < 6) {e : ℕ} (he : e < 6) (q : ℤ × ℤ) (n : ℤ) : pt p d mir (go q e n) = go (pt p d mir q) (tn d mir e) n := by
  have h := U_tn d hd mir e he
  unfold pt go; rw [h]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
theorem stp_back {f : ℕ} (hf : f < 6) (P : ℤ × ℤ) : Win.stp (go P f 1) ((f + 3) % 6) = Win.stp P f := by
  obtain ⟨x, y⟩ := P
  interval_cases f <;> simp [Win.stp, go, U]
theorem GS_stp (hd : d < 6) {e : ℕ} (he : e < 6) (q : ℤ × ℤ) : GS p d mir (Win.stp q e) = Win.stp (pt p d mir q) (tn d mir e) := by
  by_cases h : e < 3
  · unfold Win.stp; rw [if_pos h]; rfl
  · have a : Win.stp q e = (go q e 1, e - 3) := if_neg h
    have b : tn d mir (e - 3) = (tn d mir e + 3) % 6 := by unfold tn; split_ifs <;> omega
    rw [a]; unfold GS; dsimp only
    rw [pt_go hd he, b, stp_back (tn_lt d mir e)]
theorem GS_ray (hd : d < 6) {e : ℕ} (he : e < 6) (q : ℤ × ℤ) (n : ℕ) : (ray q e n).map (GS p d mir) = ray (pt p d mir q) (tn d mir e) n := by
  unfold ray; rw [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  change GS p d mir (Win.stp (go q e i) e) = _
  rw [GS_stp hd he, pt_go hd he]
theorem pt_zero : pt p d mir (0, 0) = p := by unfold pt go; simp
theorem tn_zero (hd : d < 6) : tn d mir 0 = d := by unfold tn; split_ifs <;> omega

/-- the cut steps of a standard window go over, up to the order -/
theorem std_map (hd : d < 6) (k : ℕ) (s : Step) : s ∈ (std k false (0, 0) 0).map (GS p d mir) ↔ s ∈ std k mir p d := by
  have t3 : tn d mir 3 = (d + 3) % 6 := by unfold tn; split_ifs <;> omega
  unfold std
  by_cases h0 : k = 0
  · rw [if_pos h0, if_pos h0, GS_ray hd (by decide), pt_zero]; norm_num [t3]
  rw [if_neg h0, if_neg h0]; dsimp only
  simp only [List.map_append, List.mem_append, Nat.zero_add, Nat.reduceMod]
  rw [GS_ray hd (by decide), pt_zero, t3]
  refine or_congr_right ?_
  by_cases h4 : 4 ≤ k
  · rw [if_pos h4, if_pos h4, List.map_append, List.mem_append, List.mem_append, GS_ray hd (by decide), GS_ray hd (by decide), pt_go hd (by decide), pt_zero, t3]
    cases mir
    · rfl
    · have a : tn d true 1 = (d + 5) % 6 := by unfold tn; simp
      have b : tn d true 5 = (d + 1) % 6 := by unfold tn; simp
      rw [a, b]; exact or_comm
  · rw [if_neg h4, if_neg h4, if_neg Bool.false_ne_true, List.map_append, List.mem_append, GS_ray hd (by decide), GS_ray hd (by decide), pt_go hd (by decide), pt_zero, t3]
    cases mir
    · rw [if_neg Bool.false_ne_true, List.mem_append]; rfl
    · have a : tn d true 2 = (d + 4) % 6 := by unfold tn; simp
      have b : tn d true 5 = (d + 1) % 6 := by unfold tn; simp
      rw [if_pos rfl, List.mem_append, a, b]

theorem wide_map (hd : d < 6) {A B : List ℕ} {j : ℕ} (h : WideOK A B j) (s : Step) : s ∈ (wide A B j (0, 0) 0).map (GS p d false) ↔ s ∈ wide A B j p d := by
  have hA : ∀ a ∈ A, a < 6 := fun a ha => by
    have := (List.mem_sublists.1 h.1).subset ha; simp at this; omega
  have hB : ∀ b ∈ B, b < 6 := fun b hb => by
    have := (List.mem_sublists.1 h.2.2.1).subset hb; simp at this; omega
  have t : ∀ e, tn d false e = (d + e) % 6 := fun e => rfl
  unfold KagomeFront.wide
  simp only [List.map_append, List.mem_append, List.map_flatMap, List.mem_flatMap, Nat.zero_add, Nat.reduceMod]
  rw [GS_ray hd (by decide), pt_zero, t]
  refine or_congr (or_congr Iff.rfl ?_) ?_
  · refine exists_congr fun a => and_congr_right fun ha => ?_
    rw [Nat.mod_eq_of_lt (hA a ha), GS_ray hd (hA a ha), pt_go hd (by decide), pt_zero, t, t]
  · refine exists_congr fun b => and_congr_right fun hb => ?_
    rw [Nat.mod_eq_of_lt (hB b hb), GS_ray hd (hB b hb), pt_go hd (by decide), pt_zero, tn_zero hd, t]

/-! ### Triangles -/
def sh (v : ℤ × ℤ) (s : Step) : Step := ((s.1.1 + v.1, s.1.2 + v.2), s.2)
def shT (v : ℤ × ℤ) (T : Tri) : Tri := ((T.1.1 + v.1, T.1.2 + v.2), T.2)
theorem pt_add (q v : ℤ × ℤ) : pt p d mir (q.1 + v.1, q.2 + v.2) = ((pt (0, 0) d mir q).1 + (pt p d mir v).1, (pt (0, 0) d mir q).2 + (pt p d mir v).2) := by
  unfold pt go; refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
theorem stp_sh (P v : ℤ × ℤ) (e : ℕ) : Win.stp (P.1 + v.1, P.2 + v.2) e = sh v (Win.stp P e) := by
  unfold Win.stp sh go; split_ifs <;> [rfl; (refine Prod.ext (Prod.ext ?_ ?_) rfl <;> dsimp only <;> ring)]
theorem triAt_sh (P v : ℤ × ℤ) (e : ℕ) : triAt (P.1 + v.1, P.2 + v.2) e = shT v (triAt P e) := by
  unfold triAt shT go; split_ifs <;> first | rfl | (refine Prod.ext (Prod.ext ?_ ?_) rfl <;> dsimp only <;> ring)
theorem GS_sh (v : ℤ × ℤ) (s : Step) : GS p d mir (sh v s) = sh (pt p d mir v) (GS (0, 0) d mir s) := by
  unfold GS; rw [← stp_sh, ← pt_add]; rfl
theorem GT_sh (v : ℤ × ℤ) (T : Tri) : GT p d mir (shT v T) = shT (pt p d mir v) (GT (0, 0) d mir T) := by
  unfold GT; rw [← triAt_sh, ← pt_add]; rfl
theorem ring3_sh (v : ℤ × ℤ) (u : Bool) (k : Fin 3) : ring3 (v, u) k = sh v (ring3 ((0, 0), u) k) := by
  cases u <;> fin_cases k <;> simp [ring3, sh] <;> ring_nf <;> simp

def toT (T : Tri) : Kagome.Tri := ⟨T.1.1, T.1.2, T.2⟩
def toS (s : Step) : Kagome.Site := ⟨s.1.1, s.1.2, if s.2 = 0 then 0 else if s.2 = 1 then 1 else 2⟩
theorem side_o : ∀ d < 6, ∀ mir u : Bool, ∃ c : Fin 3, ∀ k, toS (GS (0, 0) d mir (ring3 ((0, 0), u) k)) = (toT (GT (0, 0) d mir ((0, 0), u))).side (if mir = true then c - k else k + c) := by decide
/-- **the sides of a triangle go to the sides of its image, all in the same sense** -/
theorem side_g (hd : d < 6) (T : Tri) : ∃ c : Fin 3, ∀ k, toS (GS p d mir (ring3 T k)) = (toT (GT p d mir T)).side (if mir = true then c - k else k + c) := by
  obtain ⟨v, u⟩ := T
  obtain ⟨c, h⟩ := side_o d hd mir u
  refine ⟨c, fun k => ?_⟩
  have e : ((v, u) : Tri) = shT v ((0, 0), u) := by simp [shT]
  have sd : ∀ (w : ℤ × ℤ) (T : Tri) (k : Fin 3), (toT (shT w T)).side k = toS (sh w (Join.ofS ((toT T).side k))) := by
    rintro ⟨a, b⟩ ⟨⟨x, y⟩, u⟩ k
    cases u <;> fin_cases k <;> simp [toT, shT, toS, sh, Join.ofS, Kagome.Tri.side] <;> omega
  have ss : ∀ (w : ℤ × ℤ) (s : Step), toS (sh w s) = toS (sh w (Join.ofS (toS s))) := by
    rintro ⟨a, b⟩ ⟨⟨x, y⟩, k⟩; unfold toS sh Join.ofS; dsimp only; split_ifs <;> simp_all
  rw [ring3_sh, GS_sh, ss, h k, e, GT_sh, sd]
#print axioms std_map
#print axioms wide_map
#print axioms side_g
end KagomeGap.Geo
