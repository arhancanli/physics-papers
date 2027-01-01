import KagomeGap.WinGeo

/-! **The point map of a window is invertible and takes the patch to the patch**. -/

namespace KagomeGap.Geo
open KagomeFront KagomeFront.Win

def dv (d : ℕ) (mir : Bool) : ℕ := if mir = true then d else (6 - d) % 6
variable {p : ℤ × ℤ} {d : ℕ} {mir : Bool}
theorem pt_inv (hd : d < 6) (q : ℤ × ℤ) : pt (0, 0) (dv d mir) mir (pt (0, 0) d mir q) = q := by
  obtain ⟨x, y⟩ := q
  interval_cases d <;> cases mir <;> refine Prod.ext ?_ ?_ <;> simp [pt, go, tn, dv, U] <;> omega
theorem GS_inv (hd : d < 6) (s : Step) (hs : s.2 < 3) : GS (0, 0) (dv d mir) mir (GS (0, 0) d mir s) = s := by
  have o : ∀ d < 6, ∀ mir, ∀ k < 3, GS (0, 0) (dv d mir) mir (GS (0, 0) d mir ((0, 0), k)) = ((0, 0), k) := by decide +kernel
  have e : s = sh s.1 ((0, 0), s.2) := by simp [sh]
  calc _ = GS (0, 0) (dv d mir) mir (GS (0, 0) d mir (sh s.1 ((0, 0), s.2))) := by rw [← e]
    _ = sh s.1 ((0, 0), s.2) := by rw [GS_sh, GS_sh, pt_inv hd, o d hd mir _ hs]
    _ = s := e.symm
theorem GT_inv (hd : d < 6) (T : Tri) : GT (0, 0) (dv d mir) mir (GT (0, 0) d mir T) = T := by
  have o : ∀ d < 6, ∀ mir u, GT (0, 0) (dv d mir) mir (GT (0, 0) d mir ((0, 0), u)) = ((0, 0), u) := by decide +kernel
  have e : T = shT T.1 ((0, 0), T.2) := by simp [shT]
  calc _ = GT (0, 0) (dv d mir) mir (GT (0, 0) d mir (shT T.1 ((0, 0), T.2))) := by rw [← e]
    _ = shT T.1 ((0, 0), T.2) := by rw [GT_sh, GT_sh, pt_inv hd, o d hd mir _]
    _ = T := e.symm
theorem pt_p (q : ℤ × ℤ) : pt p d mir q = ((pt (0, 0) d mir q).1 + p.1, (pt (0, 0) d mir q).2 + p.2) := by
  unfold pt go; refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
theorem GS_p (s : Step) : GS p d mir s = sh p (GS (0, 0) d mir s) := by unfold GS; rw [← stp_sh, pt_p]
theorem GT_p (T : Tri) : GT p d mir T = shT p (GT (0, 0) d mir T) := by unfold GT; rw [← triAt_sh, pt_p]
theorem sh_inj {v : ℤ × ℤ} {s s' : Step} (h : sh v s = sh v s') : s = s' := by
  obtain ⟨⟨x, y⟩, k⟩ := s; obtain ⟨⟨x', y'⟩, k'⟩ := s'; simpa [sh] using h
theorem shT_inj {v : ℤ × ℤ} {s s' : Tri} (h : shT v s = shT v s') : s = s' := by
  obtain ⟨⟨x, y⟩, k⟩ := s; obtain ⟨⟨x', y'⟩, k'⟩ := s'; simpa [shT] using h
theorem GS_inj (hd : d < 6) {s s' : Step} (h1 : s.2 < 3) (h2 : s'.2 < 3) (h : GS p d mir s = GS p d mir s') : s = s' := by
  rw [GS_p (p := p) s, GS_p (p := p) s'] at h
  rw [← GS_inv (mir := mir) hd s h1, sh_inj h, GS_inv hd s' h2]
theorem GT_inj (hd : d < 6) {T T' : Tri} (h : GT p d mir T = GT p d mir T') : T = T' := by
  rw [GT_p (p := p) T, GT_p (p := p) T'] at h
  rw [← GT_inv (mir := mir) hd T, shT_inj h, GT_inv hd T']

theorem ring3_lt (T : Tri) (k : Fin 3) : (ring3 T k).2 < 3 := by obtain ⟨v, u⟩ := T; cases u <;> fin_cases k <;> simp [ring3]
theorem ring3_inj (T : Tri) {k k' : Fin 3} (h : ring3 T k = ring3 T k') : k = k' := by
  have := congrArg Prod.snd h
  obtain ⟨v, u⟩ := T; cases u <;> fin_cases k <;> fin_cases k' <;> simp [ring3] at this ⊢
theorem mem_ring3 (T : Tri) (s : Step) : s ∈ sides T ↔ ∃ k, ring3 T k = s := by
  obtain ⟨v, u⟩ := T
  constructor
  · intro h
    cases u <;> simp only [sides, if_true, if_false, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at h <;> rcases h with rfl | rfl | rfl <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
  · rintro ⟨k, rfl⟩
    cases u <;> fin_cases k <;> simp [sides, ring3]
theorem stp_lt {e : ℕ} (he : e < 6) (q : ℤ × ℤ) : (Win.stp q e).2 < 3 := by unfold Win.stp; split_ifs <;> dsimp only <;> omega
theorem GS_lt (s : Step) : (GS p d mir s).2 < 3 := stp_lt (tn_lt _ _ _) _
theorem of_toS {s : Step} (h : s.2 < 3) : Join.ofS (toS s) = s := by
  obtain ⟨⟨x, y⟩, k⟩ := s; dsimp only at h; interval_cases k <;> rfl
theorem ray_lt {e : ℕ} (he : e < 6) (q : ℤ × ℤ) (n : ℕ) : ∀ c ∈ ray q e n, c.2 < 3 := fun c hc => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc; exact stp_lt he _
theorem wide_lt (A B : List ℕ) (j : ℕ) : ∀ c ∈ wide A B j (0, 0) 0, c.2 < 3 := fun c hc => by
  unfold KagomeFront.wide at hc
  simp only [List.mem_append, List.mem_flatMap] at hc
  rcases hc with (h | ⟨a, -, h⟩) | ⟨a, -, h⟩ <;> first | exact ray_lt (Nat.mod_lt _ (by norm_num)) _ _ c h | exact ray_lt (by norm_num) _ _ c h

theorem side_mem (hd : d < 6) (T : Tri) (k : Fin 3) : GS p d mir (ring3 T k) ∈ sides (GT p d mir T) := by
  obtain ⟨c, h⟩ := side_g (p := p) (mir := mir) hd T
  have := (Join.sides_of (toT (GT p d mir T)) (toS (GS p d mir (ring3 T k)))).2 ⟨_, (h k).symm⟩
  rwa [of_toS (GS_lt _)] at this
theorem side_sur (hd : d < 6) (T : Tri) {s : Step} (hs : s ∈ sides (GT p d mir T)) : ∃ k, GS p d mir (ring3 T k) = s := by
  obtain ⟨c, h⟩ := side_g (p := p) (mir := mir) hd T
  have s3 : s.2 < 3 := by obtain ⟨k, rfl⟩ := (mem_ring3 _ _).1 hs; exact ring3_lt _ _
  obtain ⟨k, hk⟩ := (Join.sides_of (toT (GT p d mir T)) (toS s)).1 (by rw [of_toS s3]; exact hs)
  have q : ∃ k', (if mir = true then c - k' else k' + c) = k := by cases mir; exacts [⟨k - c, by simp⟩, ⟨c - k, by simp⟩]
  obtain ⟨k', e⟩ := q
  refine ⟨k', ?_⟩
  have := congrArg Join.ofS (show toS (GS p d mir (ring3 T k')) = toS s from (h k').trans (by rw [e, hk]))
  rwa [of_toS (GS_lt _), of_toS s3] at this

/-- the 22 points of the patch in the frame of the image: the same numbers, or those of the mirror image -/
def mq (mir : Bool) (q : ℤ × ℤ) : ℤ × ℤ := if mir = true then (q.1 + q.2, -q.2) else q
def sp (d : ℕ) (q : ℤ × ℤ) : ℤ × ℤ := go (go (0, 0) d q.1) ((d + 1) % 6) q.2
/-- the patch goes to the patch, there and back, point by point -/
def nearB (d : ℕ) (mir : Bool) : Bool := Win.Q.all fun q => decide (mq mir q ∈ Win.Q) &&
  ((Win.star (sp 0 q)).all fun T => decide (GT (0, 0) d mir T ∈ Win.star (sp d (mq mir q)))) && (Win.star (sp d q)).all fun T => decide (GT (0, 0) (dv d mir) mir T ∈ Win.star (sp 0 (mq mir q)))
theorem nb0f : nearB 0 false = true := by decide +kernel
theorem nb0t : nearB 0 true = true := by decide +kernel
theorem nb1f : nearB 1 false = true := by decide +kernel
theorem nb1t : nearB 1 true = true := by decide +kernel
theorem nb2f : nearB 2 false = true := by decide +kernel
theorem nb2t : nearB 2 true = true := by decide +kernel
theorem nb3f : nearB 3 false = true := by decide +kernel
theorem nb3t : nearB 3 true = true := by decide +kernel
theorem nb4f : nearB 4 false = true := by decide +kernel
theorem nb4t : nearB 4 true = true := by decide +kernel
theorem nb5f : nearB 5 false = true := by decide +kernel
theorem nb5t : nearB 5 true = true := by decide +kernel
theorem near_b : ∀ d < 6, ∀ mir, nearB d mir = true := by
  intro d hd mir
  interval_cases d <;> cases mir
  exacts [nb0f, nb0t, nb1f, nb1t, nb2f, nb2t, nb3f, nb3t, nb4f, nb4t, nb5f, nb5t]
theorem near_o : ∀ d < 6, ∀ mir, (∀ T ∈ patch 0, GT (0, 0) d mir T ∈ patch d) ∧ ∀ T ∈ patch d, GT (0, 0) (dv d mir) mir T ∈ patch 0 := fun d hd mir => by
  have h := near_b d hd mir
  unfold nearB at h
  rw [List.all_eq_true] at h
  have k : ∀ q ∈ Win.Q, (mq mir q ∈ Win.Q ∧ ∀ T ∈ Win.star (sp 0 q), GT (0, 0) d mir T ∈ Win.star (sp d (mq mir q))) ∧ ∀ T ∈ Win.star (sp d q), GT (0, 0) (dv d mir) mir T ∈ Win.star (sp 0 (mq mir q)) := fun q hq => by
    have h := h q hq
    rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
    exact ⟨⟨of_decide_eq_true h.1.1, fun T hT => of_decide_eq_true (h.1.2 T hT)⟩, fun T hT => of_decide_eq_true (h.2 T hT)⟩
  have f : ∀ (e : ℕ) (T : Tri), T ∈ patch e ↔ ∃ q ∈ Win.Q, T ∈ Win.star (sp e q) := fun e T => List.mem_flatMap
  constructor
  · intro T hT
    obtain ⟨q, hq, hT⟩ := (f 0 T).1 hT
    exact (f d _).2 ⟨_, (k q hq).1.1, (k q hq).1.2 T hT⟩
  · intro T hT
    obtain ⟨q, hq, hT⟩ := (f d T).1 hT
    exact (f 0 _).2 ⟨_, (k q hq).1.1, (k q hq).2 T hT⟩
theorem near0 (T : Tri) : Near (0, 0) 0 T ↔ T ∈ patch 0 := by unfold Near; simp
theorem near_g (hd : d < 6) {T : Tri} (h : Near (0, 0) 0 T) : Near p d (GT p d mir T) := by
  have := (near_o d hd mir).1 T ((near0 T).1 h)
  unfold Near; rw [GT_p]; simpa [shT] using this
theorem near_s (hd : d < 6) {T : Tri} (h : Near p d T) : ∃ T₀, Near (0, 0) 0 T₀ ∧ GT p d mir T₀ = T := by
  refine ⟨GT (0, 0) (dv d mir) mir ((T.1.1 - p.1, T.1.2 - p.2), T.2), (near0 _).2 ((near_o d hd mir).2 _ h), ?_⟩
  have q := GT_inv (d := dv d mir) (mir := mir) (by unfold dv; split_ifs <;> omega) ((T.1.1 - p.1, T.1.2 - p.2), T.2)
  have dd : dv (dv d mir) mir = d := by unfold dv; split_ifs <;> omega
  rw [dd] at q
  rw [GT_p, q]; simp [shT]

theorem near_of {M : Set Step} {T : Tri} (h : InWin M p d T) : Near p d T := by cases h <;> assumption
#print axioms near_o
#print axioms GS_inj
end KagomeGap.Geo
