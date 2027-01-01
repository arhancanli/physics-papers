/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.EarForm
import KagomeFront.EarPatch
/-! # Lemma 9.2 (ears) for one window
`win_codes`: the numbered list is exactly the window.  `pos_of`: the form of the window is positive definite on all labels.  `wide_of`: the certificate with some `f < 1` from the check `chkW`; the step `w` open and cut, each with its own ears. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace KagomeFront.Ear
open Win
/-! ## The check -/
def m3B : List ℕ → ℕ
  | [] => 0
  | n :: l => m3 n ||| m3B l
theorem tb_m3B (x : ℕ) : ∀ l : List ℕ, tb (m3B l) x = true ↔ ∃ n ∈ l, ∃ k : Fin 3, sideN n k.1 = x
  | [] => by simp [m3B, tb]
  | n :: l => by rw [m3B, tb_or, tb_m3, tb_m3B x l]; simp
def chkB (M : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, n :: l => tb (bits PC) n && ([0, 1, 2].any fun k => tb S (sideN n k) && !tb M (sideN n k)) && chkB M (S ||| m3 n) l
def chkC (M SB TB : ℕ) : Bool := PC.all fun n => tb TB n || [0, 1, 2].all fun k => tb M (sideN n k) || !tb SB (sideN n k)
def chkZ (M TB : ℕ) (Es : List (List ℕ)) : Bool := chkN 0 (Es.flatten.map en) && bits (Es.flatten.map en) == TB && chkL M 0 Es
def chkV (M : ℕ) (B : List ℕ) (E E' : List (List ℕ)) : Bool := !tb M w0 && chkB M (2 ^ w0) B && chkC M (2 ^ w0 ||| m3B B) (bits B) && chkZ M (bits B) E && chkZ (2 ^ w0 ||| M) (bits B) E'
def chkW (C : List Win.Step) (b e e' : ℕ) : Bool := C.all rs && chkV (bits (C.map codeS)) (dec 70 b) (cutE (dec 70 e)) (cutE (dec 70 e'))

section
variable {C : List Win.Step} {M : ℕ}
theorem chkB_sound (rC : ∀ s ∈ C, rs s = true) (hM : ∀ x, tb M x = true ↔ ∃ s ∈ C, codeS s = x) : ∀ (B : List ℕ) (S : ℕ), (∀ x, tb S x = true → x = w0 ∨ ∃ T, InWin {s | s ∈ C} (0, 0) 0 T ∧ ∃ k : Fin 3, codeS (ring3 T k) = x) →
    chkB M S B = true → ∀ n ∈ B, ∃ T, InWin {s | s ∈ C} (0, 0) 0 T ∧ codeT T = n
  | [], _, _, _ => by simp
  | n :: l, S, hS, h => by
    simp only [chkB, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨h1, k, hk, h2, h3⟩, h4⟩ := h
    obtain ⟨T, hT, hn⟩ := patch_dec n ((tb_bits _ _).1 h1)
    obtain ⟨k, rfl⟩ : ∃ k' : Fin 3, k'.1 = k := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    obtain ⟨r1, r2⟩ := patch_side T hT k
    rw [← hn, r2] at h2 h3
    have iw : InWin {s | s ∈ C} (0, 0) 0 T := by
      rcases hS _ h2 with q | ⟨T', hT', k', q⟩
      · refine .seed T (near_iff.2 hT) (mem_ring.2 ⟨k, codeS_inj r1 (by decide +kernel) (q.trans w0_eq.symm)⟩)
      · have e := codeS_inj (patch_side T' (near_iff.1 hT'.near) k').1 r1 q
        refine .pass T' T (ring3 T k) hT' (mem_ring.2 ⟨k', e⟩) (fun c => ?_) (mem_ring.2 ⟨k, rfl⟩) (near_iff.2 hT)
        rw [(hM _).2 ⟨_, c, rfl⟩] at h3; cases h3
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨T, iw, hn⟩
    · refine chkB_sound rC hM l _ (fun x hx => ?_) h4 x hx
      rcases (tb_or _ _ _).1 hx with q | q
      · exact hS x q
      · obtain ⟨k, hk⟩ := (tb_m3 _ _).1 q
        exact Or.inr ⟨T, iw, k, by rw [← (patch_side T hT k).2, hn]; exact hk⟩
theorem win_codes (rC : ∀ s ∈ C, rs s = true) (hM : ∀ x, tb M x = true ↔ ∃ s ∈ C, codeS s = x) {X : List Win.Tri} (hX : ∀ T, T ∈ X ↔ InWin {s | s ∈ C} (0, 0) 0 T) {B : List ℕ} (h1 : tb M w0 = false)
    (h2 : chkB M (2 ^ w0) B = true) (h3 : chkC M (2 ^ w0 ||| m3B B) (bits B) = true) (n : ℕ) : tb (bits B) n = true ↔ ∃ T ∈ X, codeT T = n := by
  rw [tb_bits]
  constructor
  · intro h
    obtain ⟨T, a, b⟩ := chkB_sound rC hM B _ (fun x hx => Or.inl ((tb_pow _ _).1 hx).symm) h2 n h
    exact ⟨T, (hX T).2 a, b⟩
  · rintro ⟨T, hT, rfl⟩
    have step : ∀ T ∈ patch 0, ∀ k : Fin 3, ¬ tb M (codeS (ring3 T k)) = true → tb (2 ^ w0 ||| m3B B) (codeS (ring3 T k)) = true → codeT T ∈ B := fun T hT k a b => by
      have := List.all_eq_true.1 h3 _ (patch_code T hT)
      rw [Bool.or_eq_true, tb_bits] at this
      refine this.resolve_right fun q => ?_
      have := List.all_eq_true.1 q _ (mem3 k)
      rw [(patch_side T hT k).2, b] at this
      simp only [Bool.not_true, Bool.or_false] at this; exact a this
    have w := (hX T).1 hT
    clear hT
    induction w with
    | seed T a b =>
      obtain ⟨k, hk⟩ := mem_ring.1 b
      refine step T (near_iff.1 a) k ?_ ((tb_or _ _ _).2 (Or.inl ?_)) <;> rw [hk, w0_eq]
      · rw [h1]; decide
      · exact (tb_pow _ _).2 rfl
    | pass T T' s w a b c e ih =>
      obtain ⟨k, hk⟩ := mem_ring.1 a; obtain ⟨k', hk'⟩ := mem_ring.1 c
      have rT := patch_side T (near_iff.1 w.near) k
      refine step T' (near_iff.1 e) k' (fun q => ?_) ((tb_or _ _ _).2 (Or.inr ((tb_m3B _ _).2 ⟨_, ih, k, ?_⟩)))
      · obtain ⟨t, t1, t2⟩ := (hM _).1 q
        rw [hk'] at t2
        have := codeS_inj (rC t t1) (by rw [← hk]; exact rT.1) t2
        rw [this] at t1; exact b t1
      · rw [rT.2, hk, hk']
end
theorem pos_of {X : List Win.Tri} {C C' : List Win.Step} (nd : X.Nodup) (pt : ∀ T ∈ X, T ∈ patch 0) (i0 : Fin X.length) (rC : ∀ s ∈ C', rs s = true) (sub : ∀ s ∈ C, s ∈ C') (hw : ∀ h, Leg X C h → side X h ∉ C') {M TB : ℕ}
    (hM : ∀ x, tb M x = true ↔ ∃ s ∈ C', codeS s = x) (hT : ∀ n, tb TB n = true ↔ ∃ T ∈ X, codeT T = n) {Es : List (List ℕ)} (h : chkZ M TB Es = true) {hf : Fintype ({h // Leg X C h} → Fin 3)} :
    Psd (form X C C') ∧ ∀ v, qf (form X C C') v = 0 → v = 0 := by
  obtain ⟨cd, hcd⟩ : ∃ cd : Fin X.length → ℕ, cd = fun i => codeT (X.get i) := ⟨_, rfl⟩
  have pX : ∀ i, X.get i ∈ patch 0 := fun i => pt _ (List.get_mem _ _)
  have sS : ∀ p : Half X, sd cd p = codeS (side X p) := fun p => by rw [hcd]; exact (patch_side _ (pX p.1) p.2).2
  have sR : ∀ p : Half X, rs (side X p) = true := fun p => (patch_side _ (pX p.1) p.2).1
  have inj : Function.Injective cd := fun i j e => by rw [hcd] at e; exact List.nodup_iff_injective_get.1 nd (patch_inj (pX i) (pX j) e)
  have sE : ∀ p q : Half X, sd cd p = sd cd q ↔ side X p = side X q := fun p q => by rw [sS, sS]; exact ⟨codeS_inj (sR p) (sR q), fun e => by rw [e]⟩
  have mP : ∀ i, cd i ∈ PC := fun i => by rw [hcd]; exact patch_code _ (pX i)
  have two : Two cd := fun p q s a b c d => by
    rcases opp_spec (mP p.1) (mP q.1) p.2 q.2 a with ⟨e, e'⟩ | e
    · exact absurd (Prod.ext (inj e) e') c
    rcases opp_spec (mP p.1) (mP s.1) p.2 s.2 b with ⟨e1, e'⟩ | e1
    · exact absurd (Prod.ext (inj e1) e') d
    have l1 := q.2.isLt; have l2 := s.2.isLt
    exact Prod.ext (inj (by omega)) (Fin.ext (by omega))
  have hMs : ∀ p : Half X, tb M (sd cd p) = true ↔ side X p ∈ C' := fun p => by
    rw [hM, sS]; exact ⟨fun ⟨s, a, b⟩ => by rw [← codeS_inj (rC s a) (sR p) b]; exact a, fun a => ⟨_, a, rfl⟩⟩
  simp only [chkZ, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨z1, z2⟩, z3⟩ := h
  have zn := (chkN_sound _ _ z1).1
  have memZ : ∀ n, n ∈ Es.flatten.map en ↔ ∃ i, cd i = n := fun n => by
    rw [← tb_bits, z2, hT, hcd]
    constructor
    · rintro ⟨T, a, b⟩; obtain ⟨i, hi⟩ := List.mem_iff_get.1 a; exact ⟨i, by simp only [hi]; exact b⟩
    · rintro ⟨i, b⟩; exact ⟨_, List.get_mem _ _, b⟩
  haveI : Nonempty (Fin X.length) := ⟨i0⟩
  have hg : ∀ n ∈ Es.flatten.map en, cd (Function.invFun cd n) = n := fun n hn => Function.invFun_eq ((memZ n).1 hn)
  have hg' : ∀ e ∈ Es.flatten, cd (Function.invFun cd (en e)) = en e := fun e he => hg _ (List.mem_map_of_mem he)
  obtain ⟨L0, hL0⟩ : ∃ L0 : List (Fin X.length), L0 = Es.flatten.map fun e => Function.invFun cd (en e) := ⟨_, rfl⟩
  have hL1 : L0 = (Es.flatten.map en).map (Function.invFun cd) := by rw [hL0, List.map_map]; rfl
  have nd0 : L0.Nodup := by
    rw [hL1]; exact zn.map_on fun x hx y hy e => by rw [← hg x hx, ← hg y hy, e]
  have all0 : ∀ i, i ∈ L0 := fun i => by
    have a := (memZ (cd i)).2 ⟨i, rfl⟩
    rw [hL1]; exact List.mem_map.2 ⟨_, a, inj (hg _ a)⟩
  have G := chkL_sound (M := M) two nd0 (g := Function.invFun cd) Es 0 [] (by rw [hL0]; rfl) hg' (fun x => by simp [tb]) z3
  rw [← hL0] at G
  have bond : ∀ h h' : Half X, h ≠ h' → side X h = side X h' → side X h ∉ C' → kap cd M L0 h.1 h.2 = .att h'.1 h'.2 ∨ kap cd M L0 h'.1 h'.2 = .att h.1 h.2 := fun h h' ne e nc => by
    have e' : sd cd (h.1, h.2) = sd cd (h'.1, h'.2) := (sE h h').2 e
    have n1 : ¬ tb M (sd cd (h.1, h.2)) = true := fun q => nc ((hMs h).1 q)
    have n : h.1 ≠ h'.1 := fun q => ne (Prod.ext q (patch_own _ (pX h.1) _ _ (by
      have : side X h = side X (h.1, h'.2) := by rw [e, q]
      exact this)))
    rcases lt_trichotomy (L0.idxOf h.1) (L0.idxOf h'.1) with q | q | q
    · exact Or.inr (kap_mk two (by rw [← e']; exact n1) e' q)
    · refine absurd ?_ n
      have a1 := List.getElem_idxOf (List.idxOf_lt_length_iff.2 (all0 h.1)); have a2 := List.getElem_idxOf (List.idxOf_lt_length_iff.2 (all0 h'.1))
      simp only [q] at a1; exact a1.symm.trans a2
    · exact Or.inl (kap_mk two n1 e'.symm q)
  refine form_pos (κ := kap cd M L0) ⟨fun i k => kap_cut.trans (hMs (i, k)), kap_K1 two, kap_K2 two, kap_K3, fun j k i l h => (sE _ _).1 (kap_att h).2.1, bond, fun h => ⟨fun l => ⟨?_, ?_⟩, fun ⟨o, a⟩ => ?_⟩⟩ G nd0 all0 (kap_pairwise nd0)
  · refine kap_out.2 ⟨fun q => hw h l ((hMs h).1 q), fun p hp q => ?_⟩
    have := l.2 p ((sE _ _).1 hp); rw [this] at q; exact lt_irrefl _ q
  · intro j k a
    have := l.2 (j, k) ((sE _ _).1 (kap_att a).2.1).symm
    exact kap_K3 _ _ _ _ a (congrArg Prod.fst this).symm
  · have nc : side X h ∉ C' := fun c => (kap_out.1 o).1 ((hMs h).2 c)
    refine ⟨fun c => nc (sub _ c), fun h' e => ?_⟩
    by_contra ne
    rcases bond h h' (Ne.symm ne) e.symm nc with q | q
    · rw [o] at q; cases q
    · exact a _ _ q
theorem cert_of_pos' {n : Type} {hf : Fintype n} {P W : n → n → ℝ} (p : Psd P ∧ ∀ v, qf P v = 0 → v = 0) (w : Psd W ∧ ∀ v, qf W v = 0 → v = 0) : ∃ f, f < 1 ∧ Cert P W f := cert_of_pos p.1 p.2 w.1 w.2
theorem wide_of {A B : List ℕ} {j : ℕ} {X : List Win.Tri} (hX : IsWide A B j X) {b e e' : ℕ} (h : chkW (wide A B j (0, 0) 0) b e e' = true) : ∃ f, f < 1 ∧ WideCert A B j X f := by
  simp only [chkW, chkV, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨rC, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have rC := List.all_eq_true.1 rC
  have hM : ∀ x, tb (bits ((wide A B j (0, 0) 0).map codeS)) x = true ↔ ∃ s ∈ wide A B j (0, 0) 0, codeS s = x := fun x => by rw [tb_bits, List.mem_map]
  have hT := win_codes rC hM hX.2 h1 h2 h3
  have pt : ∀ T ∈ X, T ∈ patch 0 := fun T hT => near_iff.1 ((hX.2 T).1 hT).near
  have m1 : ((0, 0), true) ∈ X := (hX.2 _).2 (.seed _ (near_iff.2 (by decide +kernel)) (by decide +kernel))
  have m2 : ((1, -1), false) ∈ X := (hX.2 _).2 (.seed _ (near_iff.2 (by decide +kernel)) (by decide +kernel))
  obtain ⟨i1, e1⟩ := List.mem_iff_get.1 m1
  obtain ⟨i2, e2⟩ := List.mem_iff_get.1 m2
  have s1 : side X (i1, 0) = Win.stp (0, 0) 0 := by unfold side; rw [e1]; show ring3 ((0, 0), true) 0 = _; decide +kernel
  have s2 : side X (i2, 1) = Win.stp (0, 0) 0 := by unfold side; rw [e2]; show ring3 ((1, -1), false) 1 = _; decide +kernel
  unfold WideCert
  refine cert_of_pos' (pos_of hX.1 pt i1 rC (fun _ h => h) (fun _ l => l.1) hM hT h4) ?_
  refine pos_of (C := wide A B j (0, 0) 0) (C' := Win.stp (0, 0) 0 :: wide A B j (0, 0) 0) hX.1 pt i1 (fun s hs => (List.mem_cons.1 hs).elim (fun e => by rw [e]; decide +kernel) (rC s)) (fun _ h => List.mem_cons_of_mem _ h)
    (fun h l q => (List.mem_cons.1 q).elim (fun q => by
      have a1 := l.2 (i1, 0) (s1.trans q.symm); have a2 := l.2 (i2, 1) (s2.trans q.symm)
      exact absurd (congrArg Prod.snd (a1.trans a2.symm)) (show ¬ (0 : Fin 3) = 1 by decide)) l.1)
    (M := 2 ^ w0 ||| bits ((wide A B j (0, 0) 0).map codeS)) (fun x => by
      rw [tb_or, hM, tb_pow, ← w0_eq]; simp only [List.mem_cons, exists_eq_or_imp]) hT h5
def BL : List (List ℕ) := [[], [0], [1], [2], [4], [5], [0, 1], [0, 2], [0, 4], [0, 5], [1, 2], [1, 4], [1, 5], [2, 4], [2, 5], [4, 5], [0, 1, 2], [0, 1, 4], [0, 1, 5], [0, 2, 4], [0, 2, 5], [0, 4, 5], [1, 2, 4], [1, 2, 5], [1, 4, 5], [2, 4, 5], [0, 1, 2, 4], [0, 1, 2, 5], [0, 1, 4, 5], [0, 2, 4, 5], [1, 2, 4, 5], [0, 1, 2, 4, 5]]
def WS : List (List ℕ × ℕ) := BL.flatMap fun B => [(B, 0), (B, 1), (B, 2)]
def run (A : List ℕ) (T : List (ℕ × ℕ × ℕ)) : List (List ℕ × ℕ) → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | w :: ws, i :: l => chkW (wide A w.1 w.2 (0, 0) 0) (T.getD i (0, 0, 0)).1 (T.getD i (0, 0, 0)).2.1 (T.getD i (0, 0, 0)).2.2 && run A T ws l
theorem run_sound {A : List ℕ} {T : List (ℕ × ℕ × ℕ)} : ∀ (ws : List (List ℕ × ℕ)) (l : List ℕ), run A T ws l = true → ∀ w ∈ ws, ∃ b e e', chkW (wide A w.1 w.2 (0, 0) 0) b e e' = true
  | [], _, _ => by simp
  | _ :: _, [], h => by simp [run] at h
  | w :: ws, i :: l, h => by
    simp only [run, Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, _, _, h.1⟩
    · exact run_sound ws l h.2 x hx
theorem of_run {A : List ℕ} {T : List (ℕ × ℕ × ℕ)} {l : List ℕ} (h : run A T WS l = true) {B : List ℕ} (hB : B ∈ [0, 1, 2, 4, 5].sublists) {j : ℕ} (hj : j < 3) {X : List Win.Tri} (hX : IsWide A B j X) : ∃ f, f < 1 ∧ WideCert A B j X f := by
  have hB : B ∈ BL := (by decide +kernel : ∀ B ∈ [0, 1, 2, 4, 5].sublists, B ∈ BL) B hB
  obtain ⟨b, e, e', q⟩ := run_sound _ _ h (B, j) (List.mem_flatMap.2 ⟨B, hB, by interval_cases j <;> simp⟩)
  exact wide_of hX q
/-- CONTROLS: nothing cut, and a damaged row, are refused -/
theorem control_empty : chkL 0 0 [[2 * (9 * 273 + 3 * 0 + 1) + 1]] = false := by decide +kernel
end KagomeFront.Ear
#print axioms KagomeFront.Ear.wide_of
