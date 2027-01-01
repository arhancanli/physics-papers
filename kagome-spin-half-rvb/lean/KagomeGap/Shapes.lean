import KagomeGap.CutBound
import KagomeGap.ValLo

/-! **Where the constant of Lemma 3.3 (iii) comes from**: eight shapes of one to four whole tiles around the step `e` of `K'`. `frame`: for every step of `K'` that is not
the first one a shape inside `B` contains both triangles at `e` and has a cut leg, or contains all cut steps. Coordinates: columns and rows of tiles. -/

namespace KagomeGap.Kagome
open Finset

/-- the tiles `(c + q.1, n + q.2)`, `q ∈ Q` -/
def TQ (m : Bool) (c n : ℕ) (Q : List (ℕ × ℕ)) : Finset Tri := Q.toFinset.biUnion fun q => board m (c + q.1) 1 (n + q.2) 1

theorem mem_TQ {m : Bool} {c n : ℕ} {Q : List (ℕ × ℕ)} {t : Tri} :
    t ∈ TQ m c n Q ↔ ∃ q ∈ Q, col (trT m t) = (c : ℤ) + (q.1 : ℤ) ∧ row (trT m t) = (n : ℤ) + (q.2 : ℤ) := by
  unfold TQ; rw [mem_biUnion]
  constructor
  · rintro ⟨q, hq, ht⟩
    rw [mem_board] at ht; push_cast at ht
    exact ⟨q, List.mem_toFinset.1 hq, by omega, by omega⟩
  · rintro ⟨q, hq, h1, h2⟩
    refine ⟨q, List.mem_toFinset.2 hq, ?_⟩
    rw [mem_board]; push_cast; omega

theorem TQ_shift (m : Bool) (c n : ℕ) (Q : List (ℕ × ℕ)) : ∃ z, TQ m c n Q = shift z (TQ m 0 0 Q) := by
  cases m
  · refine ⟨((c : ℤ) - n, c + 2 * n), ?_⟩
    unfold TQ; rw [shift, biUnion_image]
    refine biUnion_congr rfl fun q _ => ?_
    change shift _ _ = shift _ (shift _ _)
    rw [shift_shift]; congr 1
    exact Prod.ext (by push_cast; ring_nf; simp; ring) (by push_cast; ring_nf; simp; ring)
  · refine ⟨((n : ℤ) - c, n + 2 * c), ?_⟩
    unfold TQ; rw [shift, biUnion_image]
    refine biUnion_congr rfl fun q _ => ?_
    change shift _ _ = shift _ (shift _ _)
    rw [shift_shift]; congr 1
    exact Prod.ext (by push_cast; ring_nf; simp; ring) (by push_cast; ring_nf; simp; ring)

def shapes : List (List (ℕ × ℕ)) := [[(1, 0)], [(1, 0), (1, 1)], [(1, 0), (2, 0), (1, 1)], [(1, 0), (1, 1), (2, 1), (1, 2)], [(1, 0), (1, 1), (0, 2), (1, 2)],
  [(2, 0), (2, 1)], [(0, 0), (0, 1)]]

theorem inj_one (m : Bool) (q : ℕ × ℕ) : Inj (TQ m 0 0 [q]) := by
  have : TQ m 0 0 [q] = board m (0 + q.1) 1 (0 + q.2) 1 := by unfold TQ; simp
  rw [this]; exact inj_board le_rfl le_rfl
theorem inj_cons {m : Bool} {q : ℕ × ℕ} {Q : List (ℕ × ℕ)} (hQ : Inj (TQ m 0 0 Q)) (d : Disjoint (TQ m 0 0 Q) (TQ m 0 0 [q]))
    (s : (sh (TQ m 0 0 Q) (TQ m 0 0 [q])).Nonempty) : Inj (TQ m 0 0 (q :: Q)) := by
  obtain ⟨s, hs⟩ := s
  have e : TQ m 0 0 (q :: Q) = TQ m 0 0 Q ∪ TQ m 0 0 [q] := by
    ext t
    rw [mem_union, mem_TQ, mem_TQ, mem_TQ]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    exact or_comm
  rw [e]; exact inj_glue d hQ (inj_one m q) hs

theorem inj_TQ (m : Bool) : ∀ Q ∈ shapes, Inj (TQ m 0 0 Q) := by
  intro Q hQ
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hQ
  rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact inj_one m _
  · refine inj_cons (inj_one m _) ?_ ?_ <;> cases m <;> decide +kernel
  · refine inj_cons (inj_cons (inj_one m _) ?_ ?_) ?_ ?_ <;> cases m <;> decide +kernel
  · refine inj_cons (inj_cons (inj_cons (inj_one m _) ?_ ?_) ?_ ?_) ?_ ?_ <;> cases m <;> decide +kernel
  · refine inj_cons (inj_cons (inj_cons (inj_one m _) ?_ ?_) ?_ ?_) ?_ ?_ <;> cases m <;> decide +kernel
  · refine inj_cons (inj_one m _) ?_ ?_ <;> cases m <;> decide +kernel
  · refine inj_cons (inj_one m _) ?_ ?_ <;> cases m <;> decide +kernel

#print axioms inj_TQ
end KagomeGap.Kagome
