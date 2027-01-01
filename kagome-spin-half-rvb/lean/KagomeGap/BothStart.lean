import KagomeGap.BothLocal
import KagomeGap.StartCell
/-! **The list of premises without `StartC`**: `start_C` (StartCell.lean) is used with `l = 1`, `w = 1`. -/
namespace KagomeGap.Join
open KagomeFront Finset
/-- **the same list without `LocalC` and `StartC`**: three finite certificates (trees, `Certificate`, `Ears`) and the fields of the walk (`LegalisesG`, `LeftW`) are left as premises -/
theorem gap_of_walk_raw (tA : KagomeFront.BeginningsK) (cert : Certificate) (ears : Ears) (hL : LegalisesG Pic.Gen.lA QLow) (A : LeftW Pic.Gen.lA) : Kagome.GapOnParallelograms :=
  gap_of_start_raw (l := 1) (w := 1) le_rfl tA cert ears hL A (start_C (by unfold Kagome.rPaper; positivity))
#print axioms gap_of_walk_raw
end KagomeGap.Join
