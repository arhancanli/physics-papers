import KagomeGap.BothRaw
import KagomeGap.WinAll

/-! **The list of premises without `LocalC`**: `local_C` (WinAll.lean) is used. -/

namespace KagomeGap.Join
open KagomeFront Finset

/-- **the same list without `LocalC`**: three finite certificates (trees, `Certificate`, `Ears`), the fields of the walk (`LegalisesG`, `LeftW`) and the start cell (`StartC`) are left as premises -/
theorem gap_of_start_raw {l : ℕ} {w : ℤ} (hl : 1 ≤ l) (tA : KagomeFront.BeginningsK) (cert : Certificate) (ears : Ears) (hL : LegalisesG Pic.Gen.lA QLow) (A : LeftW Pic.Gen.lA)
    (start : StartC (RatRaw Kagome.rPaper) depC (Kagome.val l Kagome.rPaper) w) : Kagome.GapOnParallelograms :=
  gap_of_fields_raw hl tA cert ears hL A local_C start
#print axioms gap_of_start_raw
end KagomeGap.Join
