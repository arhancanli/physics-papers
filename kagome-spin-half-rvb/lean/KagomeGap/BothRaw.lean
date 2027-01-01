import KagomeGap.Both
import KagomeGap.JoinRaw

/-! `gap_of_fields` with `RatRaw`, the ratios of the text, in the place of `RatZ` -/

namespace KagomeGap.Join
open KagomeFront Finset

/-- **THE GAP FROM THE ONE LIST**: three finite certificates (trees, `Certificate`, `Ears`), the fields of the walk (`LegalisesG`, `LeftW`), and two statements about the tensors (`LocalC`, `StartC`) -/
theorem gap_of_fields_raw {l : ℕ} {w : ℤ} (hl : 1 ≤ l) (tA : KagomeFront.BeginningsK) (cert : Certificate) (ears : Ears) (hL : LegalisesG Pic.Gen.lA QLow) (A : LeftW Pic.Gen.lA)
    (loc : LocalC (RatRaw Kagome.rPaper)) (start : StartC (RatRaw Kagome.rPaper) depC (Kagome.val l Kagome.rPaper) w) : Kagome.GapOnParallelograms :=
  join_raw hl (main_part tA cert ears hL A) loc start
#print axioms gap_of_fields_raw
end KagomeGap.Join
