import GMR.Main

/-! Red control: a check that accepts everything shows nothing. Statements are repeated word for word and must be accepted (`accepted_...`), and with one
sign, one hypothesis or the average changed and must be refused (`refused_...`). `build.sh` looks for exactly this. -/

open GMR

-- The definitions are sealed here, so that a refusal is a difference of two statements and not a computation that was given up.
attribute [local irreducible] conductanceEqual conductanceIndep conductance3D stackT

namespace accepted_equal
theorem t {A B : Scatterer} (hA : A.Unitary) (hB : B.Unitary) (mA : A.Mirror) (mB : B.Mirror) (tA : A.t ≠ 0) (tB : B.t ≠ 0)
    (hab : ‖A.r‖ ≠ ‖B.r‖) (N : ℕ) (hN : 2 ≤ N) : conductanceEqual A B alternating N < conductanceEqual A B parallel N :=
  gap_pos hA hB mA mB tA tB hab hN
end accepted_equal

namespace refused_order
theorem t {A B : Scatterer} (hA : A.Unitary) (hB : B.Unitary) (mA : A.Mirror) (mB : B.Mirror) (tA : A.t ≠ 0) (tB : B.t ≠ 0)
    (hab : ‖A.r‖ ≠ ‖B.r‖) (N : ℕ) (hN : 2 ≤ N) : conductanceEqual A B parallel N < conductanceEqual A B alternating N :=
  gap_pos hA hB mA mB tA tB hab hN
end refused_order

namespace refused_no_average
theorem t {A B : Scatterer} (hA : A.Unitary) (hB : B.Unitary) (mA : A.Mirror) (mB : B.Mirror) (tA : A.t ≠ 0) (tB : B.t ≠ 0)
    (hab : ‖A.r‖ ≠ ‖B.r‖) (N : ℕ) (hN : 2 ≤ N) (u : ℂ) (hu : ‖u‖ = 1) :
    ∑ s : Bool, stackT (seen A B alternating s) (fun _ => u) N < ∑ s : Bool, stackT (seen A B parallel s) (fun _ => u) N :=
  gap_pos hA hB mA mB tA tB hab hN
end refused_no_average

namespace refused_one_layer
theorem t {A B : Scatterer} (hA : A.Unitary) (hB : B.Unitary) (mA : A.Mirror) (mB : B.Mirror) (tA : A.t ≠ 0) (tB : B.t ≠ 0)
    (hab : ‖A.r‖ ≠ ‖B.r‖) (N : ℕ) (hN : 1 ≤ N) : conductanceEqual A B alternating N < conductanceEqual A B parallel N :=
  gap_pos hA hB mA mB tA tB hab hN
end refused_one_layer

namespace accepted_independent
theorem t {A B : Scatterer} (hA : A.Unitary) (hB : B.Unitary) (tA : A.t ≠ 0) (tB : B.t ≠ 0) (hAB : A.transmission ≠ B.transmission)
    (m : ℕ → Bool) {N : ℕ} (hN : Even N) (h0 : 0 < flipped m N) (h1 : flipped m N < N) :
    conductanceIndep A B m N < conductanceIndep A B parallel N :=
  independent_spacers_strict hA hB tA tB hAB m hN h0 h1
end accepted_independent

namespace refused_odd
theorem t {A B : Scatterer} (hA : A.Unitary) (hB : B.Unitary) (tA : A.t ≠ 0) (tB : B.t ≠ 0) (hAB : A.transmission ≠ B.transmission)
    (m : ℕ → Bool) {N : ℕ} (hN : Odd N) (h0 : 0 < flipped m N) (h1 : flipped m N < N) :
    conductanceIndep A B m N < conductanceIndep A B parallel N :=
  independent_spacers_strict hA hB tA tB hAB m hN h0 h1
end refused_odd

namespace refused_every_thickness
theorem t {kF : ℝ} {A B : ℝ × ℝ → Scatterer} (mA : MeasurableLayer A) (mB : MeasurableLayer B)
    (hA : ∀ k ∈ fermiDisc kF, (A k).Unitary) (hB : ∀ k ∈ fermiDisc kF, (B k).Unitary)
    (sA : ∀ k ∈ fermiDisc kF, (A k).Mirror) (sB : ∀ k ∈ fermiDisc kF, (B k).Mirror)
    (hdiff : MeasureTheory.volume {k ∈ fermiDisc kF | (A k).transmission ≠ (B k).transmission} ≠ 0) {N : ℕ} (hN : 2 ≤ N) :
    ∀ D : ℝ, conductance3D kF A B alternating (fun _ => D) N < conductance3D kF A B parallel (fun _ => D) N :=
  giant_magnetoresistance_equal mA mB hA hB sA sB hdiff hN
end refused_every_thickness
