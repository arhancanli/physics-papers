import KagomeGap.FreeVal

/-! **The forms with cut steps** (paper, Section 3, lines "Let B be a finite union of tiles and M a set of steps inside B" and eq. (omega)).
To cut a step means: its two triangles are separated, each of the two ends gets its OWN label and is closed by a positive diagonal functional.
WEIGHTS: here 1 for an end that is used inside, `r` for each of the two spin values of an end that is not; the paper puts 1 on "not used", 67/64 on "used",
with singlets divided by `√2`: the same forms for `r = 64 / (67 √2)`, see ValLo.lean. In this file an end of the step `s` is `(s, b)`, `b = true`: at the triangle that points up.
`q (s, b) = true`: label 0, the spin of this end is used inside (weight 1); `false`: it is used outside (weight `r`), its value is `σ (s, b)`,
so the sum over `σ` is the sum over the labels 1 and 2. A step that is not cut has one spin: `σ (s, true) = σ (s, false)` (`Tied`). -/

namespace KagomeGap.Kagome
open Finset

/-- how often the triangle on the side `b` of `s` uses the spin `s` (0 or 1) -/
def usedEnd {R : Finset Tri} (c : Choice R) (s : Site) (b : Bool) : ℕ :=
  (Finset.univ.filter fun p : ↥R × Fin 3 => p.1.1.up = b ∧ p.1.1.side p.2 = s ∧ ∃ f, c p.1 = some f ∧ f ≠ p.2).card

/-- a covering of `R` with the steps `M` cut: label `l` of the legs, label `q` of the cut ends. Without `M`: `Covers`. -/
def CoversM {R : Finset Tri} (M : Finset Site) (c : Choice R) (l : Label) (q : Site → Bool → Bool) : Prop :=
  ∀ s ∈ sites R, if s ∈ M then ∀ b, usedEnd c s b = (if q s b then 1 else 0) else used c s = if deg R s = 1 ∧ l s ≠ none then 0 else 1

instance {R : Finset Tri} (M : Finset Site) (c : Choice R) (l : Label) (q : Site → Bool → Bool) : Decidable (CoversM M c l q) := by
  unfold CoversM; infer_instance

/-- the amplitude; every triangle reads the spin of its own end -/
def ampM {R : Finset Tri} (c : Choice R) (σ : Site → Bool → Fin 2) : ℤ :=
  ∏ t : ↥R, match c t with
    | none => 1
    | some f => sing (σ (t.1.side (f + 1)) t.1.up) (σ (t.1.side (f + 2)) t.1.up)

/-- `V_R` with the steps `M` cut, at the label `l` of the legs and `q` of the cut ends -/
def VM (R : Finset Tri) (M : Finset Site) (l : Label) (q : Site → Bool → Bool) (σ : Site → Bool → Fin 2) : ℤ :=
  if ∀ s ∈ legs R, l s = none ∨ l s = some (σ s true) then ∑ c : Choice R, if CoversM M c l q then ampM c σ else 0 else 0

/-- the labels of the right parity on the legs of `R` -/
abbrev Lab (R : Finset Tri) := {l : ↥(legs R) → Option (Fin 2) // Even (cnt R (put (legs R) (fun _ => none) l))}
def Lab.ext {R : Finset Tri} (l : Lab R) : Label := put (legs R) (fun _ => none) l.1

/-- a function on the ends of the sites of `R`, continued by `d` -/
def eL {R : Finset Tri} {X : Type*} (d : X) (q : ↥(sites R) × Bool → X) (s : Site) (b : Bool) : X := if h : s ∈ sites R then q (⟨s, h⟩, b) else d

/-- only the steps in `M` are cut -/
def Tied {R : Finset Tri} (M : Finset Site) (q : ↥(sites R) × Bool → Bool) (σ : ↥(sites R) × Bool → Fin 2) : Prop :=
  ∀ s : ↥(sites R), s.1 ∉ M → (∀ b, q (s, b) = true) ∧ σ (s, true) = σ (s, false)
instance {R : Finset Tri} (M : Finset Site) (q : ↥(sites R) × Bool → Bool) (σ : ↥(sites R) × Bool → Fin 2) : Decidable (Tied M q σ) := by
  unfold Tied; infer_instance

/-- the weight `r` for every cut end whose spin is used outside -/
def wgt (r : ℝ) {E : Type*} [Fintype E] (q : E → Bool) : ℝ := ∏ e, if q e then 1 else r

/-- **`Z_x(M) = <x| ρ_R^M |x>`** -/
noncomputable def Z (r : ℝ) (R : Finset Tri) (M : Finset Site) (x : Lab R → ℂ) : ℝ :=
  ∑ q : ↥(sites R) × Bool → Bool, ∑ σ : ↥(sites R) × Bool → Fin 2,
    if Tied M q σ then wgt r q * ‖∑ l, x l * (VM R M l.ext (eL true q) (eL 0 σ) : ℂ)‖ ^ 2 else 0

/-! ### The definitions evaluated on one tile
`Z` for `x = 2 |l₁> + 3 |l₂>`, `l₁`: every leg used outside with spin 1; `l₂`: the legs of the triangles 0 and 2 used inside.
Printed: the integer coefficients of 1, r, r², .. ; the sums run over the same summands as in `Z` (`CoversM`, `ampM`, all `q`, `σ` with `Tied`),
only written as lists. Cut: nothing; `k₁ = ((1,-1), u₂)`; `k₁, k₂ = ((0,0), u₁)`. -/
namespace Ev
def T : Finset Tri := para 1 1
def trl : List Tri := [⟨0, 0, true⟩, ⟨0, 0, false⟩, ⟨-1, 0, true⟩, ⟨0, -1, false⟩, ⟨0, -1, true⟩, ⟨1, -1, false⟩]
def stl : List Site := [⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨-1, 0, 0⟩, ⟨0, -1, 1⟩, ⟨1, -1, 2⟩]
def lgl : List Site := [⟨1, 0, 2⟩, ⟨-1, 1, 0⟩, ⟨-1, 0, 1⟩, ⟨0, -1, 2⟩, ⟨0, -1, 0⟩, ⟨1, -1, 1⟩]
/-- the lists are complete -/
example : trl.toFinset = T ∧ (stl ++ lgl).toFinset = sites T ∧ lgl.toFinset = legs T := by decide +kernel
def chs : List (Choice T) := (List.range 4096).map fun n t =>
  match (n / 4 ^ (trl.idxOf t.1)) % 4 with | 0 => none | k + 1 => some (Fin.ofNat 3 k)
def l₁ : Label := fun _ => some 0
def l₂ : Label := fun s => if s = ⟨1, 0, 2⟩ ∨ s = ⟨-1, 0, 1⟩ then none else some 0
def bits (n : ℕ) : List (List Bool) := (List.range (2 ^ n)).map fun m => (List.range n).map fun k => m / 2 ^ k % 2 = 1
/-- coefficient list of `Z_x(M)` -/
def coef (M : List Site) : List ℤ :=
  let ends := M.flatMap fun s => [(s, true), (s, false)]
  let one := stl.filter fun s => s ∉ M
  let fr : List Site := [⟨1, 0, 2⟩, ⟨-1, 0, 1⟩]
  (bits ends.length).foldl (fun acc qv =>
    let q : Site → Bool → Bool := fun s b => if s ∈ M then qv.getD (ends.idxOf (s, b)) true else true
    let c₁ := chs.filter fun c => decide (CoversM M.toFinset c l₁ q)
    let c₂ := chs.filter fun c => decide (CoversM M.toFinset c l₂ q)
    let w := (bits (ends.length + one.length + 2)).foldl (fun (a : ℤ) sv =>
      let σ : Site → Bool → Fin 2 := fun s b => if s ∈ M then (if sv.getD (ends.idxOf (s, b)) false then 1 else 0)
        else if s ∈ one then (if sv.getD (ends.length + one.idxOf s) false then 1 else 0)
        else if s ∈ fr then (if sv.getD (ends.length + one.length + fr.idxOf s) false then 1 else 0) else 0
      let v₁ := if ∀ s ∈ lgl, l₁ s = none ∨ l₁ s = some (σ s true) then (c₁.map fun c => ampM c σ).sum else 0
      let v₂ := if ∀ s ∈ lgl, l₂ s = none ∨ l₂ s = some (σ s true) then (c₂.map fun c => ampM c σ).sum else 0
      a + (2 * v₁ + 3 * v₂) ^ 2) 0
    acc.modify (qv.count false) (· + w)) (List.replicate (ends.length + 1) 0)
#eval coef []
#eval coef [⟨1, -1, 2⟩]
#eval coef [⟨1, -1, 2⟩, ⟨0, 0, 1⟩]
end Ev
end KagomeGap.Kagome
