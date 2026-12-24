import RepulsiveElectrons
/-!
Control: the kernel of Lean gets the proof of the theorem together with the unchanged statement and with changed statements.  It has to accept the unchanged ones and to refuse the changed ones.
A refusal shows that the changed statement is a DIFFERENT statement; it does not show that it is false.  Changes inside the Hamiltonian (repulsion, other signs) are not here: comparing two different Hamiltonians the kernel runs out of time, which decides nothing.  `lam = 0` and fields above `2π` are treated by a theorem: `RepulsiveElectrons.comparison`.
-/
open Lean Elab Command
open scoped Matrix Real
noncomputable section
namespace Ctl
open RepulsiveElectrons
variable {n : ℕ} [NeZero n]

/-- `NoFluxBelow` with another field `F g lam`. -/
def Below (F : ℝ → ℝ → ℝ) (W : ∀ (n : ℕ) [NeZero n], ℝ → (Bond n → ℝ) → ℝ) : Prop := ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam g h : ℝ, 0 < lam → lam ≤ lam₀ → 0 < g → |h| < F g lam →
  ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n → IsMinimiser (W n lam) g h 0 0 ∧ ∀ A B, IsMinimiser (W n lam) g h A B → ∀ p, B p = 0
def F2 (g lam : ℝ) : ℝ := 1 / (1 / π + 10 ^ 2 * π / (g ^ 2 * lam ^ 2))
def Fpi (g lam : ℝ) : ℝ := 1 / (1 / (2 * π) + 10 ^ 5 * π / (g ^ 2 * lam ^ 2))
/-- `B` modulo `2π` in the place of `4π`. -/
def IsField2 (A B : Bond n → ℝ) : Prop :=
  (∀ x ρ, ∃ k : ℤ, B (x, ρ) = A (x, ρ + 1) + A (next x (ρ + 1), ρ + 2) - A (next x (ρ + 2), ρ + 1) - A (x, ρ + 2) + 2 * π * k) ∧ ∀ x, ∑ ρ, (B (next x ρ, ρ) - B (x, ρ)) = 0
def IsMin2 (W : (Bond n → ℝ) → ℝ) (g h : ℝ) (A B : Bond n → ℝ) : Prop := IsField2 A B ∧ ∀ A' B', IsField2 A' B' → G W g h A B ≤ G W g h A' B'
def Below2 (W : ∀ (n : ℕ) [NeZero n], ℝ → (Bond n → ℝ) → ℝ) : Prop := ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam g h : ℝ, 0 < lam → lam ≤ lam₀ → 0 < g → |h| < 1 / (1 / π + 10 ^ 5 * π / (g ^ 2 * lam ^ 2)) →
  ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n → IsMin2 (W n lam) g h 0 0 ∧ ∀ A B, IsMin2 (W n lam) g h A B → ∀ p, B p = 0
/-- The lowest energy with four electrons per cluster. -/
def ETwo (n : ℕ) [NeZero n] (lam : ℝ) (A : Bond n → ℝ) : ℝ :=
  sInf {e : ℝ | ∃ ψ : State n, ψ ≠ 0 ∧ (∀ ξ, ψ ξ ≠ 0 → ξ.card = 4 * (2 * n) ^ 3) ∧ H lam A *ᵥ ψ = (e : ℂ) • ψ}

theorem all : NoFluxBelow E := statement.1
theorem half : NoFluxBelow Ehalf := statement.2
abbrev C0 := NoFluxBelow E
abbrev C1 := Below F2 E
abbrev C2 := Below Fpi E
abbrev C3 := Below2 E
abbrev D0 := NoFluxBelow Ehalf
abbrev D1 := Below F2 Ehalf
abbrev D2 := NoFluxBelow ETwo
abbrev D3 := Below2 Ehalf
end Ctl
end
def try1 (what : String) (thm stmt : Name) : CommandElabM Unit := do
  let r : Option String ← liftCoreM <| do
    try
      addDecl (.thmDecl { name := stmt ++ `ctl, levelParams := [], type := .const stmt [], value := .const thm [] })
      return none
    catch ex => return some (← ex.toMessageData.toString)
  match r with
  | none => logInfo m!"CTRL {what}: ACCEPTED"
  -- only a type mismatch counts: a kernel that runs out of time has decided nothing
  | some e => logInfo m!"CTRL {what}: {if (e.splitOn "type mismatch").length > 1 then "REFUSED" else "UNDECIDED"}: {((e.take 100).toString.replace "\n" " ")}"
set_option Elab.async false
set_option maxHeartbeats 600000
run_cmd try1 "all, unchanged" ``Ctl.all ``Ctl.C0
run_cmd try1 "half filling, unchanged" ``Ctl.half ``Ctl.D0
run_cmd try1 "10^5 becomes 10^2" ``Ctl.all ``Ctl.C1
run_cmd try1 "2 pi in the place of the first pi" ``Ctl.all ``Ctl.C2
run_cmd try1 "B modulo 2 pi" ``Ctl.all ``Ctl.C3
run_cmd try1 "half filling: 10^5 becomes 10^2" ``Ctl.half ``Ctl.D1
run_cmd try1 "half filling: B modulo 2 pi" ``Ctl.half ``Ctl.D3
run_cmd try1 "half filling: four electrons per cluster" ``Ctl.half ``Ctl.D2
