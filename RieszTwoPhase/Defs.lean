module

public import Mathlib

@[expose] public section

/-! # Definitions: the state functions and the constant -/

open MeasureTheory

namespace RieszTwoPhase

/-- `N(r) = (1 + r^s)^(p/s)`. -/
noncomputable def N (p s r : ℝ) : ℝ := (1 + r ^ s) ^ (p / s)

/-- `D(r,t) = (1 + r^2 + 2 r cos t)^(p/2)`. -/
noncomputable def D (p r t : ℝ) : ℝ := (1 + r ^ 2 + 2 * r * Real.cos t) ^ (p / 2)

/-- `B(r,t) = r^(p/2) cos (p t / 2)`. -/
noncomputable def B (p r t : ℝ) : ℝ := r ^ (p / 2) * Real.cos (p / 2 * t)

/-- The quotients `N/D` at the states with `B = 0`. -/
def oneSet (p s : ℝ) : Set ℝ :=
  {x | ∃ r t : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ 0 ≤ t ∧ t ≤ Real.pi ∧ B p r t = 0 ∧ x = N p s r / D p r t}

/-- The two-state quotients, with the angles on the two sides of `π/p`. -/
def twoSet (p s : ℝ) : Set ℝ :=
  {x | ∃ r₁ r₂ a b : ℝ, 0 < r₁ ∧ r₁ ≤ 1 ∧ 0 < r₂ ∧ r₂ ≤ 1 ∧
    0 ≤ a ∧ a < Real.pi / p ∧ Real.pi / p < b ∧ b ≤ Real.pi ∧
    x = (-B p r₂ b * N p s r₁ + B p r₁ a * N p s r₂) /
        (-B p r₂ b * D p r₁ a + B p r₁ a * D p r₂ b)}

/-- The maximum of the one-state and the two-state supremum. -/
noncomputable def K (p s : ℝ) : ℝ := max (sSup (oneSet p s)) (sSup (twoSet p s))

/-- `f = g + h`, where `g` has only frequencies `n ≥ 0` and `h` only frequencies `n < 0`:
`g = P₊ f` and `h = P₋ f`. -/
structure IsSplit (f g h : UnitAddCircle → ℂ) : Prop where
  add : f =ᵐ[AddCircle.haarAddCircle] g + h
  nonneg : ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff g n = 0
  neg : ∀ n : ℤ, 0 ≤ n → AddCircle.fourierCoeff h n = 0

end RieszTwoPhase
