module

public import Mathlib

@[expose] public section

/-!
# The best constant for the Riesz projections onto positive and negative frequencies

For `1 < p < 2` and `0 < s`, the best constant in `‖(|P₊ f|^s + |P₋ f|^s)^(1/s)‖_p ≤ C ‖f‖_p` on `L^p` of the circle is
`K(p,s)^(1/p)`, where `K(p,s)` is an explicit maximum over one or two states `(r,t)` in `[0,1] × [0,π]`.
-/

open MeasureTheory AddCircle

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

/-! ### The theorems -/

variable {p s : ℝ}

/-- **The two projections.** For `1 < p < 2`, every `f` in `L^p` of the circle is `g + h` with `g` and `h` in `L^p`,
`g` with frequencies `n ≥ 0` only and `h` with frequencies `n < 0` only. -/
theorem exists_isSplit (hp : 1 < p) (hp2 : p < 2) {f : UnitAddCircle → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) haarAddCircle) :
    ∃ g h : UnitAddCircle → ℂ, MemLp g (ENNReal.ofReal p) haarAddCircle ∧
      MemLp h (ENNReal.ofReal p) haarAddCircle ∧ IsSplit f g h := by
  sorry

/-- The functions `g = P₊ f` and `h = P₋ f` are determined by `f` almost everywhere. -/
theorem isSplit_unique {f g h g' h' : UnitAddCircle → ℂ}
    (hg : Integrable g haarAddCircle) (hh : Integrable h haarAddCircle)
    (hg' : Integrable g' haarAddCircle) (hh' : Integrable h' haarAddCircle)
    (H : IsSplit f g h) (H' : IsSplit f g' h') :
    g =ᵐ[haarAddCircle] g' ∧ h =ᵐ[haarAddCircle] h' := by
  sorry

/-- The two suprema in the definition of `K` are suprema of nonempty bounded sets, so `K` is the
genuine maximum of the two suprema. -/
theorem K_wellDefined (hp : 1 < p) (hp2 : p < 2) (hs : 0 < s) :
    (oneSet p s).Nonempty ∧ BddAbove (oneSet p s) ∧ (twoSet p s).Nonempty ∧ BddAbove (twoSet p s) := by
  sorry

/-- The first supremum is a maximum: it is attained at a state with `B = 0`. -/
theorem oneSet_isGreatest (hp : 1 < p) (hp2 : p < 2) (hs : 0 < s) :
    IsGreatest (oneSet p s) (sSup (oneSet p s)) := by
  sorry

/-- **The two-phase formula.** For `1 < p < 2` and `0 < s`, the best constant in
`‖(|P₊ f|^s + |P₋ f|^s)^(1/s)‖_p ≤ C ‖f‖_p`, for all `f` in `L^p` of the circle, is `K(p,s)^(1/p)`. -/
theorem isLeast_constant (hp : 1 < p) (hp2 : p < 2) (hs : 0 < s) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ f g h : UnitAddCircle → ℂ,
      MemLp f (ENNReal.ofReal p) haarAddCircle → MemLp g (ENNReal.ofReal p) haarAddCircle →
      MemLp h (ENNReal.ofReal p) haarAddCircle → IsSplit f g h →
      eLpNorm (fun x => (‖g x‖ ^ s + ‖h x‖ ^ s) ^ (1 / s)) (ENNReal.ofReal p) haarAddCircle ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) haarAddCircle}
      (K p s ^ (1 / p)) := by
  sorry

end RieszTwoPhase
