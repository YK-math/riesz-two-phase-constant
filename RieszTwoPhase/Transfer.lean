module

public import RieszTwoPhase.Circle

@[expose] public section

/-! # Change of variables from the circle to the line -/

open MeasureTheory Set Filter Topology ComplexConjugate Metric

namespace RieszTwoPhase

/-- The point of the circle corresponding to `y`. -/
noncomputable def zp (T y : ℝ) : ℂ := (T + y * Complex.I) / (T - y * Complex.I)

lemma sub_ne (T y : ℝ) (hT : 0 < T) : (T - y * Complex.I : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this; exact hT.ne' this

lemma add_ne (T y : ℝ) (hT : 0 < T) : (T + y * Complex.I : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this; exact hT.ne' this

lemma circleMap_arctan (T y : ℝ) (hT : 0 < T) :
    circleMap 0 1 (2 * Real.pi * (Real.arctan (y / T) / Real.pi)) = zp T y := by
  set x := y / T with hx
  have h1 : 2 * Real.pi * (Real.arctan x / Real.pi) = Real.arctan x + Real.arctan x := by
    field_simp; ring
  have hs : 0 < 1 + x ^ 2 := by positivity
  have h2 : Complex.exp ((Real.arctan x : ℝ) * Complex.I) =
      (1 + x * Complex.I) / (Real.sqrt (1 + x ^ 2) : ℝ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan,
      Real.sin_arctan]
    push_cast; ring
  have h3 : ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) * (Real.sqrt (1 + x ^ 2) : ℝ) = 1 + x ^ 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs.le]; push_cast; ring
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have h4 : (1 + x ^ 2 : ℂ) = (1 + x * Complex.I) * (1 - x * Complex.I) := by
    linear_combination ((x:ℂ) ^ 2) * Complex.I_sq
  have h5 : (T + y * Complex.I : ℂ) = T * (1 + x * Complex.I) := by
    rw [hx]; push_cast; field_simp
  have h6 : (T - y * Complex.I : ℂ) = T * (1 - x * Complex.I) := by
    rw [hx]; push_cast; field_simp
  have h7 : (1 + x * Complex.I : ℂ) ≠ 0 := fun h => add_ne T y hT (by rw [h5, h, mul_zero])
  have h8 : (1 - x * Complex.I : ℂ) ≠ 0 := fun h => sub_ne T y hT (by rw [h6, h, mul_zero])
  rw [h1, circleMap, Complex.ofReal_add, zero_add, Complex.ofReal_one, one_mul,
    add_mul, Complex.exp_add, h2, div_mul_div_comm, h3, h4, zp, h5, h6]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma transfer {T : ℝ} (hT : 0 < T) (F : ℂ → E) :
    ∫ x, F (e x) ∂AddCircle.haarAddCircle =
      ∫ y : ℝ, (T / (Real.pi * (T ^ 2 + y ^ 2))) • F (zp T y) := by
  have hpi := Real.pi_pos
  rw [integral_e_Ioc, integral_Ioc_eq_integral_Ioo]
  have himg : (fun y : ℝ => Real.arctan (y / T) / Real.pi) '' univ = Ioo (-(1/2) : ℝ) (1/2) := by
    ext t
    simp only [image_univ, mem_range, mem_Ioo]
    constructor
    · rintro ⟨y, rfl⟩
      have h1 := Real.neg_pi_div_two_lt_arctan (y / T)
      have h2 := Real.arctan_lt_pi_div_two (y / T)
      constructor
      · rw [lt_div_iff₀ hpi]; linarith
      · rw [div_lt_iff₀ hpi]; linarith
    · rintro ⟨h1, h2⟩
      refine ⟨T * Real.tan (Real.pi * t), ?_⟩
      rw [mul_div_cancel_left₀ _ hT.ne', Real.arctan_tan (by nlinarith) (by nlinarith)]
      field_simp
  rw [← himg, integral_image_eq_integral_abs_deriv_smul (f' := fun y => T / (Real.pi * (T ^ 2 + y ^ 2)))
    MeasurableSet.univ, setIntegral_univ]
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [circleMap_arctan T y hT, abs_of_nonneg (by positivity)]
  · intro y _
    have h1 := ((hasDerivAt_id y).div_const T).arctan.div_const Real.pi
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    simp only [id]; field_simp
  · intro a _ b _ hab
    have h1 : Real.arctan (a / T) = Real.arctan (b / T) := by
      have := congrArg (· * Real.pi) hab
      simpa [div_mul_cancel₀ _ hpi.ne'] using this
    have h2 := Real.arctan_injective h1
    have := congrArg (· * T) h2
    simpa [div_mul_cancel₀ _ hT.ne'] using this

end RieszTwoPhase
