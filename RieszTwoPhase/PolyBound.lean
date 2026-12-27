module

public import RieszTwoPhase.Pointwise
public import RieszTwoPhase.Jensen
public import RieszTwoPhase.Circle

@[expose] public section

/-! # The upper bound for trigonometric polynomials -/

open MeasureTheory Set Filter Topology ComplexConjugate Polynomial

namespace RieszTwoPhase

variable {p s : ℝ}

/-- The combined modulus `(|g|^s + |h|^s)^(1/s)`. -/
noncomputable def comb (s : ℝ) (g h : UnitAddCircle → ℂ) (x : UnitAddCircle) : ℝ :=
  (‖g x‖ ^ s + ‖h x‖ ^ s) ^ (1 / s)

lemma comb_nonneg (g h : UnitAddCircle → ℂ) (x) : 0 ≤ comb s g h x := by unfold comb; positivity

lemma comb_rpow (g h : UnitAddCircle → ℂ) (x) :
    comb s g h x ^ p = (‖g x‖ ^ s + ‖h x‖ ^ s) ^ (p / s) := by
  unfold comb; rw [← Real.rpow_mul (by positivity)]; congr 1; ring

lemma continuous_comb (hs : 0 < s) {g h : UnitAddCircle → ℂ} (hg : Continuous g)
    (hh : Continuous h) : Continuous (comb s g h) := by
  unfold comb
  exact ((hg.norm.rpow_const fun _ => Or.inr hs.le).add
    (hh.norm.rpow_const fun _ => Or.inr hs.le)).rpow_const fun _ => Or.inr (by positivity)

lemma integrable_cont {F : UnitAddCircle → ℝ} (hF : Continuous F) :
    Integrable F AddCircle.haarAddCircle :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

lemma poly_bound (hp : 1 < p) (hp2 : p < 2) (hs : 0 < s) (P Q : ℂ[X]) :
    ∫ x, comb s (fun x => P.eval (e x)) (fun x => conj (e x * Q.eval (e x))) x ^ p
        ∂AddCircle.haarAddCircle ≤
      K p s * ∫ x, ‖P.eval (e x) + conj (e x * Q.eval (e x))‖ ^ p ∂AddCircle.haarAddCircle := by
  obtain ⟨κ, hκ, h⟩ := pointwise hp hp2 hs
  have hP : Continuous fun x => P.eval (e x) := P.continuous.comp continuous_e
  have hQ : Continuous fun x => conj (e x * Q.eval (e x)) :=
    Complex.continuous_conj.comp (continuous_e.mul (Q.continuous.comp continuous_e))
  have hPQ : Continuous fun x => P.eval (e x) + conj (e x * Q.eval (e x)) := hP.add hQ
  have h1 : 0 ≤ ∫ x, u (p / 2) ((P * (X * Q)).eval (e x)) ∂AddCircle.haarAddCircle := by
    have h0 := integral_e (fun z => u (p / 2) ((P * (X * Q)).eval z))
    beta_reduce at h0
    rw [h0, Real.circleAverage_def,
      intervalIntegral.integral_of_le (by have := Real.pi_pos; positivity), smul_eq_mul]
    refine mul_nonneg (by have := Real.pi_pos; positivity) ?_
    exact average_nonneg (by linarith) (by linarith) _ (by simp [mul_coeff_zero])
  have i1 := integrable_cont ((continuous_comb hs hP hQ).rpow_const (p := p)
    fun _ => Or.inr (by linarith))
  have i2 := integrable_cont (hPQ.norm.rpow_const (p := p) fun _ => Or.inr (by linarith))
  have i3 := integrable_cont ((continuous_u (by linarith : 0 < p / 2)).comp
    ((P * (X * Q)).continuous.comp continuous_e))
  have h2 : κ * ∫ x, u (p / 2) ((P * (X * Q)).eval (e x)) ∂AddCircle.haarAddCircle ≤
      ∫ x, (K p s * ‖P.eval (e x) + conj (e x * Q.eval (e x))‖ ^ p -
        comb s (fun x => P.eval (e x)) (fun x => conj (e x * Q.eval (e x))) x ^ p)
        ∂AddCircle.haarAddCircle := by
    rw [← integral_const_mul]
    refine integral_mono (i3.const_mul κ) ((i2.const_mul _).sub i1) fun x => ?_
    have := h (P.eval (e x)) (e x * Q.eval (e x))
    simp only [comb_rpow, eval_mul, eval_X, Complex.norm_conj]
    exact this
  rw [integral_sub (i2.const_mul _) i1, integral_const_mul] at h2
  have := mul_nonneg hκ.le h1
  linarith

lemma eLpNorm_eq (hp : 1 < p) {F : Type*} [NormedAddCommGroup F] {f : UnitAddCircle → F}
    (hf : MemLp f (ENNReal.ofReal p) AddCircle.haarAddCircle) :
    eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle =
      ENNReal.ofReal ((∫ x, ‖f x‖ ^ p ∂AddCircle.haarAddCircle) ^ (1 / p)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by simp; linarith) (by simp),
    ENNReal.toReal_ofReal (by linarith), one_div]

lemma memLp_cont {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F]
    {f : UnitAddCircle → F} (hf : Continuous f) (q : ENNReal) :
    MemLp f q AddCircle.haarAddCircle :=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma poly_bound_norm (hp : 1 < p) (hp2 : p < 2) (hs : 0 < s) (P Q : ℂ[X]) :
    eLpNorm (comb s (fun x => P.eval (e x)) (fun x => conj (e x * Q.eval (e x))))
        (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
      ENNReal.ofReal (K p s ^ (1 / p)) *
        eLpNorm (fun x => P.eval (e x) + conj (e x * Q.eval (e x)))
          (ENNReal.ofReal p) AddCircle.haarAddCircle := by
  have hP : Continuous fun x => P.eval (e x) := P.continuous.comp continuous_e
  have hQ : Continuous fun x => conj (e x * Q.eval (e x)) :=
    Complex.continuous_conj.comp (continuous_e.mul (Q.continuous.comp continuous_e))
  have hPQ : Continuous fun x => P.eval (e x) + conj (e x * Q.eval (e x)) := hP.add hQ
  have hK : 0 ≤ K p s := zero_le_one.trans (one_le_K hp hp2 hs)
  rw [eLpNorm_eq hp (memLp_cont (continuous_comb hs hP hQ) _), eLpNorm_eq hp (memLp_cont hPQ _),
    ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hK (by positivity)]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
  have := poly_bound hp hp2 hs P Q
  simpa only [Real.norm_of_nonneg (comb_nonneg _ _ _)] using this

/-- Trigonometric polynomials in terms of two polynomials. -/
lemma exists_poly {f : C(UnitAddCircle, ℂ)}
    (hf : f ∈ Submodule.span ℂ (range (AddCircle.fourier (T := 1)))) :
    ∃ P Q : ℂ[X], ∀ x, f x = P.eval (e x) + conj (e x * Q.eval (e x)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨n, rfl⟩ := hf
    rcases lt_or_ge n 0 with hn | hn
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -((m + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
      refine ⟨0, X ^ m, fun x => ?_⟩
      rw [hm, AddCircle.fourier_neg, fourier_eq_e]; simp [pow_succ']
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      refine ⟨X ^ m, 0, fun x => ?_⟩
      rw [fourier_eq_e]; simp
  | zero => exact ⟨0, 0, by simp⟩
  | add f g _ _ h1 h2 =>
    obtain ⟨P, Q, h1⟩ := h1
    obtain ⟨P', Q', h2⟩ := h2
    refine ⟨P + P', Q + Q', fun x => ?_⟩
    rw [add_apply, h1, h2]; simp only [eval_add, map_mul, map_add]; ring
  | smul c f _ h1 =>
    obtain ⟨P, Q, h1⟩ := h1
    refine ⟨C c * P, C (conj c) * Q, fun x => ?_⟩
    rw [smul_apply, h1]
    simp only [eval_mul, eval_C, map_mul, Complex.conj_conj, smul_eq_mul]; ring

end RieszTwoPhase
