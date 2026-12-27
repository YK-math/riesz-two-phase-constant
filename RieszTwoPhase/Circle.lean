module

public import RieszTwoPhase.Defs

@[expose] public section

/-! # Integrals over the unit circle and vanishing Fourier coefficients -/

open MeasureTheory Set Filter Topology ComplexConjugate Metric

namespace RieszTwoPhase

/-- The point `exp (2 π i x)`. -/
noncomputable def e (x : UnitAddCircle) : ℂ := (AddCircle.toCircle x : ℂ)

lemma continuous_e : Continuous e := continuous_subtype_val.comp AddCircle.continuous_toCircle

lemma norm_e (x : UnitAddCircle) : ‖e x‖ = 1 := Circle.norm_coe _

lemma e_coe (t : ℝ) : e (t : UnitAddCircle) = circleMap 0 1 (2 * Real.pi * t) := by
  unfold e
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, circleMap]
  simp

lemma fourier_eq_e (n : ℕ) (x : UnitAddCircle) : AddCircle.fourier (n : ℤ) x = e x ^ n := by
  rw [AddCircle.fourier_apply, AddCircle.toCircle_zsmul]; simp [e]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma integral_e (F : ℂ → E) :
    ∫ x, F (e x) ∂AddCircle.haarAddCircle = Real.circleAverage F 0 1 := by
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage 1 0,
    Real.circleAverage_def]
  simp only [e_coe, inv_one, one_smul, zero_add]
  rw [intervalIntegral.integral_comp_mul_left (fun θ => F (circleMap 0 1 θ))
    (by have := Real.pi_pos; positivity : 2 * Real.pi ≠ 0)]
  simp

lemma integral_e_Ioc (F : ℂ → E) :
    ∫ x, F (e x) ∂AddCircle.haarAddCircle =
      ∫ t in Ioc (-(1/2) : ℝ) (1/2), F (circleMap 0 1 (2 * Real.pi * t)) := by
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.integral_preimage 1 (-(1/2))]
  simp only [e_coe, inv_one, one_smul]
  norm_num

lemma mean_value {Z : ℂ → ℂ} (hZ : DiffContOnCl ℂ Z (ball 0 1)) :
    ∫ x, Z (e x) ∂AddCircle.haarAddCircle = Z 0 := by
  rw [integral_e]
  exact DiffContOnCl.circleAverage (by simpa using hZ)

lemma mean_zero {Z : ℂ → ℂ} (hZ : DiffContOnCl ℂ Z (ball 0 1)) (m : ℕ) :
    ∫ x, e x ^ (m + 1) * Z (e x) ∂AddCircle.haarAddCircle = 0 := by
  have h : DiffContOnCl ℂ (fun z => z ^ (m + 1) * Z z) (ball 0 1) :=
    (Differentiable.diffContOnCl (f := fun z : ℂ => z ^ (m + 1)) (by fun_prop)).smul hZ
  have := mean_value h
  simpa using this

lemma coef_analytic {Z : ℂ → ℂ} (hZ : DiffContOnCl ℂ Z (ball 0 1)) (n : ℤ) (hn : n < 0) :
    AddCircle.fourierCoeff (fun x : UnitAddCircle => Z (e x)) n = 0 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, -n = ((m + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
  unfold AddCircle.fourierCoeff
  simp only [hm, fourier_eq_e, smul_eq_mul]
  exact mean_zero hZ m

lemma coef_conj {W : ℂ → ℂ} (hW : DiffContOnCl ℂ W (ball 0 1)) (n : ℤ) (hn : 0 ≤ n) :
    AddCircle.fourierCoeff (fun x : UnitAddCircle => conj (e x * W (e x))) n = 0 := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  unfold AddCircle.fourierCoeff
  have h : ∀ x : UnitAddCircle, AddCircle.fourier (-(m:ℤ)) x • conj (e x * W (e x)) =
      conj (e x ^ (m + 1) * W (e x)) := by
    intro x; rw [AddCircle.fourier_neg, fourier_eq_e, smul_eq_mul, ← map_mul]; congr 1; ring
  simp only [h]
  rw [integral_conj, mean_zero hW m, map_zero]

lemma isSplit_disk {Z W : ℂ → ℂ} (hZ : DiffContOnCl ℂ Z (ball 0 1))
    (hW : DiffContOnCl ℂ W (ball 0 1)) :
    IsSplit (fun x => Z (e x) + conj (e x * W (e x))) (fun x => Z (e x))
      (fun x => conj (e x * W (e x))) :=
  ⟨Eventually.of_forall fun _ => rfl, coef_analytic hZ, coef_conj hW⟩

lemma continuous_disk {Z : ℂ → ℂ} (hZ : DiffContOnCl ℂ Z (ball 0 1)) :
    Continuous fun x => Z (e x) := by
  refine hZ.continuousOn.comp_continuous continuous_e fun x => ?_
  rw [closure_ball _ one_ne_zero]; simp [norm_e]

/-- A function with vanishing Fourier coefficients is zero. -/
lemma ae_zero_of_coef {d : UnitAddCircle → ℂ} (hd : Integrable d AddCircle.haarAddCircle)
    (h : ∀ n : ℤ, AddCircle.fourierCoeff d n = 0) : d =ᵐ[AddCircle.haarAddCircle] 0 := by
  have h1 : ∀ φ ∈ Submodule.span ℂ (range (AddCircle.fourier (T := 1))),
      ∫ x, φ x * d x ∂AddCircle.haarAddCircle = 0 := by
    intro φ hφ
    have hi : ∀ φ : C(UnitAddCircle, ℂ), Integrable (fun x => φ x * d x) AddCircle.haarAddCircle :=
      fun φ => hd.bdd_mul (c := ‖φ‖) φ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => φ.norm_coe_le_norm x)
    induction hφ using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨n, rfl⟩ := hφ
      have := h (-n)
      unfold AddCircle.fourierCoeff at this
      simpa only [neg_neg, smul_eq_mul] using this
    | zero => simp
    | add φ ψ _ _ h1 h2 =>
      simp only [add_apply, add_mul]
      rw [integral_add (hi φ) (hi ψ), h1, h2, add_zero]
    | smul c φ _ h1 =>
      simp only [smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_const_mul, h1, mul_zero]
  have h2 : ∀ φ : C(UnitAddCircle, ℂ), ∫ x, φ x * d x ∂AddCircle.haarAddCircle = 0 := by
    intro φ
    have hφ : φ ∈ closure (Submodule.span ℂ (range (AddCircle.fourier (T := 1))) : Set C(UnitAddCircle, ℂ)) := by
      have := AddCircle.span_fourier_closure_eq_top (T := 1)
      rw [← Submodule.topologicalClosure_coe, this]; trivial
    obtain ⟨ψ, hψ, hlim⟩ := mem_closure_iff_seq_limit.1 hφ
    have ht : Tendsto (fun n => ∫ x, ψ n x * d x ∂AddCircle.haarAddCircle) atTop
        (𝓝 (∫ x, φ x * d x ∂AddCircle.haarAddCircle)) := by
      obtain ⟨M, hM⟩ := (hlim.norm.bddAbove_range)
      refine tendsto_integral_of_dominated_convergence (fun x => M * ‖d x‖)
        (fun n => (ψ n).continuous.aestronglyMeasurable.mul hd.aestronglyMeasurable)
        (hd.norm.const_mul M) (fun n => Eventually.of_forall fun x => ?_)
        (Eventually.of_forall fun x => ?_)
      · rw [norm_mul]
        gcongr
        exact ((ψ n).norm_coe_le_norm x).trans (hM ⟨n, rfl⟩)
      · exact (((continuous_eval_const x).tendsto φ).comp hlim).mul_const _
    have h0 : (fun n => ∫ x, ψ n x * d x ∂AddCircle.haarAddCircle) = fun _ => 0 :=
      funext fun n => h1 _ (hψ n)
    rw [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  refine ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hd fun s hs => ?_
  have hδ : ∀ n : ℕ, (0:ℝ) < 1 / ((n:ℝ) + 1) := fun n => by positivity
  have ht : Tendsto (fun n => ∫ x, (((thickenedIndicator (hδ n) s x : NNReal) : ℝ) : ℂ) * d x ∂AddCircle.haarAddCircle)
      atTop (𝓝 (∫ x, s.indicator d x ∂AddCircle.haarAddCircle)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖d x‖) (fun n => ?_)
        hd.norm (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · refine Continuous.aestronglyMeasurable ?_ |>.mul hd.aestronglyMeasurable
      exact Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp (thickenedIndicator (hδ n) s).continuous)
    · rw [norm_mul, Complex.norm_real]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast thickenedIndicator_le_one (hδ n) s x
    · have h3 := (tendsto_pi_nhds.1 (thickenedIndicator_tendsto_indicator_closure hδ
        tendsto_one_div_add_atTop_nhds_zero_nat s)) x
      rw [hs.closure_eq] at h3
      have h4 : Tendsto (fun n => (((thickenedIndicator (hδ n) s x : NNReal) : ℝ) : ℂ)) atTop
          (𝓝 (((s.indicator (fun _ => (1 : NNReal)) x : NNReal) : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp ((NNReal.continuous_coe.tendsto _).comp h3)
      have := h4.mul_const (d x)
      convert this using 2
      by_cases hx : x ∈ s <;> simp [hx]
  rw [← integral_indicator hs.measurableSet]
  have h0 : (fun n => ∫ x, (((thickenedIndicator (hδ n) s x : NNReal) : ℝ) : ℂ) * d x ∂AddCircle.haarAddCircle) =
      fun _ => 0 := funext fun n => h2 ⟨fun x => (((thickenedIndicator (hδ n) s x : NNReal) : ℝ) : ℂ),
        Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp (thickenedIndicator (hδ n) s).continuous)⟩
  rw [h0] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- The splitting `f = g + h` is unique. -/
lemma split_unique {f g h g' h' : UnitAddCircle → ℂ}
    (hg : Integrable g AddCircle.haarAddCircle) (hh : Integrable h AddCircle.haarAddCircle)
    (hg' : Integrable g' AddCircle.haarAddCircle) (hh' : Integrable h' AddCircle.haarAddCircle)
    (H : IsSplit f g h) (H' : IsSplit f g' h') :
    g =ᵐ[AddCircle.haarAddCircle] g' ∧ h =ᵐ[AddCircle.haarAddCircle] h' := by
  have hsub : ∀ {a b : UnitAddCircle → ℂ}, Integrable a AddCircle.haarAddCircle →
      Integrable b AddCircle.haarAddCircle → ∀ n, AddCircle.fourierCoeff (a - b) n =
        AddCircle.fourierCoeff a n - AddCircle.fourierCoeff b n := by
    intro a b ha hb n
    have h1 := congrFun (AddCircle.fourierCoeff_add (ha.sub hb) hb) n
    rw [sub_add_cancel, Pi.add_apply] at h1
    rw [h1]; ring
  have e1 : g - g' =ᵐ[AddCircle.haarAddCircle] h' - h := by
    filter_upwards [H.add, H'.add] with x h1 h2
    rw [h1] at h2
    simp only [Pi.add_apply, Pi.sub_apply] at h2 ⊢
    linear_combination h2
  have e2 : g - g' =ᵐ[AddCircle.haarAddCircle] 0 := by
    refine ae_zero_of_coef (hg.sub hg') fun n => ?_
    rcases lt_or_ge n 0 with hn | hn
    · rw [hsub hg hg', H.nonneg n hn, H'.nonneg n hn, sub_zero]
    · rw [AddCircle.fourierCoeff_congr_ae e1, hsub hh' hh, H.neg n hn, H'.neg n hn, sub_zero]
  constructor
  · filter_upwards [e2] with x hx
    exact sub_eq_zero.1 hx
  · filter_upwards [e2, e1] with x hx hy
    rw [hx] at hy
    exact (sub_eq_zero.1 hy.symm).symm

end RieszTwoPhase
