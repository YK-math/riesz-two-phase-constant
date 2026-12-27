module

public import Mathlib

@[expose] public section

/-! # `|ζ|^q cos(q arg ζ)` as a mixture of `log |1 + ζ/t|` -/

open MeasureTheory Set Filter Topology

namespace RieszTwoPhase

variable {q : ℝ}

/-- `u(ζ) = |ζ|^q cos(q arg ζ)`. -/
noncomputable def u (q : ℝ) (ζ : ℂ) : ℝ := ‖ζ‖ ^ q * Real.cos (q * ζ.arg)

lemma integrableOn_log_one_add (hq : 0 < q) (hq1 : q < 1) {M : ℝ} (hM : 0 ≤ M) :
    IntegrableOn (fun t : ℝ => Real.log (1 + M / t) * t ^ (q - 1)) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => Real.log (1 + M / t) * t ^ (q - 1))
      (volume.restrict (Ioi 0)) := by
    apply Measurable.aestronglyMeasurable; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun t : ℝ => ((1 + M) ^ (q / 2) / (q / 2)) * t ^ (q / 2 - 1)) (Ioc 0 1) := by
      apply Integrable.const_mul
      rw [← IntegrableOn, ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine Integrable.mono' h1 (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have hx : 1 ≤ 1 + M / t := by have : 0 ≤ M / t := by positivity
                                  linarith
    rw [Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg hx) (by positivity))]
    have e1 : Real.log (1 + M / t) ≤ (1 + M / t) ^ (q / 2) / (q / 2) :=
      Real.log_le_rpow_div (by linarith) (by linarith)
    have e2 : 1 + M / t ≤ (1 + M) / t := by
      rw [add_div]; have : 1 ≤ 1 / t := by rw [le_div_iff₀ ht0]; linarith [ht.2]
      linarith
    have e3 : (1 + M / t) ^ (q / 2) ≤ (1 + M) ^ (q / 2) * t ^ (-(q / 2)) := by
      calc _ ≤ ((1 + M) / t) ^ (q / 2) := Real.rpow_le_rpow (by linarith) e2 (by linarith)
        _ = _ := by rw [Real.div_rpow (by linarith) ht0.le, Real.rpow_neg ht0.le]; rfl
    calc _ ≤ ((1 + M) ^ (q / 2) * t ^ (-(q / 2)) / (q / 2)) * t ^ (q - 1) := by
          gcongr; exact e1.trans (by gcongr)
      _ = ((1 + M) ^ (q / 2) / (q / 2)) * (t ^ (-(q / 2)) * t ^ (q - 1)) := by ring
      _ = _ := by rw [← Real.rpow_add ht0]; congr 2; ring
  · have h1 : IntegrableOn (fun t : ℝ => M * t ^ (q - 2)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
    refine Integrable.mono' h1 (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := one_pos.trans ht
    have hx : 0 ≤ M / t := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg (by linarith)) (by positivity))]
    have e1 : Real.log (1 + M / t) ≤ M / t := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + M / t); linarith
    calc _ ≤ M / t * t ^ (q - 1) := by gcongr
      _ = M * (t ^ (-1:ℝ) * t ^ (q - 1)) := by rw [Real.rpow_neg_one]; ring
      _ = _ := by rw [← Real.rpow_add ht0]; congr 2; ring

/-- lower bound for `‖t + z‖`. -/
lemma norm_add_lower (z : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (t + ‖z‖) ^ 2 * (‖z‖ + z.re) ≤ 2 * ‖z‖ * ‖(t : ℂ) + z‖ ^ 2 := by
  have h1 : ‖(t : ℂ) + z‖ ^ 2 = t ^ 2 + 2 * t * z.re + ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  have h2 : z.re ≤ ‖z‖ := Complex.re_le_norm z
  rw [h1]
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (t - ‖z‖))]

lemma slit_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) : 0 < ‖z‖ + z.re := by
  rcases Complex.mem_slitPlane_iff.1 hz with h | h
  · have := norm_nonneg z; linarith
  · have : |z.re| < ‖z‖ := Complex.abs_re_lt_norm.2 h
    linarith [neg_abs_le z.re]

lemma one_add_mem {z : ℂ} (hz : z ∈ Complex.slitPlane) {t : ℝ} (ht : 0 < t) :
    1 + z / t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  have e1 : (1 + z / t).re = 1 + z.re / t := by simp
  have e2 : (1 + z / t).im = z.im / t := by simp
  rw [e1, e2]
  rcases hz with h | h
  · left; positivity
  · right; positivity

/-- The complex mixture. -/
noncomputable def F (q : ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, Complex.log (1 + z / t) * ((t ^ (q - 1) : ℝ) : ℂ)

lemma integrable_F (hq : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    IntegrableOn (fun t : ℝ => Complex.log (1 + z / t) * ((t ^ (q - 1) : ℝ) : ℂ)) (Ioi 0) := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (Complex.slitPlane_ne_zero hz)
  have hmeas : AEStronglyMeasurable (fun t : ℝ => Complex.log (1 + z / t) * ((t ^ (q - 1) : ℝ) : ℂ))
      (volume.restrict (Ioi 0)) := by
    apply Measurable.aestronglyMeasurable; fun_prop
  have hR : 0 < 2 * ‖z‖ := by positivity
  rw [← Ioc_union_Ioi_eq_Ioi hR.le]
  refine IntegrableOn.union ?_ ?_
  · set c : ℝ := √((‖z‖ + z.re) / (2 * ‖z‖)) with hc
    have hsl := slit_pos hz
    have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
    have h1 : IntegrableOn (fun t : ℝ => (|Real.log c| + Real.pi) * t ^ (q - 1) +
        Real.log (1 + ‖z‖ / t) * t ^ (q - 1)) (Ioc 0 (2 * ‖z‖)) := by
      refine Integrable.add ?_ ((integrableOn_log_one_add hq hq1 hz0.le).mono_set Ioc_subset_Ioi_self)
      apply Integrable.const_mul
      rw [← IntegrableOn, ← intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine Integrable.mono' h1 (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ t ^ (q - 1)), ← add_mul]
    gcongr
    have hw : c ≤ ‖1 + z / t‖ := by
      have e1 : 1 + z / (t:ℂ) = ((t:ℂ) + z) / t := by
        have : (t:ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
        field_simp
      rw [e1, norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le, le_div_iff₀ ht0]
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [mul_pow, hc, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ hR]
      have := norm_add_lower z ht0.le
      nlinarith [mul_nonneg hsl.le (by positivity : 0 ≤ 2 * t * ‖z‖ + ‖z‖ ^ 2)]
    have hw2 : ‖1 + z / t‖ ≤ 1 + ‖z‖ / t := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have e2 : |Real.log ‖1 + z / t‖| ≤ |Real.log c| + Real.log (1 + ‖z‖ / t) := by
      have e3 := Real.log_le_log hc0 hw
      have e4 := Real.log_le_log (hc0.trans_le hw) hw2
      have e5 : 0 ≤ Real.log (1 + ‖z‖ / t) := Real.log_nonneg (by
          have : 0 ≤ ‖z‖ / t := by positivity
          linarith)
      rw [abs_le]; constructor
      · linarith [neg_abs_le (Real.log c)]
      · linarith [abs_nonneg (Real.log c)]
    have e6 : ‖Complex.log (1 + z / t)‖ ≤ |Real.log ‖1 + z / t‖| + |(1 + z / t).arg| := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.log_re, Complex.log_im]
    linarith [Complex.abs_arg_le_pi (1 + z / t)]
  · have h1 : IntegrableOn (fun t : ℝ => (3 / 2 * ‖z‖) * t ^ (q - 2)) (Ioi (2 * ‖z‖)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hR).const_mul _
    refine Integrable.mono' h1 (hmeas.mono_set (Ioi_subset_Ioi hR.le)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := hR.trans ht
    have hn : ‖z / t‖ = ‖z‖ / t := by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have hs : ‖z / (t:ℂ)‖ ≤ 1 / 2 := by
      rw [hn, div_le_iff₀ ht0]; have : 2 * ‖z‖ < t := ht
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ t ^ (q - 1))]
    calc _ ≤ 3 / 2 * ‖z / (t:ℂ)‖ * t ^ (q - 1) := by
          gcongr; exact Complex.norm_log_one_add_half_le_self hs
      _ = 3 / 2 * ‖z‖ * (t ^ (-1:ℝ) * t ^ (q - 1)) := by rw [hn, Real.rpow_neg_one]; ring
      _ = _ := by rw [← Real.rpow_add ht0]; congr 2; ring

lemma differentiableOn_F (hq : 0 < q) (hq1 : q < 1) :
    DifferentiableOn ℂ (F q) Complex.slitPlane := by
  intro z₀ hz₀
  have hsl := slit_pos hz₀
  have hn0 : 0 < ‖z₀‖ := norm_pos_iff.2 (Complex.slitPlane_ne_zero hz₀)
  set δ := (‖z₀‖ + z₀.re) / 2 with hδ
  let U : Set ℂ := Complex.slitPlane ∩ {z | δ < ‖z‖ + z.re} ∩ {z | ‖z‖ < 2 * ‖z₀‖} ∩ {z | ‖z₀‖ / 2 < ‖z‖}
  have hU : U ∈ 𝓝 z₀ := by
    refine inter_mem (inter_mem (inter_mem (Complex.isOpen_slitPlane.mem_nhds hz₀) ?_) ?_) ?_
    · exact (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simp only [mem_ofPred_eq]; linarith)
    · exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp only [mem_ofPred_eq]; linarith)
    · exact (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simp only [mem_ofPred_eq]; linarith)
  set c : ℝ := √(δ / (4 * ‖z₀‖)) with hc
  have hδ0 : 0 < δ := by positivity
  have hc0 : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hbound : IntegrableOn (fun t : ℝ => c⁻¹ * ((t + ‖z₀‖ / 2)⁻¹ * t ^ (q - 1))) (Ioi 0) := by
    apply Integrable.const_mul
    have hmeas : AEStronglyMeasurable (fun t : ℝ => (t + ‖z₀‖ / 2)⁻¹ * t ^ (q - 1))
        (volume.restrict (Ioi 0)) := by
      apply Measurable.aestronglyMeasurable; fun_prop
    rw [← IntegrableOn, ← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
    refine IntegrableOn.union ?_ ?_
    · have h1 : IntegrableOn (fun t : ℝ => (‖z₀‖ / 2)⁻¹ * t ^ (q - 1)) (Ioc 0 1) := by
        apply Integrable.const_mul
        rw [← IntegrableOn, ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
      refine Integrable.mono' h1 (hmeas.mono_set Ioc_subset_Ioi_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ht.1
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr; linarith
    · refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by linarith : q - 2 < -1) one_pos)
        (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := one_pos.trans ht
      rw [Real.norm_of_nonneg (by positivity)]
      calc _ ≤ t⁻¹ * t ^ (q - 1) := by gcongr; linarith
        _ = t ^ (-1:ℝ) * t ^ (q - 1) := by rw [Real.rpow_neg_one]
        _ = _ := by rw [← Real.rpow_add ht0]; congr 1; ring
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume.restrict (Ioi 0))
    (F := fun z (t : ℝ) => Complex.log (1 + z / t) * ((t ^ (q - 1) : ℝ) : ℂ))
    (F' := fun z (t : ℝ) => ((t:ℂ) + z)⁻¹ * ((t ^ (q - 1) : ℝ) : ℂ))
    (x₀ := z₀) (s := U) (bound := fun t : ℝ => c⁻¹ * ((t + ‖z₀‖ / 2)⁻¹ * t ^ (q - 1))) hU
    (Eventually.of_forall fun z => by apply Measurable.aestronglyMeasurable; fun_prop)
    (integrable_F hq hq1 hz₀) (by apply Measurable.aestronglyMeasurable; fun_prop)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      have ht0 : 0 < t := ht
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hz
      simp only [mem_ofPred_eq] at h2 h3 h4
      have hz0 : 0 < ‖z‖ := by linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ t ^ (q - 1)),
        ← mul_assoc]
      gcongr
      rw [norm_inv, ← mul_inv]
      apply inv_anti₀ (by positivity)
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [mul_pow, hc, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc δ * (t + ‖z₀‖ / 2) ^ 2 ≤ (‖z‖ + z.re) * (t + ‖z‖) ^ 2 := by
            have := hδ0.trans h2
            gcongr
        _ ≤ 2 * ‖z‖ * ‖(t:ℂ) + z‖ ^ 2 := by have := norm_add_lower z ht0.le; linarith
        _ ≤ ‖(t:ℂ) + z‖ ^ 2 * (4 * ‖z₀‖) := by nlinarith [sq_nonneg ‖(t:ℂ) + z‖])
    hbound
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      have ht0 : 0 < t := ht
      have htc : (t:ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have hm := one_add_mem hz.1.1.1 ht0
      have h1 : HasDerivAt (fun z : ℂ => 1 + z / t) (1 / t) z :=
        ((hasDerivAt_id z).div_const _).const_add _
      have h2 := (h1.clog hm).mul_const (((t ^ (q - 1) : ℝ) : ℂ))
      convert h2 using 2
      have h3 : 1 + z / t ≠ 0 := Complex.slitPlane_ne_zero hm
      have h4 : (t:ℂ) + z ≠ 0 := by
        intro h; apply h3; field_simp; simpa using h
      field_simp)
  exact this.2.differentiableAt.differentiableWithinAt

/-- The normalizing constant. -/
noncomputable def C₀ (q : ℝ) : ℝ := ∫ t : ℝ in Ioi 0, Real.log (1 + 1 / t) * t ^ (q - 1)

lemma C₀_pos (hq : 0 < q) (hq1 : q < 1) : 0 < C₀ q := by
  unfold C₀
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have : Ioi (0:ℝ) ⊆ Function.support (fun t : ℝ => Real.log (1 + 1 / t) * t ^ (q - 1)) ∩ Ioi 0 := by
      intro t ht
      have ht0 : 0 < t := ht
      refine ⟨?_, ht⟩
      have : 0 < Real.log (1 + 1 / t) := Real.log_pos (by
          have : 0 < 1 / t := by positivity
          linarith)
      exact (mul_pos this (by positivity)).ne'
    exact lt_of_lt_of_le (by simp) (measure_mono this)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have : 0 ≤ Real.log (1 + 1 / t) := Real.log_nonneg (by
          have : 0 < 1 / t := by positivity
          linarith)
    exact mul_nonneg this (by positivity)
  · exact integrableOn_log_one_add hq hq1 zero_le_one

lemma F_pos (hq : 0 < q) {x : ℝ} (hx : 0 < x) : F q x = C₀ q * (x : ℂ) ^ (q : ℂ) := by
  have h1 : F q x = ((∫ t : ℝ in Ioi 0, Real.log (1 + x / t) * t ^ (q - 1) : ℝ) : ℂ) := by
    unfold F; rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht

    have : (1 + (x:ℂ) / t) = ((1 + x / t : ℝ) : ℂ) := by push_cast; rfl
    rw [this, ← Complex.ofReal_log (by positivity)]; push_cast; rfl
  have h2 := integral_comp_mul_left_Ioi (fun t : ℝ => Real.log (1 + x / t) * t ^ (q - 1)) 0 hx
  have h3 : (∫ t : ℝ in Ioi 0, Real.log (1 + x / t) * t ^ (q - 1)) = C₀ q * x ^ q := by
    rw [mul_zero, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hx.ne'] at h2
    rw [← h2, C₀, ← integral_mul_const, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht

    have e1 : x / (x * t) = 1 / t := by field_simp
    rw [e1, Real.mul_rpow hx.le ht0.le]
    have e2 : x ^ q = x * x ^ (q - 1) := by
      conv_rhs => rw [← Real.rpow_one x, Real.rpow_one x, ← Real.rpow_one_add' hx.le (by simpa using hq.ne')]
      congr 1; ring
    rw [e2]; ring
  rw [h1, h3]; push_cast; rw [Complex.ofReal_cpow hx.le]

lemma F_eq (hq : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    F q z = C₀ q * z ^ (q : ℂ) := by
  have hf : AnalyticOnNhd ℂ (F q) Complex.slitPlane :=
    (differentiableOn_F hq hq1).analyticOnNhd Complex.isOpen_slitPlane
  have hg : AnalyticOnNhd ℂ (fun z : ℂ => (C₀ q : ℂ) * z ^ (q : ℂ)) Complex.slitPlane := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) Complex.isOpen_slitPlane
    exact ((differentiableAt_id.cpow_const hz).const_mul _).differentiableWithinAt
  have h1 : (1:ℂ) ∈ Complex.slitPlane := by simp
  refine hf.eqOn_of_preconnected_of_frequently_eq hg
    (Complex.starConvex_one_slitPlane.isPathConnected h1).isConnected.isPreconnected h1 ?_ hz
  have ht : Tendsto (fun n : ℕ => ((1 + 1 / ((n:ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
      rw [add_zero] at this
      exact_mod_cast (Complex.continuous_ofReal.tendsto 1).comp this
    · refine Eventually.of_forall fun n => ?_
      simp only [mem_compl_iff, mem_singleton_iff]
      have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
      intro h
      have h' : (1 + 1 / ((n:ℝ) + 1) : ℝ) = 1 := by exact_mod_cast h
      linarith
  exact ht.frequently (Frequently.of_forall fun n => F_pos hq (by positivity))

/-- The mixture identity off the negative axis. -/
theorem mixture (hq : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ∈ Complex.slitPlane ∨ z = 0) :
    ∫ t : ℝ in Ioi 0, Real.log ‖1 + z / t‖ * t ^ (q - 1) = C₀ q * u q z := by
  rcases hz with hz | rfl
  · have h1 := congrArg Complex.re (F_eq hq hq1 hz)
    have h2 : (F q z).re = ∫ t : ℝ in Ioi 0, Real.log ‖1 + z / t‖ * t ^ (q - 1) := by
      unfold F
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (integrable_F hq hq1 hz)]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp [Complex.log_re]
    rw [h2] at h1
    rw [h1, Complex.re_ofReal_mul]
    congr 1
    rw [u, Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hz), Complex.exp_re]
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (Complex.slitPlane_ne_zero hz)
    simp only [Complex.re_mul_ofReal, Complex.im_mul_ofReal, Complex.log_re, Complex.log_im]
    rw [Real.rpow_def_of_pos hz0, mul_comm z.arg]
  · simp [u, Real.zero_rpow hq.ne']

end RieszTwoPhase
