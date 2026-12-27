module

public import RieszTwoPhase.LogMix

@[expose] public section

/-! # The circle average of `u ∘ P` is nonnegative for a polynomial `P` with `P(0) = 0` -/

open MeasureTheory Set Filter Topology Polynomial

namespace RieszTwoPhase

variable {q : ℝ}

lemma jensen (P : ℂ[X]) (h : P.coeff 0 = 1) :
    0 ≤ ∫ θ in (0:ℝ)..2 * Real.pi, Real.log ‖P.eval (circleMap 0 1 θ)‖ := by
  have h1 := P.norm_coeff_le_choose_mul_mahlerMeasure 0
  rw [h] at h1
  simp only [norm_one, Nat.choose_zero_right, Nat.cast_one, one_mul] at h1
  have h2 : 0 ≤ P.logMahlerMeasure := by
    rw [logMahlerMeasure_eq_log_MahlerMeasure]; exact Real.log_nonneg h1
  rw [logMahlerMeasure_def, Real.circleAverage_def, smul_eq_mul] at h2
  exact nonneg_of_mul_nonneg_right h2 (by have := Real.pi_pos; positivity)

lemma measurable_u : Measurable (u q) := by unfold u; fun_prop

lemma u_eq (ζ : ℂ) : u q ζ = ‖ζ‖ ^ q * Real.cos (q * Real.arccos (ζ.re / ‖ζ‖)) := by
  unfold u
  by_cases h : ζ = 0
  · subst h; by_cases hq : q = 0 <;> simp [hq, Real.zero_rpow]
  · rw [← Complex.cos_arg h, ← Real.cos_abs ζ.arg,
      Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi _), ← Real.cos_abs (q * ζ.arg),
      ← Real.cos_abs (q * |ζ.arg|), abs_mul, abs_mul, abs_abs]

lemma abs_u_le (ζ : ℂ) : |u q ζ| ≤ ‖ζ‖ ^ q := by
  unfold u
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖ζ‖ ^ q)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

lemma continuous_u (hq : 0 < q) : Continuous (u q) := by
  rw [continuous_iff_continuousAt]
  intro ζ
  by_cases h : ζ = 0
  · subst h
    have h0 : u q 0 = 0 := by simp [u, Real.zero_rpow hq.ne']
    rw [ContinuousAt, h0]
    apply squeeze_zero_norm (a := fun ζ : ℂ => ‖ζ‖ ^ q) (fun ζ => abs_u_le ζ)
    have : Continuous fun ζ : ℂ => ‖ζ‖ ^ q := continuous_norm.rpow_const fun _ => Or.inr hq.le
    simpa [Real.zero_rpow hq.ne'] using this.tendsto 0
  · have : u q = fun ζ => ‖ζ‖ ^ q * Real.cos (q * Real.arccos (ζ.re / ‖ζ‖)) := funext u_eq
    rw [this]
    have hn : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.2 h
    refine ContinuousAt.mul (continuous_norm.continuousAt.rpow_const (Or.inl hn)) ?_
    refine Real.continuous_cos.continuousAt.comp (continuousAt_const.mul ?_)
    exact Real.continuous_arccos.continuousAt.comp
      (Complex.continuous_re.continuousAt.div continuous_norm.continuousAt hn)

lemma continuous_G (P : ℂ[X]) : Continuous fun θ : ℝ => P.eval (circleMap 0 1 θ) :=
  P.continuous.comp (continuous_circleMap 0 1)

lemma exists_bound (P : ℂ[X]) : ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : ℝ, ‖P.eval (circleMap 0 1 θ)‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn P.continuous.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun θ => (hM _ ?_).trans (le_max_left _ _)⟩
  simp [circleMap]

local notation "μ" => volume.restrict (Ioc (0:ℝ) (2 * Real.pi))

lemma average_nonneg_of_ae (hq : 0 < q) (hq1 : q < 1) (P : ℂ[X]) (h0 : P.coeff 0 = 0)
    (hae : ∀ᵐ θ ∂μ, P.eval (circleMap 0 1 θ) ∈ Complex.slitPlane ∨ P.eval (circleMap 0 1 θ) = 0) :
    0 ≤ ∫ θ, u q (P.eval (circleMap 0 1 θ)) ∂μ := by
  have h2pi : (0:ℝ) ≤ 2 * Real.pi := by have := Real.pi_pos; positivity
  obtain ⟨M, hM0, hM⟩ := exists_bound P
  set G : ℝ → ℂ := fun θ => P.eval (circleMap 0 1 θ) with hG
  have hGm : Measurable G := (continuous_G P).measurable
  have hQ : ∀ t : ℝ, ∀ θ : ℝ, (1 + C ((t:ℂ)⁻¹) * P).eval (circleMap 0 1 θ) = 1 + G θ / t := by
    intro t θ; simp [hG]; ring
  have hint : ∀ t : ℝ, Integrable (fun θ => Real.log ‖1 + G θ / t‖) μ := by
    intro t
    have := (1 + C ((t:ℂ)⁻¹) * P).intervalIntegrable_mahlerMeasure
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi, IntegrableOn] at this
    simpa only [hQ] using this
  have hpos : ∀ t : ℝ, 0 ≤ ∫ θ, Real.log ‖1 + G θ / t‖ ∂μ := by
    intro t
    have := jensen (1 + C ((t:ℂ)⁻¹) * P) (by simp [h0])
    rw [intervalIntegral.integral_of_le h2pi] at this
    simpa only [hQ] using this
  have hprod : Integrable (Function.uncurry fun (t θ : ℝ) => Real.log ‖1 + G θ / t‖ * t ^ (q - 1))
      ((volume.restrict (Ioi 0)).prod μ) := by
    rw [integrable_prod_iff (by apply Measurable.aestronglyMeasurable
                                unfold Function.uncurry; fun_prop)]
    refine ⟨Eventually.of_forall fun t => (hint t).mul_const (t ^ (q - 1)), ?_⟩
    refine Integrable.mono' ((integrableOn_log_one_add hq hq1 hM0).const_mul (4 * Real.pi)) ?_ ?_
    · apply AEStronglyMeasurable.integral_prod_right' (f := fun x : ℝ × ℝ =>
        ‖Function.uncurry (fun (t θ : ℝ) => Real.log ‖1 + G θ / t‖ * t ^ (q - 1)) x‖)
      apply Measurable.aestronglyMeasurable
      unfold Function.uncurry; fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hL : 0 ≤ Real.log (1 + M / t) := Real.log_nonneg (by
        have : 0 ≤ M / t := by positivity
        linarith)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have e1 : ∀ θ, ‖Function.uncurry (fun (t θ : ℝ) => Real.log ‖1 + G θ / t‖ * t ^ (q - 1)) (t, θ)‖
          ≤ (2 * Real.log (1 + M / t) - Real.log ‖1 + G θ / t‖) * t ^ (q - 1) := by
        intro θ
        simp only [Function.uncurry]
        rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ t ^ (q - 1)), Real.norm_eq_abs]
        gcongr
        have hx : Real.log ‖1 + G θ / t‖ ≤ Real.log (1 + M / t) := by
          by_cases hz : ‖1 + G θ / t‖ = 0
          · rw [hz, Real.log_zero]; exact hL
          · refine Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)) ?_
            refine (norm_add_le _ _).trans ?_
            rw [norm_one, norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le]
            gcongr; exact hM θ
        rw [abs_le]; constructor <;> linarith
      have hi : Integrable (fun θ => (2 * Real.log (1 + M / t) - Real.log ‖1 + G θ / t‖) * t ^ (q - 1)) μ :=
        ((integrable_const _).sub (hint t)).mul_const _
      calc _ ≤ ∫ θ, (2 * Real.log (1 + M / t) - Real.log ‖1 + G θ / t‖) * t ^ (q - 1) ∂μ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hi
              (Eventually.of_forall e1)
        _ = (4 * Real.pi * Real.log (1 + M / t) - ∫ θ, Real.log ‖1 + G θ / t‖ ∂μ) * t ^ (q - 1) := by
            rw [integral_mul_const, integral_sub (integrable_const _) (hint t)]
            simp [Real.pi_pos.le]; left; ring
        _ ≤ 4 * Real.pi * (Real.log (1 + M / t) * t ^ (q - 1)) := by
            rw [← mul_assoc]; gcongr; linarith [hpos t]
  have h1 : C₀ q * ∫ θ, u q (G θ) ∂μ = ∫ t in Ioi (0:ℝ), ∫ θ, Real.log ‖1 + G θ / t‖ * t ^ (q - 1) ∂μ := by
    rw [integral_integral_swap hprod, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with θ hθ
    exact (mixture hq hq1 hθ).symm
  have h2 : 0 ≤ C₀ q * ∫ θ, u q (G θ) ∂μ := by
    rw [h1]
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    rw [integral_mul_const]
    exact mul_nonneg (hpos t) (by positivity)
  exact nonneg_of_mul_nonneg_right h2 (C₀_pos hq hq1)

theorem average_nonneg (hq : 0 < q) (hq1 : q < 1) (P : ℂ[X]) (h0 : P.coeff 0 = 0) :
    0 ≤ ∫ θ, u q (P.eval (circleMap 0 1 θ)) ∂μ := by
  obtain ⟨M, hM0, hM⟩ := exists_bound P
  set G : ℝ → ℂ := fun θ => P.eval (circleMap 0 1 θ) with hG
  have hGc : Continuous G := continuous_G P
  let bad : Set ℝ := {α | 0 < μ {θ | (G θ).arg = Real.pi - α}}
  have hbad : bad.Countable := by
    have h1 : {c : ℝ | 0 < μ {θ | (G θ).arg = c}}.Countable :=
      Measure.countable_meas_level_set_pos (Complex.measurable_arg.comp hGc.measurable)
    exact h1.preimage (f := fun α => Real.pi - α) (fun a b h => by simpa using h)
  have hex : ∀ n : ℕ, ∃ α : ℝ, 0 < α ∧ α < 1 / ((n:ℝ) + 1) ∧ α ∉ bad := by
    intro n
    have hd := hbad.dense_compl ℝ
    obtain ⟨α, h1, h2, h3⟩ := hd.exists_between (show (0:ℝ) < 1 / ((n:ℝ) + 1) by positivity)
    exact ⟨α, h2, h3, h1⟩
  choose α hα0 hα1 hα using hex
  have hlim : Tendsto α atTop (𝓝 0) :=
    squeeze_zero (fun n => (hα0 n).le) (fun n => (hα1 n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hstep : ∀ n, 0 ≤ ∫ θ, u q (Complex.exp (α n * Complex.I) * G θ) ∂μ := by
    intro n
    have := average_nonneg_of_ae hq hq1 (C (Complex.exp (α n * Complex.I)) * P) (by simp [h0]) ?_
    · simpa [hG] using this
    · have h1 : μ {θ | (G θ).arg = Real.pi - α n} = 0 := by
        have := hα n; simpa [bad] using this
      have h2 : ∀ᵐ θ ∂μ, (G θ).arg ≠ Real.pi - α n := by
        rw [ae_iff]; simpa using h1
      filter_upwards [h2] with θ hθ
      by_cases hz : G θ = 0
      · right; simp only [eval_mul, eval_C]; rw [show P.eval (circleMap 0 1 θ) = 0 from hz, mul_zero]
      left
      have he : (C (Complex.exp (α n * Complex.I)) * P).eval (circleMap 0 1 θ) =
          (‖G θ‖ : ℂ) * Complex.exp (((G θ).arg + α n : ℝ) * Complex.I) := by
        simp only [eval_mul, eval_C]
        conv_lhs => rw [show P.eval (circleMap 0 1 θ) = G θ from rfl, ← Complex.norm_mul_exp_arg_mul_I (G θ)]
        push_cast; rw [add_mul, Complex.exp_add]; ring
      rw [he, Complex.mem_slitPlane_iff]
      by_contra hcon
      push Not at hcon
      obtain ⟨h3, h4⟩ := hcon
      have hn : 0 < ‖G θ‖ := norm_pos_iff.2 hz
      rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h3
      rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h4
      have h5 : Real.sin ((G θ).arg + α n) = 0 := by
        rcases mul_eq_zero.1 h4 with h | h
        · exact absurd h hn.ne'
        · exact h
      have h6 : Real.cos ((G θ).arg + α n) ≤ 0 := by
        by_contra h; push Not at h; linarith [mul_pos hn h]
      have h7 : α n < 1 := (hα1 n).trans_le (by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
      have h8 := Complex.neg_pi_lt_arg (G θ)
      have h9 := Complex.arg_le_pi (G θ)
      have h10 := hα0 n
      have h11 := Real.pi_gt_three
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h5
      have k1 : (-1:ℝ) < k := by
        by_contra h; push Not at h; nlinarith
      have k2 : (k:ℝ) < 2 := by
        by_contra h; push Not at h; nlinarith
      have k1' : (-1:ℤ) < k := by exact_mod_cast k1
      have k2' : k < (2:ℤ) := by exact_mod_cast k2
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · rw [← hk] at h6; norm_num at h6
      · apply hθ; push_cast at hk; linarith
  have hconv : Tendsto (fun n => ∫ θ, u q (Complex.exp (α n * Complex.I) * G θ) ∂μ) atTop
      (𝓝 (∫ θ, u q (G θ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M ^ q) (fun n => ?_)
      (integrable_const _) (fun n => Eventually.of_forall fun θ => ?_)
      (Eventually.of_forall fun θ => ?_)
    · exact ((continuous_u hq).comp (continuous_const.mul hGc)).aestronglyMeasurable
    · refine (abs_u_le _).trans ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact Real.rpow_le_rpow (norm_nonneg _) (hM θ) hq.le
    · have h1 : Continuous fun a : ℝ => u q (Complex.exp (a * Complex.I) * G θ) :=
        (continuous_u hq).comp (by fun_prop)
      have := (h1.tendsto 0).comp hlim
      simpa [Function.comp_def] using this
  exact ge_of_tendsto' hconv hstep

end RieszTwoPhase
