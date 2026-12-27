module

public import Mathlib

@[expose] public section

/-! # Integrability of the weight `|y|^(-α) |y+1|^(-γ) |y-1|^(-γ)` -/

open MeasureTheory Set Filter Topology

namespace RieszTwoPhase

/-- The weight dominating the boundary values. -/
noncomputable def wt (α γ y : ℝ) : ℝ := |y| ^ (-α) * |y + 1| ^ (-γ) * |y - 1| ^ (-γ)

lemma wt_nonneg (α γ y : ℝ) : 0 ≤ wt α γ y := by unfold wt; positivity

lemma measurable_wt (α γ : ℝ) : Measurable (wt α γ) := by unfold wt; fun_prop

lemma wt_even (α γ y : ℝ) : wt α γ (-y) = wt α γ y := by
  unfold wt
  rw [abs_neg, show -y + 1 = -(y - 1) by ring, show -y - 1 = -(y + 1) by ring, abs_neg, abs_neg]
  ring

lemma integrable_even {g : ℝ → ℝ} (he : ∀ y, g (-y) = g y) (h : IntegrableOn g (Ioi 0)) :
    Integrable g := by
  have h1 : IntegrableOn g (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, he, neg_preimage, neg_Iic, neg_zero]
    exact (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 h
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
  exact h1.union h

lemma integrable_trunc {r : ℝ} (hr : r < 1) (R : ℝ) :
    Integrable ((Icc (-R) R).indicator fun y : ℝ => |y| ^ (-r)) := by
  refine integrable_even (fun y => ?_) ?_
  · by_cases hy : y ∈ Icc (-R) R
    · have : -y ∈ Icc (-R) R := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [indicator_of_mem hy, indicator_of_mem this, abs_neg]
    · have : -y ∉ Icc (-R) R := fun h => hy ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [indicator_of_notMem hy, indicator_of_notMem this]
  · rcases le_or_gt R 0 with hR | hR
    · refine ((integrable_zero ℝ ℝ volume).integrableOn (s := Ioi 0)).congr_fun (fun y hy => ?_) measurableSet_Ioi
      have hy0 : 0 < y := hy
      rw [indicator_of_notMem]
      · rfl
      · intro h; linarith [h.2]
    have h1 : IntegrableOn (fun y : ℝ => y ^ (-r)) (Ioc 0 R) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have h2 : Integrable ((Ioc 0 R).indicator fun y : ℝ => y ^ (-r)) :=
      (integrable_indicator_iff measurableSet_Ioc).2 h1
    refine (h2.integrableOn (s := Ioi 0)).congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy0 : 0 < y := hy
    by_cases h : y ≤ R
    · rw [indicator_of_mem (show y ∈ Ioc 0 R from ⟨hy0, h⟩),
        indicator_of_mem (show y ∈ Icc (-R) R from ⟨by linarith, h⟩), abs_of_pos hy0]
    · rw [indicator_of_notMem (show y ∉ Ioc 0 R from fun h' => h h'.2),
        indicator_of_notMem (show y ∉ Icc (-R) R from fun h' => h h'.2)]

lemma rpow_neg_le_two {x a : ℝ} (hx : 1 / 2 ≤ x) (ha : 0 ≤ a) (ha1 : a ≤ 1) : x ^ (-a) ≤ 2 := by
  calc x ^ (-a) ≤ (1 / 2 : ℝ) ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hx (by linarith)
    _ = 2 ^ a := by rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
    _ ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
    _ = 2 := Real.rpow_one 2

lemma integrable_wt {α γ : ℝ} (hα : 0 ≤ α) (hα1 : α < 1) (hγ : 0 ≤ γ) (hγ1 : γ < 1)
    (h : 1 < α + 2 * γ) : Integrable (wt α γ) := by
  refine integrable_even (wt_even α γ) ?_
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 2 by norm_num)]
  refine IntegrableOn.union ?_ ?_
  · have h1 := (integrable_trunc hα1 5)
    have h2 := (integrable_trunc hγ1 5).comp_sub_right 1
    refine Integrable.mono' (((h1.add h2).const_mul 2).integrableOn (s := Ioc 0 2))
      (measurable_wt α γ).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    obtain ⟨hy0, hy2⟩ := hy
    rw [Real.norm_of_nonneg (wt_nonneg _ _ _), Pi.add_apply,
      indicator_of_mem (show y ∈ Icc (-5:ℝ) 5 from ⟨by linarith, by linarith⟩),
      indicator_of_mem (show y - 1 ∈ Icc (-5:ℝ) 5 from ⟨by linarith, by linarith⟩)]
    have h3 : |y + 1| ^ (-γ) ≤ 1 := by
      rw [abs_of_pos (by linarith)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have p1 : 0 ≤ |y| ^ (-α) := by positivity
    have p2 : 0 ≤ |y - 1| ^ (-γ) := by positivity
    have p3 : 0 ≤ |y + 1| ^ (-γ) := by positivity
    have h4 : wt α γ y ≤ |y| ^ (-α) * |y - 1| ^ (-γ) := by
      unfold wt
      calc _ = |y + 1| ^ (-γ) * (|y| ^ (-α) * |y - 1| ^ (-γ)) := by ring
        _ ≤ 1 * (|y| ^ (-α) * |y - 1| ^ (-γ)) := by gcongr
        _ = _ := one_mul _
    refine h4.trans ?_
    rcases le_total (1 / 2) y with h5 | h5
    · have : |y| ^ (-α) ≤ 2 := rpow_neg_le_two (by rw [abs_of_pos hy0]; exact h5) hα hα1.le
      nlinarith
    · have : |y - 1| ^ (-γ) ≤ 2 :=
        rpow_neg_le_two (by rw [abs_of_neg (by linarith)]; linarith) hγ hγ1.le
      nlinarith
  · have h1 := (integrableOn_Ioi_rpow_of_lt (show -(α + 2 * γ) < -1 by linarith)
      (show (0:ℝ) < 2 by norm_num)).const_mul 2
    refine Integrable.mono' h1 (measurable_wt α γ).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy2 : 2 < y := hy
    have hy0 : 0 < y := by linarith
    rw [Real.norm_of_nonneg (wt_nonneg _ _ _)]
    have h2 : |y + 1| ^ (-γ) ≤ y ^ (-γ) := by
      rw [abs_of_pos (by linarith)]
      exact Real.rpow_le_rpow_of_nonpos hy0 (by linarith) (by linarith)
    have h3 : |y - 1| ^ (-γ) ≤ 2 * y ^ (-γ) := by
      rw [abs_of_pos (by linarith)]
      calc (y - 1) ^ (-γ) ≤ (1 / 2 * y) ^ (-γ) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
        _ = (1 / 2 : ℝ) ^ (-γ) * y ^ (-γ) := Real.mul_rpow (by norm_num) hy0.le
        _ ≤ 2 * y ^ (-γ) := by gcongr; exact rpow_neg_le_two le_rfl hγ hγ1.le
    unfold wt
    rw [abs_of_pos hy0]
    calc _ ≤ y ^ (-α) * y ^ (-γ) * (2 * y ^ (-γ)) := by gcongr
      _ = 2 * y ^ (-(α + 2 * γ)) := by
          rw [show -(α + 2 * γ) = -α + -γ + -γ by ring, Real.rpow_add hy0, Real.rpow_add hy0]; ring

end RieszTwoPhase
