module

public import RieszTwoPhase.Transfer
public import RieszTwoPhase.Weight

@[expose] public section

/-! # Products of powers on the right half-plane and their pull-back to the disk -/

open MeasureTheory Set Filter Topology ComplexConjugate Metric

namespace RieszTwoPhase

/-- `exp (c₀ - c₁ log w - c₂ log (w - i) - c₃ log (w + i))`. -/
noncomputable def pw (c₀ c₁ c₂ c₃ w : ℂ) : ℂ :=
  Complex.exp (c₀ - c₁ * Complex.log w - c₂ * Complex.log (w - Complex.I) -
    c₃ * Complex.log (w + Complex.I))

lemma re_mul_log (c w : ℂ) : (c * Complex.log w).re = c.re * Real.log ‖w‖ - c.im * w.arg := by
  rw [Complex.mul_re, Complex.log_re, Complex.log_im]

/-- The constant in the bound for `pw`. -/
noncomputable def pc (c₀ c₁ c₂ c₃ : ℂ) : ℝ :=
  Real.exp (c₀.re + Real.pi * (|c₁.im| + |c₂.im| + |c₃.im|))

lemma pc_pos (c₀ c₁ c₂ c₃ : ℂ) : 0 < pc c₀ c₁ c₂ c₃ := Real.exp_pos _

lemma im_arg_le (c w : ℂ) : c.im * w.arg ≤ Real.pi * |c.im| := by
  have h1 := Complex.abs_arg_le_pi w
  calc c.im * w.arg ≤ |c.im * w.arg| := le_abs_self _
    _ = |c.im| * |w.arg| := abs_mul _ _
    _ ≤ |c.im| * Real.pi := by gcongr
    _ = _ := mul_comm _ _

lemma norm_pw_le (c₀ c₁ c₂ c₃ : ℂ) {w : ℂ} (h0 : w ≠ 0) (h1 : w - Complex.I ≠ 0)
    (h2 : w + Complex.I ≠ 0) :
    ‖pw c₀ c₁ c₂ c₃ w‖ ≤ pc c₀ c₁ c₂ c₃ *
      (‖w‖ ^ (-c₁.re) * ‖w - Complex.I‖ ^ (-c₂.re) * ‖w + Complex.I‖ ^ (-c₃.re)) := by
  rw [pw, Complex.norm_exp, pc, Real.rpow_def_of_pos (norm_pos_iff.2 h0),
    Real.rpow_def_of_pos (norm_pos_iff.2 h1), Real.rpow_def_of_pos (norm_pos_iff.2 h2),
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  simp only [Complex.sub_re, re_mul_log]
  have := im_arg_le c₁ w
  have := im_arg_le c₂ (w - Complex.I)
  have := im_arg_le c₃ (w + Complex.I)
  linarith

lemma ne_of_re {w : ℂ} (h : 0 < w.re) : w ≠ 0 := by rintro rfl; simp at h

lemma differentiableAt_pw (c₀ c₁ c₂ c₃ : ℂ) {w : ℂ} (h0 : w ∈ Complex.slitPlane)
    (h1 : w - Complex.I ∈ Complex.slitPlane) (h2 : w + Complex.I ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (pw c₀ c₁ c₂ c₃) w := by
  unfold pw
  have := differentiableAt_id.clog h0
  have := (differentiableAt_id.sub_const Complex.I).clog h1
  have := (differentiableAt_id.add_const Complex.I).clog h2
  refine DifferentiableAt.cexp ?_
  exact ((((differentiableAt_const _).sub ((differentiableAt_id.clog h0).const_mul _)).sub
    (((differentiableAt_id.sub_const Complex.I).clog h1).const_mul _)).sub
    (((differentiableAt_id.add_const Complex.I).clog h2).const_mul _))

/-- The map from the disk to the half-plane. -/
noncomputable def hw (T : ℝ) (z : ℂ) : ℂ := (1 / T : ℝ) + T * ((1 - z) / (1 + z))

lemma re_cayley {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ ((1 - z) / (1 + z)).re := by
  have h1 : ((1 - z) / (1 + z)).re = (1 - ‖z‖ ^ 2) / Complex.normSq (1 + z) := by
    rw [Complex.div_re, Complex.sq_norm]
    simp only [Complex.normSq_apply]
    simp; ring
  rw [h1]
  have : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  exact div_nonneg (by linarith) (Complex.normSq_nonneg _)

lemma re_hw {T : ℝ} (hT : 0 < T) {z : ℂ} (hz : ‖z‖ ≤ 1) : 1 / T ≤ (hw T z).re := by
  unfold hw
  rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  have := mul_nonneg hT.le (re_cayley hz)
  linarith

/-- The pull-back to the disk. -/
noncomputable def dw (c₀ c₁ c₂ c₃ : ℂ) (T : ℝ) (z : ℂ) : ℂ :=
  (1 + z) / 2 * pw c₀ c₁ c₂ c₃ (hw T z)

lemma differentiableAt_dw (c₀ c₁ c₂ c₃ : ℂ) {T : ℝ} (hT : 0 < T) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hz1 : 1 + z ≠ 0) : DifferentiableAt ℂ (dw c₀ c₁ c₂ c₃ T) z := by
  have hre : 0 < (hw T z).re := lt_of_lt_of_le (by positivity) (re_hw hT hz)
  have h1 : DifferentiableAt ℂ (hw T) z := by
    unfold hw
    fun_prop (disch := exact hz1)
  have h2 := differentiableAt_pw c₀ c₁ c₂ c₃ (w := hw T z) (Or.inl hre)
    (Or.inl (by simpa using hre)) (Or.inl (by simpa using hre))
  have h3 : DifferentiableAt ℂ (fun z => pw c₀ c₁ c₂ c₃ (hw T z)) z :=
    DifferentiableAt.comp (g := pw c₀ c₁ c₂ c₃) z h2 h1
  have h4 : DifferentiableAt ℂ (fun z : ℂ => (1 + z) / 2) z := by fun_prop
  exact h4.mul h3

lemma norm_pw_bdd (c₀ c₁ c₂ c₃ : ℂ) (h1 : 0 ≤ c₁.re) (h2 : 0 ≤ c₂.re) (h3 : 0 ≤ c₃.re)
    {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : ε ≤ w.re) :
    ‖pw c₀ c₁ c₂ c₃ w‖ ≤ pc c₀ c₁ c₂ c₃ * (ε ^ (-c₁.re) * ε ^ (-c₂.re) * ε ^ (-c₃.re)) := by
  have a0 : 0 < w.re := hε.trans_le hw
  have b1 : (w - Complex.I).re = w.re := by simp
  have b2 : (w + Complex.I).re = w.re := by simp
  have e0 : ε ≤ ‖w‖ := hw.trans (Complex.re_le_norm w)
  have e1 : ε ≤ ‖w - Complex.I‖ := by have := Complex.re_le_norm (w - Complex.I); linarith
  have e2 : ε ≤ ‖w + Complex.I‖ := by have := Complex.re_le_norm (w + Complex.I); linarith
  refine (norm_pw_le c₀ c₁ c₂ c₃ (ne_of_re a0) (ne_of_re (b1 ▸ a0)) (ne_of_re (b2 ▸ a0))).trans ?_
  have := (pc_pos c₀ c₁ c₂ c₃).le
  have k : ∀ {x a : ℝ}, ε ≤ x → 0 ≤ a → x ^ (-a) ≤ ε ^ (-a) := fun hx ha =>
    Real.rpow_le_rpow_of_nonpos hε hx (by linarith)
  exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (k e0 h1) (k e1 h2) (by positivity)
    (by positivity)) (k e2 h3) (by positivity) (by positivity)) this

lemma diffContOnCl_dw (c₀ c₁ c₂ c₃ : ℂ) (h1 : 0 ≤ c₁.re) (h2 : 0 ≤ c₂.re) (h3 : 0 ≤ c₃.re)
    {T : ℝ} (hT : 0 < T) : DiffContOnCl ℂ (dw c₀ c₁ c₂ c₃ T) (ball 0 1) := by
  constructor
  · intro z hz
    have hz' : ‖z‖ < 1 := by simpa using hz
    refine (differentiableAt_dw c₀ c₁ c₂ c₃ hT hz'.le ?_).differentiableWithinAt
    intro h
    have : z = -1 := by linear_combination h
    rw [this] at hz'; simp at hz'
  · rw [closure_ball _ one_ne_zero]
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    by_cases h : 1 + z = 0
    · have h0 : dw c₀ c₁ c₂ c₃ T z = 0 := by unfold dw; rw [h]; simp
      rw [ContinuousWithinAt, h0]
      set M := pc c₀ c₁ c₂ c₃ * ((1 / T) ^ (-c₁.re) * (1 / T) ^ (-c₂.re) * (1 / T) ^ (-c₃.re))
      refine squeeze_zero_norm' (a := fun ζ => ‖(1 + ζ) / 2‖ * M) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with ζ hζ
        have hζ' : ‖ζ‖ ≤ 1 := by simpa using hζ
        unfold dw
        rw [norm_mul]
        gcongr
        exact norm_pw_bdd c₀ c₁ c₂ c₃ h1 h2 h3 (by positivity) (re_hw hT hζ')
      · have hc : Continuous fun ζ : ℂ => ‖(1 + ζ) / 2‖ * M := by fun_prop
        have := hc.tendsto z
        simp only [h, zero_div, norm_zero, zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
    · exact (differentiableAt_dw c₀ c₁ c₂ c₃ hT hz' h).continuousAt.continuousWithinAt

lemma one_add_zp {T : ℝ} (hT : 0 < T) (y : ℝ) : 1 + zp T y = 2 * T / (T - y * Complex.I) := by
  have := sub_ne T y hT
  unfold zp; field_simp; ring

lemma norm_zp {T : ℝ} (hT : 0 < T) (y : ℝ) : ‖zp T y‖ = 1 := by
  have h : (T + y * Complex.I : ℂ) = conj (T - y * Complex.I : ℂ) := by simp
  unfold zp
  rw [norm_div, h, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (sub_ne T y hT))]

lemma hw_zp {T : ℝ} (hT : 0 < T) (y : ℝ) : hw T (zp T y) = (1 / T : ℝ) - y * Complex.I := by
  have h := sub_ne T y hT
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  unfold hw
  rw [one_add_zp hT]
  unfold zp
  field_simp
  ring

/-- Uniform bound for the pull-back on the line. -/
lemma norm_dw_le {c₀ c₁ c₂ c₃ : ℂ} {A δ : ℝ} (h1 : c₁.re = A) (h2 : c₂.re = δ) (h3 : c₃.re = δ)
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) {T : ℝ} (hT : 0 < T) {y : ℝ} (y0 : y ≠ 0) (y1 : y + 1 ≠ 0)
    (y2 : y - 1 ≠ 0) :
    ‖dw c₀ c₁ c₂ c₃ T (zp T y)‖ ≤ pc c₀ c₁ c₂ c₃ * (|y| ^ (-A) * |y + 1| ^ (-δ) * |y - 1| ^ (-δ)) := by
  have hf : ‖(1 + zp T y) / 2‖ ≤ 1 := by
    rw [norm_div]
    have := norm_add_le (1:ℂ) (zp T y)
    rw [norm_zp hT, norm_one] at this
    rw [Complex.norm_ofNat, div_le_one (by norm_num)]; linarith
  have a0 : |y| ≤ ‖hw T (zp T y)‖ := by
    have := Complex.abs_im_le_norm (hw T (zp T y))
    rwa [hw_zp hT, show ((1 / T : ℝ) - y * Complex.I : ℂ).im = -y by simp, abs_neg, ← hw_zp hT] at this
  have a1 : |y + 1| ≤ ‖hw T (zp T y) - Complex.I‖ := by
    have := Complex.abs_im_le_norm (hw T (zp T y) - Complex.I)
    rwa [hw_zp hT, show ((1 / T : ℝ) - y * Complex.I - Complex.I : ℂ).im = -(y + 1) by simp; ring,
      abs_neg, ← hw_zp hT] at this
  have a2 : |y - 1| ≤ ‖hw T (zp T y) + Complex.I‖ := by
    have := Complex.abs_im_le_norm (hw T (zp T y) + Complex.I)
    rwa [hw_zp hT, show ((1 / T : ℝ) - y * Complex.I + Complex.I : ℂ).im = -(y - 1) by simp; ring,
      abs_neg, ← hw_zp hT] at this
  have b0 := abs_pos.2 y0
  have b1 := abs_pos.2 y1
  have b2 := abs_pos.2 y2
  have k : ∀ {x x' a : ℝ}, 0 < x → x ≤ x' → 0 ≤ a → x' ^ (-a) ≤ x ^ (-a) := fun h0 hx ha =>
    Real.rpow_le_rpow_of_nonpos h0 hx (by linarith)
  have hpc := (pc_pos c₀ c₁ c₂ c₃).le
  unfold dw
  rw [norm_mul]
  calc _ ≤ 1 * ‖pw c₀ c₁ c₂ c₃ (hw T (zp T y))‖ := by gcongr
    _ ≤ _ := by
      rw [one_mul]
      refine (norm_pw_le c₀ c₁ c₂ c₃ (norm_pos_iff.1 (b0.trans_le a0))
        (norm_pos_iff.1 (b1.trans_le a1)) (norm_pos_iff.1 (b2.trans_le a2))).trans ?_
      rw [h1, h2, h3]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (k b0 a0 hA) (k b1 a1 hδ)
        (by positivity) (by positivity)) (k b2 a2 hδ) (by positivity) (by positivity)) hpc

/-- The scales `T = n + 1`. -/
noncomputable def Tn (n : ℕ) : ℝ := (n : ℝ) + 1

lemma Tn_pos (n : ℕ) : 0 < Tn n := by unfold Tn; positivity

lemma tendsto_Tn : Tendsto Tn atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

lemma tendsto_inv_Tn : Tendsto (fun n => 1 / Tn n) atTop (𝓝 0) := by
  simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_Tn

lemma tendsto_zp (y : ℝ) : Tendsto (fun n => zp (Tn n) y) atTop (𝓝 1) := by
  have h : ∀ n, zp (Tn n) y =
      (1 + (1 / Tn n : ℝ) * (y * Complex.I)) / (1 - (1 / Tn n : ℝ) * (y * Complex.I)) := by
    intro n
    have h1 : (Tn n : ℂ) ≠ 0 := by exact_mod_cast (Tn_pos n).ne'
    have h2 : (Tn n + y * Complex.I : ℂ) = Tn n * (1 + (1 / Tn n : ℝ) * (y * Complex.I)) := by
      push_cast; field_simp
    have h3 : (Tn n - y * Complex.I : ℂ) = Tn n * (1 - (1 / Tn n : ℝ) * (y * Complex.I)) := by
      push_cast; field_simp
    rw [zp, h2, h3, mul_div_mul_left _ _ h1]
  simp only [h]
  have h1 : Tendsto (fun n => (((1 / Tn n : ℝ) : ℂ) * (y * Complex.I))) atTop (𝓝 0) := by
    have := ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_Tn).mul_const (y * Complex.I)
    simpa using this
  have := (h1.const_add 1).div (h1.const_sub 1) (by simp)
  simpa [Pi.div_def] using this

lemma slit_neg_mul_I {t : ℝ} (ht : t ≠ 0) : -((t : ℂ) * Complex.I) ∈ Complex.slitPlane :=
  Or.inr (by simpa using ht)

lemma tendsto_dw (c₀ c₁ c₂ c₃ : ℂ) {y : ℝ} (y0 : y ≠ 0) (y1 : y + 1 ≠ 0) (y2 : y - 1 ≠ 0) :
    Tendsto (fun n => dw c₀ c₁ c₂ c₃ (Tn n) (zp (Tn n) y)) atTop
      (𝓝 (pw c₀ c₁ c₂ c₃ (-(y * Complex.I)))) := by
  have h1 : Tendsto (fun n => hw (Tn n) (zp (Tn n) y)) atTop (𝓝 (-(y * Complex.I))) := by
    simp only [fun n => hw_zp (Tn_pos n) y]
    have := ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_Tn).sub_const (y * Complex.I)
    simpa using this
  have h2 : ContinuousAt (pw c₀ c₁ c₂ c₃) (-(y * Complex.I)) := by
    refine (differentiableAt_pw c₀ c₁ c₂ c₃ (slit_neg_mul_I y0) ?_ ?_).continuousAt
    · have := slit_neg_mul_I y1
      convert this using 1; push_cast; ring
    · have := slit_neg_mul_I y2
      convert this using 1; push_cast; ring
  have h3 : Tendsto (fun n => (1 + zp (Tn n) y) / 2) atTop (𝓝 1) := by
    have := ((tendsto_zp y).const_add 1).div_const 2
    convert this using 2; norm_num
  have := h3.mul (h2.tendsto.comp h1)
  rwa [one_mul] at this

lemma ae_ne (c : ℝ) : ∀ᵐ y : ℝ, y ≠ c := by
  rw [ae_iff]; simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma continuous_zp {T : ℝ} (hT : 0 < T) : Continuous fun y : ℝ => zp T y := by
  have c1 : Continuous fun y : ℝ => (T + y * Complex.I : ℂ) := by fun_prop
  have c2 : Continuous fun y : ℝ => (T - y * Complex.I : ℂ) := by fun_prop
  exact c1.div c2 fun y => sub_ne T y hT

/-- The limit of the normalized circle integrals. -/
lemma limit {p A δ B : ℝ} (hp : 0 < p) (hA : 0 ≤ A) (hA1 : p * A < 1) (hδ : 0 ≤ δ)
    (hδ1 : p * δ < 1) (hAδ : 1 < p * (A + 2 * δ))
    {c₀ c₁ c₂ c₃ d₀ d₁ d₂ d₃ : ℂ} (h1 : c₁.re = A) (h2 : c₂.re = δ) (h3 : c₃.re = δ)
    (k1 : d₁.re = A) (k2 : d₂.re = δ) (k3 : d₃.re = δ)
    (Ψ : ℂ → ℂ → ℂ → E) (hΨ : Continuous fun x : ℂ × ℂ × ℂ => Ψ x.1 x.2.1 x.2.2)
    (hb : ∀ z X Y : ℂ, ∀ m : ℝ, ‖z‖ = 1 → ‖X‖ ≤ m → ‖Y‖ ≤ m → ‖Ψ z X Y‖ ≤ B * m ^ p) :
    Tendsto (fun n => (Real.pi * Tn n) • ∫ x, Ψ (e x) (dw c₀ c₁ c₂ c₃ (Tn n) (e x))
        (dw d₀ d₁ d₂ d₃ (Tn n) (e x)) ∂AddCircle.haarAddCircle) atTop
      (𝓝 (∫ y : ℝ, Ψ 1 (pw c₀ c₁ c₂ c₃ (-(y * Complex.I))) (pw d₀ d₁ d₂ d₃ (-(y * Complex.I))))) := by
  set M := max (pc c₀ c₁ c₂ c₃) (pc d₀ d₁ d₂ d₃) with hM
  have hM0 : 0 < M := lt_max_of_lt_left (pc_pos _ _ _ _)
  have hpi := Real.pi_pos
  have hB : 0 ≤ B := by
    have := hb 1 0 0 1 (by simp) (by simp) (by simp)
    rw [Real.one_rpow, mul_one] at this
    exact (norm_nonneg _).trans this
  have hEq : ∀ n, (Real.pi * Tn n) • ∫ x, Ψ (e x) (dw c₀ c₁ c₂ c₃ (Tn n) (e x))
        (dw d₀ d₁ d₂ d₃ (Tn n) (e x)) ∂AddCircle.haarAddCircle =
      ∫ y : ℝ, (Tn n ^ 2 / (Tn n ^ 2 + y ^ 2)) • Ψ (zp (Tn n) y)
        (dw c₀ c₁ c₂ c₃ (Tn n) (zp (Tn n) y)) (dw d₀ d₁ d₂ d₃ (Tn n) (zp (Tn n) y)) := by
    intro n
    have hT := Tn_pos n
    have h0 := transfer hT (fun z => Ψ z (dw c₀ c₁ c₂ c₃ (Tn n) z) (dw d₀ d₁ d₂ d₃ (Tn n) z))
    beta_reduce at h0
    rw [h0, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [smul_smul]; congr 1
    have : 0 < Tn n ^ 2 + y ^ 2 := by positivity
    field_simp
  simp only [hEq]
  have hzc : ∀ n, Continuous fun y : ℝ => zp (Tn n) y := by
    exact fun n => continuous_zp (Tn_pos n)
  refine tendsto_integral_of_dominated_convergence
    (fun y => B * M ^ p * wt (p * A) (p * δ) y) (fun n => ?_)
    ((integrable_wt (by positivity) hA1 (by positivity) hδ1 (by linarith)).const_mul _)
    (fun n => ?_) ?_
  · have hT := Tn_pos n
    have cc : ∀ {a₀ a₁ a₂ a₃ : ℂ}, a₁.re = A → a₂.re = δ → a₃.re = δ →
        Continuous fun y : ℝ => dw a₀ a₁ a₂ a₃ (Tn n) (zp (Tn n) y) := by
      intro a₀ a₁ a₂ a₃ i1 i2 i3
      refine (diffContOnCl_dw a₀ a₁ a₂ a₃ (i1 ▸ hA) (i2 ▸ hδ) (i3 ▸ hδ)
        hT).continuousOn.comp_continuous (hzc n) fun y => ?_
      rw [closure_ball _ one_ne_zero]; simp [norm_zp hT]
    have m0 : Continuous fun y : ℝ => Tn n ^ 2 + y ^ 2 := by fun_prop
    have m1 : Continuous fun y : ℝ => Tn n ^ 2 / (Tn n ^ 2 + y ^ 2) :=
      continuous_const.div m0 fun y =>
        (add_pos_of_pos_of_nonneg (pow_pos hT 2) (sq_nonneg y)).ne'
    have m2 : Continuous fun y : ℝ => (zp (Tn n) y, dw c₀ c₁ c₂ c₃ (Tn n) (zp (Tn n) y),
        dw d₀ d₁ d₂ d₃ (Tn n) (zp (Tn n) y)) :=
      (hzc n).prodMk ((cc h1 h2 h3).prodMk (cc k1 k2 k3))
    have m3 : Continuous fun y : ℝ => Ψ (zp (Tn n) y) (dw c₀ c₁ c₂ c₃ (Tn n) (zp (Tn n) y))
        (dw d₀ d₁ d₂ d₃ (Tn n) (zp (Tn n) y)) := hΨ.comp m2
    exact (m1.smul m3).aestronglyMeasurable
  · filter_upwards [ae_ne 0, ae_ne (-1), ae_ne 1] with y y0 y1 y2
    have y1' : y + 1 ≠ 0 := fun h => y1 (by linarith)
    have y2' : y - 1 ≠ 0 := fun h => y2 (by linarith)
    have hT := Tn_pos n
    set m := |y| ^ (-A) * |y + 1| ^ (-δ) * |y - 1| ^ (-δ) with hm
    have hm0 : 0 ≤ m := by positivity
    have b1 := (norm_dw_le (c₀ := c₀) h1 h2 h3 hA hδ hT y0 y1' y2').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ (pc d₀ d₁ d₂ d₃)) hm0)
    have b2 := (norm_dw_le (c₀ := d₀) k1 k2 k3 hA hδ hT y0 y1' y2').trans
      (mul_le_mul_of_nonneg_right (le_max_right (pc c₀ c₁ c₂ c₃) _) hm0)
    have b3 := hb _ _ _ _ (norm_zp hT y) b1 b2
    have b4 : m ^ p = wt (p * A) (p * δ) y := by
      rw [hm, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
        (by positivity), ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
        ← Real.rpow_mul (abs_nonneg _), wt]
      congr 2 <;> ring_nf
    rw [← hM, Real.mul_rpow hM0.le hm0, b4] at b3
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have b5 : Tn n ^ 2 / (Tn n ^ 2 + y ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [sq_nonneg y]
    calc _ ≤ 1 * ‖Ψ (zp (Tn n) y) (dw c₀ c₁ c₂ c₃ (Tn n) (zp (Tn n) y))
            (dw d₀ d₁ d₂ d₃ (Tn n) (zp (Tn n) y))‖ := by gcongr
      _ ≤ _ := by rw [one_mul]; linarith
  · filter_upwards [ae_ne 0, ae_ne (-1), ae_ne 1] with y y0 y1 y2
    have y1' : y + 1 ≠ 0 := fun h => y1 (by linarith)
    have y2' : y - 1 ≠ 0 := fun h => y2 (by linarith)
    have g1 : Tendsto (fun n => Tn n ^ 2 / (Tn n ^ 2 + y ^ 2)) atTop (𝓝 1) := by
      have h : ∀ n, Tn n ^ 2 / (Tn n ^ 2 + y ^ 2) = 1 / (1 + (1 / Tn n) ^ 2 * y ^ 2) := by
        intro n; have := Tn_pos n; field_simp
      simp only [h]
      have := (((tendsto_inv_Tn.pow 2).mul_const (y ^ 2)).const_add 1)
      have := (tendsto_const_nhds (x := (1:ℝ))).div this (by simp)
      simpa [Pi.div_def] using this
    have g2 := (hΨ.tendsto (1, pw c₀ c₁ c₂ c₃ (-(y * Complex.I)), pw d₀ d₁ d₂ d₃ (-(y * Complex.I)))).comp
      ((tendsto_zp y).prodMk_nhds ((tendsto_dw c₀ c₁ c₂ c₃ y0 y1' y2').prodMk_nhds
        (tendsto_dw d₀ d₁ d₂ d₃ y0 y1' y2')))
    have := g1.smul g2
    rw [one_smul] at this
    exact this

/-- The mean value property in the limit. -/
lemma integral_pw_zero {A δ : ℝ} (hA : 0 ≤ A) (hA1 : A < 1) (hδ : 0 ≤ δ) (hδ1 : δ < 1)
    (hAδ : 1 < A + 2 * δ) {c₀ c₁ c₂ c₃ : ℂ} (h1 : c₁.re = A) (h2 : c₂.re = δ) (h3 : c₃.re = δ) :
    ∫ y : ℝ, pw c₀ c₁ c₂ c₃ (-(y * Complex.I)) = 0 := by
  have hl := limit (p := 1) (B := 1) (c₀ := c₀) (d₀ := c₀) one_pos hA (by linarith) hδ (by linarith)
    (by linarith) h1 h2 h3 h1 h2 h3 (fun _ X _ => X) (by fun_prop)
    (fun z X Y m _ hX _ => by rw [Real.rpow_one, one_mul]; exact hX)
  refine tendsto_nhds_unique hl ?_
  have hmv : ∀ n, ∫ x, dw c₀ c₁ c₂ c₃ (Tn n) (e x) ∂AddCircle.haarAddCircle =
      dw c₀ c₁ c₂ c₃ (Tn n) 0 := fun n =>
    mean_value (diffContOnCl_dw c₀ c₁ c₂ c₃ (h1 ▸ hA) (h2 ▸ hδ) (h3 ▸ hδ) (Tn_pos n))
  simp only [hmv]
  have ht : Tendsto (fun n => Real.pi * pc c₀ c₁ c₂ c₃ * Tn n ^ (-(A + 2 * δ - 1))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (show 0 < A + 2 * δ - 1 by linarith)).comp tendsto_Tn).const_mul
      (Real.pi * pc c₀ c₁ c₂ c₃)
    simpa using this
  refine squeeze_zero_norm (fun n => ?_) ht
  have hT := Tn_pos n
  have hpi := Real.pi_pos
  have hre : Tn n ≤ (hw (Tn n) 0).re := by
    have : 0 < 1 / Tn n := by positivity
    unfold hw; simp; positivity
  have hb := norm_pw_bdd c₀ c₁ c₂ c₃ (h1 ▸ hA) (h2 ▸ hδ) (h3 ▸ hδ) hT hre
  rw [h1, h2, h3] at hb
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h4 : ‖dw c₀ c₁ c₂ c₃ (Tn n) 0‖ ≤ ‖pw c₀ c₁ c₂ c₃ (hw (Tn n) 0)‖ := by
    unfold dw; rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    norm_num
  have h5 : Tn n * (Tn n ^ (-A) * Tn n ^ (-δ) * Tn n ^ (-δ)) = Tn n ^ (-(A + 2 * δ - 1)) := by
    rw [show -(A + 2 * δ - 1) = 1 + (-A + -δ + -δ) by ring, Real.rpow_add hT, Real.rpow_add hT,
      Real.rpow_add hT, Real.rpow_one]
  calc _ ≤ Real.pi * Tn n * (pc c₀ c₁ c₂ c₃ * (Tn n ^ (-A) * Tn n ^ (-δ) * Tn n ^ (-δ))) := by
        gcongr; exact h4.trans hb
    _ = Real.pi * pc c₀ c₁ c₂ c₃ * (Tn n * (Tn n ^ (-A) * Tn n ^ (-δ) * Tn n ^ (-δ))) := by ring
    _ = _ := by rw [h5]

end RieszTwoPhase
