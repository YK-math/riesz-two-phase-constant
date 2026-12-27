module

public import RieszTwoPhase.Boundary
public import RieszTwoPhase.PolyBound

@[expose] public section

/-! # The lower bound -/

open MeasureTheory Set Filter Topology ComplexConjugate Metric

namespace RieszTwoPhase

variable {p s : ℝ}

/-- `C` is an admissible constant. -/
def Admissible (p s C : ℝ) : Prop :=
  ∀ f g h : UnitAddCircle → ℂ, MemLp f (ENNReal.ofReal p) AddCircle.haarAddCircle →
    MemLp g (ENNReal.ofReal p) AddCircle.haarAddCircle →
    MemLp h (ENNReal.ofReal p) AddCircle.haarAddCircle → IsSplit f g h →
    eLpNorm (comb s g h) (ENNReal.ofReal p) AddCircle.haarAddCircle ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) AddCircle.haarAddCircle

/-- The inequality for functions from the disk algebra. -/
lemma disk_ineq (hp : 1 < p) (hs : 0 < s) {C : ℝ} (hC : 0 ≤ C) (H : Admissible p s C) {Z W : ℂ → ℂ}
    (hZ : DiffContOnCl ℂ Z (ball 0 1)) (hW : DiffContOnCl ℂ W (ball 0 1)) :
    ∫ x, (‖Z (e x)‖ ^ s + ‖W (e x)‖ ^ s) ^ (p / s) ∂AddCircle.haarAddCircle ≤
      C ^ p * ∫ x, ‖Z (e x) + conj (e x * W (e x))‖ ^ p ∂AddCircle.haarAddCircle := by
  have cZ := continuous_disk hZ
  have cW : Continuous fun x => conj (e x * W (e x)) :=
    Complex.continuous_conj.comp (continuous_e.mul (continuous_disk hW))
  have cf : Continuous fun x => Z (e x) + conj (e x * W (e x)) := cZ.add cW
  have h1 := H _ _ _ (memLp_cont cf _) (memLp_cont cZ _) (memLp_cont cW _) (isSplit_disk hZ hW)
  rw [eLpNorm_eq hp (memLp_cont (continuous_comb hs cZ cW) _), eLpNorm_eq hp (memLp_cont cf _),
    ← ENNReal.ofReal_mul hC] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have h3 := Real.rpow_le_rpow (by positivity) h2 (by linarith : 0 ≤ p)
  have p0 : p ≠ 0 := by linarith
  rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), one_div_mul_cancel p0, Real.rpow_one, Real.rpow_one] at h3
  refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))) h3
  beta_reduce
  rw [Real.norm_of_nonneg (comb_nonneg _ _ _), comb_rpow, Complex.norm_conj, norm_mul, norm_e, one_mul]

lemma one_le_of_admissible (hp : 1 < p) (hs : 0 < s) {C : ℝ} (hC : 0 ≤ C) (H : Admissible p s C) :
    1 ≤ C ^ p := by
  have := disk_ineq hp hs hC H (Z := fun _ => 1) (W := fun _ => 0) diffContOnCl_const
    diffContOnCl_const
  simpa [Real.zero_rpow hs.ne'] using this

lemma wt_eq {A δ y : ℝ} (y0 : y ≠ 0) (y1 : y + 1 ≠ 0) (y2 : y - 1 ≠ 0) :
    Real.exp (-p * Lg A δ y) = wt (p * A) (p * δ) y := by
  rw [wt, Real.rpow_def_of_pos (abs_pos.2 y0), Real.rpow_def_of_pos (abs_pos.2 y1),
    Real.rpow_def_of_pos (abs_pos.2 y2), ← Real.exp_add, ← Real.exp_add, Lg]
  congr 1; ring

lemma split_integral {w F : ℝ → ℝ} (hw : Integrable w) (ca cb : ℝ)
    (hF : F =ᵐ[volume] fun y => w y * (if |y| < 1 then ca else cb)) :
    ∫ y, F y = ca * (∫ y in {y | |y| < 1}, w y) + cb * ∫ y in {y : ℝ | |y| < 1}ᶜ, w y := by
  have hm : MeasurableSet {y : ℝ | |y| < 1} := measurableSet_lt (by fun_prop) measurable_const
  have e1 : EqOn (fun y => w y * (if |y| < 1 then ca else cb)) (fun y => ca * w y) {y | |y| < 1} := by
    intro y hy
    have hy' : |y| < 1 := hy
    simp only [hy', if_true]; ring
  have e2 : EqOn (fun y => w y * (if |y| < 1 then ca else cb)) (fun y => cb * w y)
      {y : ℝ | |y| < 1}ᶜ := by
    intro y hy
    have hy' : ¬ |y| < 1 := hy
    simp only [hy', if_false]; ring
  have i : Integrable fun y => w y * (if |y| < 1 then ca else cb) := by
    rw [← integrableOn_univ, ← union_compl_self {y : ℝ | |y| < 1}]
    exact ((hw.const_mul ca).integrableOn.congr_fun e1.symm hm).union
      ((hw.const_mul cb).integrableOn.congr_fun e2.symm hm.compl)
  rw [integral_congr_ae hF, ← integral_add_compl hm i, setIntegral_congr_fun hm e1,
    setIntegral_congr_fun hm.compl e2, integral_const_mul, integral_const_mul]

lemma D_neg (r t : ℝ) : D p r (-t) = D p r t := by unfold D; rw [Real.cos_neg]

theorem lower_two (hp : 1 < p) (hp2 : p < 2) (hs : 0 < s) {C : ℝ} (hC : 0 ≤ C)
    (H : Admissible p s C) {x : ℝ} (hx : x ∈ twoSet p s) : x ≤ C ^ p := by
  obtain ⟨r₁, r₂, a, b, h1, _, h2, _, ha, ha', hb, hb', rfl⟩ := hx
  have hpi := Real.pi_pos
  have p0 : 0 < p := by linarith
  set A := a / Real.pi with hA
  set δ := (b - a) / (2 * Real.pi) with hδ
  set lam := (Real.log r₂ - Real.log r₁) / (2 * Real.pi) with hlam
  set l := -Real.log r₂ with hl
  have hab : a < b := ha'.trans hb
  have A0 : 0 ≤ A := by positivity
  have δ0 : 0 ≤ δ := div_nonneg (by linarith) (by positivity)
  have hpa : p * a < Real.pi := by have := (lt_div_iff₀ p0).1 ha'; linarith
  have hpb : Real.pi < p * b := by have := (div_lt_iff₀ p0).1 hb; linarith
  have A1 : p * A < 1 := by rw [hA, ← mul_div_assoc, div_lt_one hpi]; exact hpa
  have δ1 : p * δ < 1 := by
    rw [hδ, ← mul_div_assoc, div_lt_one (by positivity)]; nlinarith
  have hAδ' : Real.pi * (A + 2 * δ) = b := by rw [hA, hδ]; field_simp; ring
  have hA' : Real.pi * A = a := by rw [hA]; field_simp
  have Aδ : 1 < p * (A + 2 * δ) := by
    have : p * (A + 2 * δ) * Real.pi = p * b := by rw [← hAδ']; ring
    by_contra h
    push Not at h
    nlinarith
  have ρ1 : Real.exp (-l - 2 * Real.pi * lam) = r₁ := by
    have : -l - 2 * Real.pi * lam = Real.log r₁ := by rw [hl, hlam]; field_simp; ring
    rw [this, Real.exp_log h1]
  have ρ2 : Real.exp (-l) = r₂ := by rw [hl, neg_neg, Real.exp_log h2]
  -- limits
  let Zf := Zb l A δ lam
  let Wf := Zb (-l) A δ (-lam)
  have bN : ∀ z X Y : ℂ, ∀ m : ℝ, ‖z‖ = 1 → ‖X‖ ≤ m → ‖Y‖ ≤ m →
      ‖(‖X‖ ^ s + ‖Y‖ ^ s) ^ (p / s)‖ ≤ 2 ^ (p / s) * m ^ p := by
    intro z X Y m _ hX hY
    have hm : 0 ≤ m := (norm_nonneg _).trans hX
    have e1 := Real.rpow_le_rpow (norm_nonneg _) hX hs.le
    have e2 := Real.rpow_le_rpow (norm_nonneg _) hY hs.le
    rw [Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (2 * m ^ s) ^ (p / s) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ = _ := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hm,
            mul_div_cancel₀ _ hs.ne']
  have bD : ∀ z X Y : ℂ, ∀ m : ℝ, ‖z‖ = 1 → ‖X‖ ≤ m → ‖Y‖ ≤ m →
      ‖‖X + conj (z * Y)‖ ^ p‖ ≤ 2 ^ p * m ^ p := by
    intro z X Y m hz hX hY
    have hm : 0 ≤ m := (norm_nonneg _).trans hX
    rw [Real.norm_of_nonneg (by positivity), ← Real.mul_rpow (by norm_num) hm]
    refine Real.rpow_le_rpow (norm_nonneg _) ((norm_add_le _ _).trans ?_) p0.le
    rw [Complex.norm_conj, norm_mul, hz, one_mul]; linarith
  have cN : Continuous fun x : ℂ × ℂ × ℂ => (‖x.2.1‖ ^ s + ‖x.2.2‖ ^ s) ^ (p / s) :=
    ((Continuous.rpow_const (by fun_prop) fun _ => Or.inr hs.le).add
      (Continuous.rpow_const (by fun_prop) fun _ => Or.inr hs.le)).rpow_const
        fun _ => Or.inr (by positivity)
  have cD : Continuous fun x : ℂ × ℂ × ℂ => ‖x.2.1 + conj (x.1 * x.2.2)‖ ^ p :=
    Continuous.rpow_const (continuous_norm.comp ((continuous_fst.comp continuous_snd).add
      (Complex.continuous_conj.comp (continuous_fst.mul (continuous_snd.comp continuous_snd)))))
      fun _ => Or.inr p0.le
  have LN := limit p0 A0 A1 δ0 δ1 Aδ (c₀ := (l / 2 : ℝ)) (c₁ := (A : ℝ))
    (c₂ := δ - lam * Complex.I) (c₃ := δ + lam * Complex.I) (d₀ := (-l / 2 : ℝ)) (d₁ := (A : ℝ))
    (d₂ := δ - (-lam : ℝ) * Complex.I) (d₃ := δ + (-lam : ℝ) * Complex.I)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ X Y => (‖X‖ ^ s + ‖Y‖ ^ s) ^ (p / s)) cN bN
  have LD := limit p0 A0 A1 δ0 δ1 Aδ (c₀ := (l / 2 : ℝ)) (c₁ := (A : ℝ))
    (c₂ := δ - lam * Complex.I) (c₃ := δ + lam * Complex.I) (d₀ := (-l / 2 : ℝ)) (d₁ := (A : ℝ))
    (d₂ := δ - (-lam : ℝ) * Complex.I) (d₃ := δ + (-lam : ℝ) * Complex.I)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun z X Y => ‖X + conj (z * Y)‖ ^ p) cD bD
  have main := le_of_tendsto_of_tendsto' LN (LD.const_mul (C ^ p)) (fun n => by
    have hT := Tn_pos n
    have := disk_ineq hp hs hC H
      (diffContOnCl_dw (l / 2 : ℝ) (A : ℝ) (δ - lam * Complex.I) (δ + lam * Complex.I)
        (by simpa using A0) (by simpa using δ0) (by simpa using δ0) hT)
      (diffContOnCl_dw (-l / 2 : ℝ) (A : ℝ) (δ - (-lam : ℝ) * Complex.I) (δ + (-lam : ℝ) * Complex.I)
        (by simpa using A0) (by simpa using δ0) (by simpa using δ0) hT)
    rw [smul_eq_mul, smul_eq_mul]
    calc _ ≤ Real.pi * Tn n * _ := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring)
  change (∫ y : ℝ, (‖Zf (-(y * Complex.I))‖ ^ s + ‖Wf (-(y * Complex.I))‖ ^ s) ^ (p / s)) ≤
    C ^ p * ∫ y : ℝ, ‖Zf (-(y * Complex.I)) + conj (1 * Wf (-(y * Complex.I)))‖ ^ p at main
  -- values
  set q := p / 2 with hq
  have hw := integrable_wt (α := p * A) (γ := p * δ) (by positivity) A1 (by positivity) δ1 (by linarith)
  have hae : ∀ᵐ y : ℝ, y ≠ 0 ∧ y + 1 ≠ 0 ∧ y - 1 ≠ 0 := by
    filter_upwards [ae_ne 0, ae_ne (-1), ae_ne 1] with y y0 y1 y2
    exact ⟨y0, fun h => y1 (by linarith), fun h => y2 (by linarith)⟩
  have vals : ∀ᵐ y : ℝ,
      (‖Zf (-(y * Complex.I))‖ ^ s + ‖Wf (-(y * Complex.I))‖ ^ s) ^ (p / s) =
        wt (p * A) (p * δ) y * (if |y| < 1 then r₁ ^ (-q) * N p s r₁ else r₂ ^ (-q) * N p s r₂) ∧
      ‖Zf (-(y * Complex.I)) + conj (1 * Wf (-(y * Complex.I)))‖ ^ p =
        wt (p * A) (p * δ) y * (if |y| < 1 then r₁ ^ (-q) * D p r₁ a else r₂ ^ (-q) * D p r₂ b) ∧
      (pw 0 ((2 * q * A : ℝ)) ((2 * q * δ : ℝ)) ((2 * q * δ : ℝ)) (-(y * Complex.I))).re =
        wt (p * A) (p * δ) y * (if |y| < 1 then Real.cos (q * a) else Real.cos (q * b)) := by
    filter_upwards [hae] with y ⟨y0, y1, y2⟩
    obtain ⟨φ, ρ, hc, b1, b2, b3, b4⟩ := boundary l A δ lam q y0 y1 y2
    rw [show -2 * q * Lg A δ y = -p * Lg A δ y by rw [hq]; ring, wt_eq y0 y1 y2] at b4
    rcases hc with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
    · rw [ρ1] at h5; rw [hA'] at h4; subst h5
      obtain ⟨v1, v2⟩ := state_values (p := p) hs h1 b1 b2 b3
      rw [wt_eq y0 y1 y2] at v1 v2
      simp only [h3, if_true, one_mul]
      refine ⟨v1, ?_, ?_⟩
      · rw [v2]; rcases h4 with h | h <;> rw [h]; rw [D_neg]
      · rw [b4]; rcases h4 with h | h <;> rw [h]; rw [mul_neg, Real.cos_neg]
    · rw [ρ2] at h5; rw [hAδ'] at h4; subst h5
      obtain ⟨v1, v2⟩ := state_values (p := p) hs h2 b1 b2 b3
      rw [wt_eq y0 y1 y2] at v1 v2
      simp only [not_lt.2 h3.le, if_false, one_mul]
      refine ⟨v1, ?_, ?_⟩
      · rw [v2]; rcases h4 with h | h <;> rw [h]; rw [D_neg]
      · rw [b4]; rcases h4 with h | h <;> rw [h]; rw [mul_neg, Real.cos_neg]
  set Ja := ∫ y in {y : ℝ | |y| < 1}, wt (p * A) (p * δ) y with hJa
  set Jb := ∫ y in {y : ℝ | |y| < 1}ᶜ, wt (p * A) (p * δ) y with hJb
  rw [split_integral hw _ _ (vals.mono fun y h => h.1),
    split_integral hw _ _ (vals.mono fun y h => h.2.1)] at main
  have hzero : Real.cos (q * a) * Ja + Real.cos (q * b) * Jb = 0 := by
    rw [← split_integral hw _ _ (vals.mono fun y h => h.2.2)]
    have e2q : 2 * q = p := by rw [hq]; ring
    have h0 := integral_pw_zero (A := 2 * q * A) (δ := 2 * q * δ) (c₀ := 0)
      (c₁ := ((2 * q * A : ℝ))) (c₂ := ((2 * q * δ : ℝ))) (c₃ := ((2 * q * δ : ℝ)))
      (by rw [e2q]; positivity) (by rw [e2q]; exact A1) (by rw [e2q]; positivity)
      (by rw [e2q]; exact δ1) (by rw [e2q]; linarith) (Complex.ofReal_re _) (Complex.ofReal_re _)
      (Complex.ofReal_re _)
    have hi : Integrable fun y : ℝ => pw 0 ((2 * q * A : ℝ)) ((2 * q * δ : ℝ)) ((2 * q * δ : ℝ))
        (-(y * Complex.I)) := by
      refine Integrable.mono' (hw.const_mul (pc 0 ((2 * q * A : ℝ)) ((2 * q * δ : ℝ))
        ((2 * q * δ : ℝ)))) ?_ ?_
      · apply Measurable.aestronglyMeasurable
        unfold pw; fun_prop
      · filter_upwards [hae] with y ⟨y0, y1, y2⟩
        have r1 : -(y * Complex.I) - Complex.I = -(((y + 1 : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        have r2 : -(y * Complex.I) + Complex.I = -(((y - 1 : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        have nn : ∀ t : ℝ, ‖-((t : ℂ) * Complex.I)‖ = |t| := by intro t; simp
        have := norm_pw_le 0 ((2 * q * A : ℝ)) ((2 * q * δ : ℝ)) ((2 * q * δ : ℝ))
          (w := -(y * Complex.I)) (norm_pos_iff.1 (by rw [nn]; exact abs_pos.2 y0))
          (norm_pos_iff.1 (by rw [r1, nn]; exact abs_pos.2 y1))
          (norm_pos_iff.1 (by rw [r2, nn]; exact abs_pos.2 y2))
        rw [r1, r2, nn, nn, nn, Complex.ofReal_re, Complex.ofReal_re, e2q] at this
        rw [e2q]
        exact this
    have h1 := integral_re hi
    rw [h0] at h1
    simpa using h1
  have Ja0 : 0 ≤ Ja := setIntegral_nonneg (measurableSet_lt (by fun_prop) measurable_const)
    fun y _ => wt_nonneg _ _ _
  have Jb0 : 0 ≤ Jb := setIntegral_nonneg (measurableSet_lt (by fun_prop) measurable_const).compl
    fun y _ => wt_nonneg _ _ _
  have Jpos : 0 < Ja + Jb := by
    have e1 : Ja + Jb = ∫ y, wt (p * A) (p * δ) y :=
      integral_add_compl (measurableSet_lt (by fun_prop) measurable_const) hw
    rw [e1]
    refine lt_of_le_of_ne (integral_nonneg fun y => wt_nonneg _ _ _) fun h => ?_
    have h3 := (integral_eq_zero_iff_of_nonneg (fun y => wt_nonneg _ _ _) hw).1 h.symm
    obtain ⟨y, h4, y0, y1, y2⟩ := (h3.and hae).exists
    have h5 : 0 < wt (p * A) (p * δ) y := by
      rw [← wt_eq y0 y1 y2]; exact Real.exp_pos _
    exact h5.ne' h4
  -- algebra
  have Bb := B_neg hp hp2 h2 hb hb'
  have Ba := B_pos hp h1 ha ha'
  have ra : 0 < r₁ ^ q := Real.rpow_pos_of_pos h1 _
  have rb : 0 < r₂ ^ q := Real.rpow_pos_of_pos h2 _
  have eBa : B p r₁ a = r₁ ^ q * Real.cos (q * a) := rfl
  have eBb : B p r₂ b = r₂ ^ q * Real.cos (q * b) := rfl
  have ca : 0 < Real.cos (q * a) := by
    rw [eBa] at Ba; by_contra h; push Not at h
    linarith [mul_nonpos_of_nonneg_of_nonpos ra.le h]
  have cb : Real.cos (q * b) < 0 := by
    rw [eBb] at Bb; by_contra h; push Not at h; linarith [mul_nonneg rb.le h]
  have Ja1 : 0 < Ja := by
    refine lt_of_le_of_ne Ja0 fun h => ?_
    rw [← h] at hzero Jpos
    rw [mul_zero, zero_add] at hzero
    rcases mul_eq_zero.1 hzero with h | h <;> linarith
  rw [div_le_iff₀ (two_den_pos hp hp2 h1 h2 ha ha' hb hb'), eBa, eBb]
  rw [Real.rpow_neg h1.le, Real.rpow_neg h2.le] at main
  have k0 : 0 < r₁ ^ q * r₂ ^ q * (-Real.cos (q * b)) / Ja := by
    have : 0 < -Real.cos (q * b) := by linarith
    positivity
  have m2 := mul_le_mul_of_nonneg_left main k0.le
  have eJb : Jb = Real.cos (q * a) * Ja / (-Real.cos (q * b)) := by
    rw [eq_div_iff (by linarith)]; linarith
  have key : ∀ u v : ℝ, r₁ ^ q * r₂ ^ q * (-Real.cos (q * b)) / Ja *
      ((r₁ ^ q)⁻¹ * u * Ja + (r₂ ^ q)⁻¹ * v * Jb) =
      -(r₂ ^ q * Real.cos (q * b)) * u + r₁ ^ q * Real.cos (q * a) * v := by
    intro u v
    rw [eJb]
    have := cb.ne
    field_simp
    ring
  rw [key, mul_left_comm, key] at m2
  exact m2

theorem lower_one (hp : 1 < p) (hp2 : p < 2) (hs : 0 < s) {C : ℝ} (hC : 0 ≤ C)
    (H : Admissible p s C) {x : ℝ} (hx : x ∈ oneSet p s) : x ≤ C ^ p := by
  obtain ⟨r, t, hr, hr1, ht, ht', hB, rfl⟩ := hx
  have p0 : 0 < p := by linarith
  rcases hr.eq_or_lt with rfl | hr0
  · have : N p s 0 / D p 0 t = 1 := by simp [N, D, Real.zero_rpow hs.ne']
    rw [this]; exact one_le_of_admissible hp hs hC H
  have hDp := D_pos_of_B_zero hp hp2 hr ht ht' hB
  have htp : t = Real.pi / p := by
    rcases lt_trichotomy t (Real.pi / p) with h | h | h
    · exact absurd hB (B_pos hp hr0 ht h).ne'
    · exact h
    · exact absurd hB (B_neg hp hp2 hr0 h ht').ne
  have hpi := Real.pi_pos
  have h0 : 0 < Real.pi / p := by positivity
  have h1 := pi_div_lt hp
  have hc : Real.cos (p / 2 * t) = 0 := by
    rw [htp, show p / 2 * (Real.pi / p) = Real.pi / 2 by field_simp, Real.cos_pi_div_two]
  have hs1 : Real.sin (p / 2 * t) = 1 := by
    rw [htp, show p / 2 * (Real.pi / p) = Real.pi / 2 by field_simp, Real.sin_pi_div_two]
  have cD : Continuous fun a => D p r a := by
    unfold D
    exact Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by positivity)
  -- the symmetric two-state quotients
  have hq : ∀ η : ℝ, 0 < η → η < Real.pi / p → η < Real.pi - Real.pi / p →
      2 * N p s r ≤ C ^ p * (D p r (t - η) + D p r (t + η)) := by
    intro η h2 h3 h4
    have hm : _ ≤ C ^ p := lower_two hp hp2 hs hC H (x := (-B p r (t + η) * N p s r + B p r (t - η) * N p s r) /
        (-B p r (t + η) * D p r (t - η) + B p r (t - η) * D p r (t + η)))
      ⟨r, r, t - η, t + η, hr0, hr1, hr0, hr1, by linarith, by linarith, by linarith, by linarith, rfl⟩
    rw [div_le_iff₀ (two_den_pos hp hp2 hr0 hr0 (by linarith) (by linarith) (by linarith)
      (by linarith))] at hm
    have b1 : B p r (t - η) = r ^ (p / 2) * Real.sin (p / 2 * η) := by
      unfold B; rw [mul_sub, Real.cos_sub, hc, hs1]; ring
    have b2 : -B p r (t + η) = r ^ (p / 2) * Real.sin (p / 2 * η) := by
      unfold B; rw [mul_add, Real.cos_add, hc, hs1]; ring
    have b0 : 0 < B p r (t - η) := B_pos hp hr0 (by linarith) (by linarith)
    rw [b2, ← b1] at hm
    have : B p r (t - η) * (2 * N p s r) ≤
        B p r (t - η) * (C ^ p * (D p r (t - η) + D p r (t + η))) := by linarith
    exact le_of_mul_le_mul_left this b0
  have hl : Tendsto (fun η => C ^ p * (D p r (t - η) + D p r (t + η))) (𝓝[>] 0)
      (𝓝 (C ^ p * (D p r t + D p r t))) := by
    have c : Continuous fun η => C ^ p * (D p r (t - η) + D p r (t + η)) :=
      continuous_const.mul ((cD.comp (by fun_prop)).add (cD.comp (by fun_prop)))
    have := c.tendsto 0
    simp only [sub_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h5 : 2 * N p s r ≤ C ^ p * (D p r t + D p r t) := by
    refine ge_of_tendsto hl ?_
    have hpos : 0 < min (Real.pi / p) (Real.pi - Real.pi / p) := lt_min h0 (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hpos] with η hη
    exact hq η hη.1 (hη.2.trans_le (min_le_left _ _)) (hη.2.trans_le (min_le_right _ _))
  rw [div_le_iff₀ hDp]; linarith

end RieszTwoPhase
