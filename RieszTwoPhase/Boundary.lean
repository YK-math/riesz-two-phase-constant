module

public import RieszTwoPhase.HalfPlane
public import RieszTwoPhase.States

@[expose] public section

/-! # Boundary values of the extremal functions -/

open MeasureTheory Set Filter Topology ComplexConjugate

namespace RieszTwoPhase

variable {p s : ℝ}

/-- `log (-(t i))`. -/
lemma log_neg_mul_I_pos {t : ℝ} (ht : 0 < t) :
    Complex.log (-(t * Complex.I)) = Real.log |t| - Real.pi / 2 * Complex.I := by
  rw [abs_of_pos ht, show (-(t * Complex.I) : ℂ) = (t : ℝ) * (-Complex.I) by ring,
    Complex.log_ofReal_mul ht (by simp), Complex.log_neg_I]
  ring

lemma log_neg_mul_I_neg {t : ℝ} (ht : t < 0) :
    Complex.log (-(t * Complex.I)) = Real.log |t| + Real.pi / 2 * Complex.I := by
  rw [abs_of_neg ht, show (-(t * Complex.I) : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.log_ofReal_mul (by linarith) (by simp), Complex.log_I]

lemma log_unified {t : ℝ} (ht : t ≠ 0) : ∃ σ : ℝ, (0 < t ∧ σ = 1 ∨ t < 0 ∧ σ = -1) ∧
    Complex.log (-(t * Complex.I)) = Real.log |t| - (σ * (Real.pi / 2) : ℝ) * Complex.I := by
  rcases lt_or_gt_of_ne ht with h | h
  · refine ⟨-1, Or.inr ⟨h, rfl⟩, ?_⟩
    rw [log_neg_mul_I_neg h]; push_cast; ring
  · refine ⟨1, Or.inl ⟨h, rfl⟩, ?_⟩
    rw [log_neg_mul_I_pos h]; push_cast; ring

/-- The common logarithmic modulus. -/
noncomputable def Lg (A δ y : ℝ) : ℝ :=
  A * Real.log |y| + δ * (Real.log |y + 1| + Real.log |y - 1|)

/-- The first function. -/
noncomputable def Zb (l A δ lam : ℝ) : ℂ → ℂ :=
  pw ((l / 2 : ℝ)) (A : ℝ) (δ - lam * Complex.I) (δ + lam * Complex.I)

/-- Boundary values of the three functions. -/
lemma boundary (l A δ lam q : ℝ) {y : ℝ} (y0 : y ≠ 0) (y1 : y + 1 ≠ 0) (y2 : y - 1 ≠ 0) :
    ∃ φ ρ : ℝ, (|y| < 1 ∧ (φ = Real.pi * A ∨ φ = -(Real.pi * A)) ∧ ρ = Real.exp (-l - 2 * Real.pi * lam)
        ∨ 1 < |y| ∧ (φ = Real.pi * (A + 2 * δ) ∨ φ = -(Real.pi * (A + 2 * δ))) ∧ ρ = Real.exp (-l)) ∧
      ‖Zb (-l) A δ (-lam) (-(y * Complex.I))‖ = ρ * ‖Zb l A δ lam (-(y * Complex.I))‖ ∧
      ‖Zb l A δ lam (-(y * Complex.I))‖ * ‖Zb (-l) A δ (-lam) (-(y * Complex.I))‖ =
        Real.exp (-2 * Lg A δ y) ∧
      (Zb l A δ lam (-(y * Complex.I)) * Zb (-l) A δ (-lam) (-(y * Complex.I))).re =
        Real.exp (-2 * Lg A δ y) * Real.cos φ ∧
      (pw 0 ((2 * q * A : ℝ)) ((2 * q * δ : ℝ)) ((2 * q * δ : ℝ)) (-(y * Complex.I))).re =
        Real.exp (-2 * q * Lg A δ y) * Real.cos (q * φ) := by
  obtain ⟨σ₀, h0, e0⟩ := log_unified y0
  obtain ⟨σ₁, h1, e1⟩ := log_unified y1
  obtain ⟨σ₂, h2, e2⟩ := log_unified y2
  have r1 : -(y * Complex.I) - Complex.I = -(((y + 1 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have r2 : -(y * Complex.I) + Complex.I = -(((y - 1 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  -- the exponent of `Z`
  have hZ : ∀ l lam : ℝ, Zb l A δ lam (-(y * Complex.I)) =
      Complex.exp (((l / 2 - Lg A δ y + lam * (Real.pi / 2) * (σ₁ - σ₂) : ℝ) : ℂ) +
        ((A * σ₀ * (Real.pi / 2) + δ * (Real.pi / 2) * (σ₁ + σ₂) +
          lam * (Real.log |y + 1| - Real.log |y - 1|) : ℝ) : ℂ) * Complex.I) := by
    intro l lam
    unfold Zb pw Lg
    rw [r1, r2, e0, e1, e2]
    congr 1
    push_cast
    linear_combination (((lam:ℂ) * (Real.pi / 2) * (σ₂ - σ₁))) * Complex.I_sq
  have hn : ∀ l lam : ℝ, ‖Zb l A δ lam (-(y * Complex.I))‖ =
      Real.exp (l / 2 - Lg A δ y + lam * (Real.pi / 2) * (σ₁ - σ₂)) := by
    intro l lam
    rw [hZ, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_exp_ofReal]
  set φ := Real.pi * (A * σ₀ + δ * (σ₁ + σ₂)) with hφ
  refine ⟨φ, Real.exp (-l - lam * Real.pi * (σ₁ - σ₂)), ?_, ?_, ?_, ?_, ?_⟩
  · rcases lt_or_ge |y| 1 with h | h
    · left
      obtain ⟨h3, h4⟩ := abs_lt.1 h
      have s1 : σ₁ = 1 := by rcases h1 with h | h; exacts [h.2, absurd h.1 (by linarith)]
      have s2 : σ₂ = -1 := by rcases h2 with h | h; exacts [absurd h.1 (by linarith), h.2]
      refine ⟨h, ?_, ?_⟩
      · rcases h0 with ⟨_, h⟩ | ⟨_, h⟩
        · left; rw [hφ, s1, s2, h]; ring
        · right; rw [hφ, s1, s2, h]; ring
      · rw [s1, s2]; congr 1; ring
    · right
      have h' : 1 < |y| := by
        refine lt_of_le_of_ne h fun h3 => ?_
        rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).1 h3.symm with h4 | h4
        · exact y2 (by linarith)
        · exact y1 (by linarith)
      rcases lt_abs.1 h' with h3 | h3
      · have s0 : σ₀ = 1 := by rcases h0 with h | h; exacts [h.2, absurd h.1 (by linarith)]
        have s1 : σ₁ = 1 := by rcases h1 with h | h; exacts [h.2, absurd h.1 (by linarith)]
        have s2 : σ₂ = 1 := by rcases h2 with h | h; exacts [h.2, absurd h.1 (by linarith)]
        refine ⟨h', Or.inl ?_, ?_⟩
        · rw [hφ, s0, s1, s2]; ring
        · rw [s1, s2]; congr 1; ring
      · have s0 : σ₀ = -1 := by rcases h0 with h | h; exacts [absurd h.1 (by linarith), h.2]
        have s1 : σ₁ = -1 := by rcases h1 with h | h; exacts [absurd h.1 (by linarith), h.2]
        have s2 : σ₂ = -1 := by rcases h2 with h | h; exacts [absurd h.1 (by linarith), h.2]
        refine ⟨h', Or.inr ?_, ?_⟩
        · rw [hφ, s0, s1, s2]; ring
        · rw [s1, s2]; congr 1; ring
  · rw [hn, hn, ← Real.exp_add]; congr 1; ring
  · rw [hn, hn, ← Real.exp_add]; congr 1; ring
  · rw [hZ, hZ, ← Complex.exp_add]
    have : (((l / 2 - Lg A δ y + lam * (Real.pi / 2) * (σ₁ - σ₂) : ℝ) : ℂ) +
        ((A * σ₀ * (Real.pi / 2) + δ * (Real.pi / 2) * (σ₁ + σ₂) +
          lam * (Real.log |y + 1| - Real.log |y - 1|) : ℝ) : ℂ) * Complex.I) +
        (((-l / 2 - Lg A δ y + -lam * (Real.pi / 2) * (σ₁ - σ₂) : ℝ) : ℂ) +
        ((A * σ₀ * (Real.pi / 2) + δ * (Real.pi / 2) * (σ₁ + σ₂) +
          -lam * (Real.log |y + 1| - Real.log |y - 1|) : ℝ) : ℂ) * Complex.I) =
        ((-2 * Lg A δ y : ℝ) : ℂ) + (φ : ℂ) * Complex.I := by
      rw [hφ]; push_cast; ring
    rw [this, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
  · have : pw 0 ((2 * q * A : ℝ)) ((2 * q * δ : ℝ)) ((2 * q * δ : ℝ)) (-(y * Complex.I)) =
        Complex.exp (((-2 * q * Lg A δ y : ℝ) : ℂ) + ((q * φ : ℝ) : ℂ) * Complex.I) := by
      unfold pw Lg
      rw [r1, r2, e0, e1, e2, hφ]
      congr 1
      push_cast; ring
    rw [this, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]

/-- The state functions from the moduli and the phase. -/
lemma state_values (hs : 0 < s) {Z W : ℂ} {r L φ : ℝ} (hr : 0 < r) (h1 : ‖W‖ = r * ‖Z‖)
    (h2 : ‖Z‖ * ‖W‖ = Real.exp (-2 * L)) (h3 : (Z * W).re = Real.exp (-2 * L) * Real.cos φ) :
    (‖Z‖ ^ s + ‖W‖ ^ s) ^ (p / s) = Real.exp (-p * L) * (r ^ (-(p / 2)) * N p s r) ∧
    ‖Z + conj W‖ ^ p = Real.exp (-p * L) * (r ^ (-(p / 2)) * D p r φ) := by
  have hz : 0 ≤ ‖Z‖ := norm_nonneg Z
  have e1 : ‖Z‖ ^ 2 = Real.exp (-2 * L) * r⁻¹ := by
    rw [h1] at h2; rw [← h2]; field_simp
  have half : ∀ x : ℝ, 0 ≤ x → (x ^ 2) ^ (p / 2) = x ^ p := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; congr 1; push_cast; ring
  have e2 : ‖Z‖ ^ p = Real.exp (-p * L) * r ^ (-(p / 2)) := by
    rw [← half _ hz, e1, Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul,
      Real.inv_rpow hr.le, Real.rpow_neg hr.le]
    congr 2; ring
  constructor
  · have h4 : ‖Z‖ ^ s + ‖W‖ ^ s = ‖Z‖ ^ s * (1 + r ^ s) := by
      rw [h1, Real.mul_rpow hr.le hz]; ring
    have h5 : 0 ≤ r ^ s := by positivity
    rw [h4, Real.mul_rpow (by positivity) (by linarith), ← Real.rpow_mul hz,
      mul_div_cancel₀ _ hs.ne', e2, N, mul_assoc]
  · have h4 : ‖Z + conj W‖ ^ 2 = ‖Z‖ ^ 2 + ‖W‖ ^ 2 + 2 * (Z * W).re := by
      simp only [Complex.sq_norm, Complex.normSq_apply]
      simp; ring
    have h5 : ‖Z + conj W‖ ^ 2 = ‖Z‖ ^ 2 * (1 + r ^ 2 + 2 * r * Real.cos φ) := by
      rw [h4, h3, h1, mul_pow]
      have : Real.exp (-2 * L) = ‖Z‖ ^ 2 * r := by rw [e1]; field_simp
      rw [this]; ring
    rw [← half _ (norm_nonneg _), h5, Real.mul_rpow (by positivity) (base_nonneg _ _ hr.le),
      half _ hz, e2, D, mul_assoc]

end RieszTwoPhase
