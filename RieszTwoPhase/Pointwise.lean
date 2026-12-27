module

public import RieszTwoPhase.States
public import RieszTwoPhase.LogMix

@[expose] public section

open Real Set ComplexConjugate

namespace RieszTwoPhase

variable {p s : ℝ}

lemma sq_rpow_half {l : ℝ} (hl : 0 ≤ l) : (l ^ 2) ^ (p / 2) = l ^ p := by
  rw [← rpow_natCast, ← rpow_mul hl]; congr 1; push_cast; ring

lemma norm_add_conj_sq (z w : ℂ) :
    ‖z + conj w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (z * w).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp; ring

/-- The three state functions in terms of two complex numbers. -/
lemma scale (hs : 0 < s) (z w : ℂ) (hz : z ≠ 0) :
    (‖z‖ ^ s + ‖w‖ ^ s) ^ (p / s) = ‖z‖ ^ p * N p s (‖w‖ / ‖z‖) ∧
    ‖z + conj w‖ ^ p = ‖z‖ ^ p * D p (‖w‖ / ‖z‖) |(z * w).arg| ∧
    u (p / 2) (z * w) = ‖z‖ ^ p * B p (‖w‖ / ‖z‖) |(z * w).arg| := by
  have hl : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hw := norm_nonneg w
  have hr : 0 ≤ ‖w‖ / ‖z‖ := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ‖z‖ ^ s + ‖w‖ ^ s = ‖z‖ ^ s * (1 + (‖w‖ / ‖z‖) ^ s) := by
      rw [div_rpow hw hl.le]; field_simp
    have h2 : 0 ≤ (‖w‖ / ‖z‖) ^ s := rpow_nonneg hr s
    rw [h1, mul_rpow (by positivity) (by linarith), ← rpow_mul hl.le, N]
    congr 2; field_simp
  · have h1 : ‖z + conj w‖ ^ 2 = ‖z‖ ^ 2 * (1 + (‖w‖ / ‖z‖) ^ 2 + 2 * (‖w‖ / ‖z‖) *
        cos |(z * w).arg|) := by
      rw [norm_add_conj_sq, cos_abs]
      have : (z * w).re = ‖z‖ * ‖w‖ * cos (z * w).arg := by
        rw [← norm_mul, Complex.norm_mul_cos_arg]
      rw [this]; field_simp
    have h2 : ‖z + conj w‖ ^ p = (‖z + conj w‖ ^ 2) ^ (p / 2) :=
      (sq_rpow_half (norm_nonneg _)).symm
    rw [h2, h1, mul_rpow (by positivity) (base_nonneg _ _ hr), sq_rpow_half hl.le]
    rfl
  · unfold u B
    have h1 : ‖z * w‖ = ‖z‖ ^ 2 * (‖w‖ / ‖z‖) := by rw [norm_mul]; field_simp
    have hc : cos (p / 2 * (z * w).arg) = cos (p / 2 * |(z * w).arg|) := by
      rcases abs_cases (z * w).arg with h | h <;> rw [h.1]
      rw [mul_neg, cos_neg]
    rw [h1, mul_rpow (by positivity) hr, sq_rpow_half hl.le, mul_assoc, hc]

theorem pointwise (hp : 1 < p) (hp2 : p < 2) (hs : 0 < s) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ z w : ℂ,
      κ * u (p / 2) (z * w) ≤ K p s * ‖z + conj w‖ ^ p - (‖z‖ ^ s + ‖w‖ ^ s) ^ (p / s) := by
  obtain ⟨κ, hκ, h⟩ := exists_kappa hp hp2 hs
  refine ⟨κ, hκ, ?_⟩
  have main : ∀ z w : ℂ, ‖w‖ ≤ ‖z‖ →
      κ * u (p / 2) (z * w) ≤ K p s * ‖z + conj w‖ ^ p - (‖z‖ ^ s + ‖w‖ ^ s) ^ (p / s) := by
    intro z w hzw
    by_cases hz : z = 0
    · subst hz
      have hw : w = 0 := by simpa using hzw
      subst hw
      have h1 : p / s ≠ 0 := by have : 0 < p := by linarith
                                positivity
      simp [u, zero_rpow hs.ne', zero_rpow h1, zero_rpow (by linarith : p ≠ 0),
        zero_rpow (by linarith : p / 2 ≠ 0)]
    · have hl : 0 < ‖z‖ := norm_pos_iff.2 hz
      obtain ⟨e1, e2, e3⟩ := scale (p := p) hs z w hz
      rw [e1, e2, e3]
      have := h (‖w‖ / ‖z‖) |(z * w).arg| (by positivity) ((div_le_one hl).2 hzw) (abs_nonneg _)
        (Complex.abs_arg_le_pi _)
      have := mul_le_mul_of_nonneg_left this (rpow_pos_of_pos hl p).le
      linarith
  intro z w
  rcases le_total ‖w‖ ‖z‖ with hzw | hzw
  · exact main z w hzw
  · have := main w z hzw
    have h1 : ‖w + conj z‖ = ‖z + conj w‖ := by
      rw [← Complex.norm_conj (w + conj z)]; simp [add_comm]
    rwa [mul_comm w z, h1, add_comm (‖w‖ ^ s)] at this

end RieszTwoPhase
