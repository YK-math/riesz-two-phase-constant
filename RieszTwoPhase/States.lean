module

public import RieszTwoPhase.Defs

@[expose] public section

open Real Set

namespace RieszTwoPhase

variable {p s : ℝ}

lemma N_pos (r : ℝ) (hr : 0 ≤ r) : 0 < N p s r := by
  unfold N; have := rpow_nonneg hr s; positivity

lemma base_nonneg (r t : ℝ) (hr : 0 ≤ r) : 0 ≤ 1 + r ^ 2 + 2 * r * cos t := by
  nlinarith [neg_one_le_cos t, sq_nonneg (1 - r)]

lemma D_nonneg (r t : ℝ) (hr : 0 ≤ r) : 0 ≤ D p r t := rpow_nonneg (base_nonneg r t hr) _

lemma D_pos (r t : ℝ) (hr : 0 ≤ r) (h0 : 0 ≤ t) (ht : t < π) : 0 < D p r t := by
  apply rpow_pos_of_pos
  have h1 : -1 < cos t := by
    rw [← cos_pi]; exact cos_lt_cos_of_nonneg_of_le_pi h0 le_rfl ht
  rcases hr.eq_or_lt with rfl | hr
  · norm_num
  · nlinarith [sq_nonneg (1 - r), mul_pos hr (by linarith : 0 < 1 + cos t)]

lemma pi_div_lt (hp : 1 < p) : π / p < π := div_lt_self pi_pos hp

lemma B_pos (hp : 1 < p) {r t : ℝ} (hr : 0 < r) (h0 : 0 ≤ t) (ht : t < π / p) : 0 < B p r t := by
  apply mul_pos (rpow_pos_of_pos hr _)
  have : p / 2 * t < π / 2 := by
    have := (lt_div_iff₀ (by linarith : 0 < p)).1 ht; linarith
  exact cos_pos_of_mem_Ioo ⟨by have : 0 ≤ p / 2 * t := by positivity
                               linarith [pi_pos], this⟩

lemma B_neg (hp : 1 < p) (hp2 : p < 2) {r t : ℝ} (hr : 0 < r) (h0 : π / p < t) (ht : t ≤ π) :
    B p r t < 0 := by
  apply mul_neg_of_pos_of_neg (rpow_pos_of_pos hr _)
  have h1 : π / 2 < p / 2 * t := by
    have := (div_lt_iff₀ (by linarith : 0 < p)).1 h0; linarith
  exact cos_neg_of_pi_div_two_lt_of_lt h1 (by nlinarith [pi_pos])

lemma D_pos_of_B_zero (hp : 1 < p) (hp2 : p < 2) {r t : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ t) (ht : t ≤ π)
    (hB : B p r t = 0) : 0 < D p r t := by
  rcases hr.eq_or_lt with rfl | hr'
  · simp [D]
  · apply D_pos r t hr h0
    by_contra h
    have : t = π := le_antisymm ht (not_lt.1 h)
    exact (B_neg hp hp2 hr' (this ▸ pi_div_lt hp) ht).ne hB

lemma continuous_N (hs : 0 < s) (hp : 0 < p) : Continuous (fun r : ℝ => N p s r) := by
  unfold N
  exact (continuous_const.add (continuous_id.rpow_const fun _ => Or.inr hs.le)).rpow_const
    fun _ => Or.inr (by positivity)

lemma continuous_D (hp : 0 < p) : Continuous (fun x : ℝ × ℝ => D p x.1 x.2) := by
  unfold D
  exact Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by positivity)

lemma continuous_B (hp : 0 < p) : Continuous (fun x : ℝ × ℝ => B p x.1 x.2) := by
  unfold B
  exact (continuous_fst.rpow_const fun _ => Or.inr (by positivity)).mul (by fun_prop)

/-- A first, non-optimal, domination. -/
lemma exists_dominate (hp : 1 < p) (hp2 : p < 2) (hs : 0 < s) :
    ∃ K₀ κ₀ : ℝ, 0 ≤ K₀ ∧ ∀ r t : ℝ, 0 ≤ r → r ≤ 1 → 0 ≤ t → t ≤ π →
      κ₀ * B p r t ≤ K₀ * D p r t - N p s r := by
  have hp0 : 0 < p := by linarith
  have hb : B p 1 π < 0 := B_neg hp hp2 one_pos (pi_div_lt hp) le_rfl
  set κ₀ : ℝ := (N p s 1 + 1) / (-B p 1 π) with hκ
  have hκB : N p s 1 + κ₀ * B p 1 π = -1 := by
    have : κ₀ * -B p 1 π = N p s 1 + 1 := div_mul_cancel₀ _ (neg_pos.2 hb).ne'
    linarith
  let F : ℝ × ℝ → ℝ := fun x => N p s x.1 + κ₀ * B p x.1 x.2
  have hF : Continuous F :=
    ((continuous_N hs hp0).comp continuous_fst).add (continuous_const.mul (continuous_B hp0))
  let S : Set (ℝ × ℝ) := (Icc 0 1 ×ˢ Icc 0 π) ∩ F ⁻¹' (Ici 0)
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_Ici.preimage hF)
  have hpos : ∀ x ∈ S, 0 < D p x.1 x.2 := by
    rintro ⟨r, t⟩ ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
    simp only at h1 h2 h3 h4
    unfold D
    apply rpow_pos_of_pos
    rcases (base_nonneg r t h1).lt_or_eq with h | h
    · exact h
    · exfalso
      have hc := neg_one_le_cos t
      have hr1 : r = 1 := by nlinarith [sq_nonneg (1 - r), mul_nonneg h1 (by linarith : 0 ≤ 1 + cos t)]
      subst hr1
      have hct : cos t = cos π := by rw [cos_pi]; linarith
      have : t = π := injOn_cos ⟨h3, h4⟩ ⟨pi_pos.le, le_rfl⟩ hct
      subst this
      have : (0:ℝ) ≤ N p s 1 + κ₀ * B p 1 π := h5
      linarith
  have hcont : ContinuousOn (fun x : ℝ × ℝ => F x / D p x.1 x.2) S :=
    hF.continuousOn.div (continuous_D hp0).continuousOn fun x hx => (hpos x hx).ne'
  obtain ⟨M, hM⟩ := (hS.image_of_continuousOn hcont).bddAbove
  refine ⟨max M 0, κ₀, le_max_right _ _, fun r t h1 h2 h3 h4 => ?_⟩
  have hD := D_nonneg (p := p) r t h1
  by_cases h : 0 ≤ F (r, t)
  · have hx : (r, t) ∈ S := ⟨⟨⟨h1, h2⟩, h3, h4⟩, h⟩
    have h6 : F (r, t) / D p r t ≤ M := hM ⟨_, hx, rfl⟩
    have h7 := (div_le_iff₀ (hpos _ hx)).1 h6
    have h8 : M * D p r t ≤ max M 0 * D p r t := by gcongr; exact le_max_left _ _
    simp only [F] at h7; linarith
  · have h9 : 0 ≤ max M 0 * D p r t := mul_nonneg (le_max_right _ _) hD
    simp only [F] at h; linarith

lemma bddAbove_oneSet (hp : 1 < p) (hp2 : p < 2) (hs : 0 < s) : BddAbove (oneSet p s) := by
  obtain ⟨K₀, κ₀, -, h⟩ := exists_dominate hp hp2 hs
  refine ⟨K₀, ?_⟩
  rintro x ⟨r, t, h1, h2, h3, h4, hB, rfl⟩
  rw [div_le_iff₀ (D_pos_of_B_zero hp hp2 h1 h3 h4 hB)]
  have := h r t h1 h2 h3 h4
  rw [hB] at this; linarith

lemma two_den_pos (hp : 1 < p) (hp2 : p < 2) {r₁ r₂ a b : ℝ} (h1 : 0 < r₁) (h2 : 0 < r₂)
    (ha : 0 ≤ a) (ha' : a < π / p) (hb : π / p < b) (hb' : b ≤ π) :
    0 < -B p r₂ b * D p r₁ a + B p r₁ a * D p r₂ b := by
  have e1 := B_neg hp hp2 h2 hb hb'
  have e2 := B_pos hp h1 ha ha'
  have e3 := D_pos (p := p) r₁ a h1.le ha (ha'.trans (pi_div_lt hp))
  have e4 := D_nonneg (p := p) r₂ b h2.le
  have := mul_pos (neg_pos.2 e1) e3
  have := mul_nonneg e2.le e4
  linarith

lemma bddAbove_twoSet (hp : 1 < p) (hp2 : p < 2) (hs : 0 < s) : BddAbove (twoSet p s) := by
  obtain ⟨K₀, κ₀, -, h⟩ := exists_dominate hp hp2 hs
  refine ⟨K₀, ?_⟩
  rintro x ⟨r₁, r₂, a, b, h1, h1', h2, h2', ha, ha', hb, hb', rfl⟩
  rw [div_le_iff₀ (two_den_pos hp hp2 h1 h2 ha ha' hb hb')]
  have hpi := pi_div_lt hp
  have hpp : 0 < π / p := by have := pi_pos; positivity
  have e1 := h r₁ a h1.le h1' ha (by linarith)
  have e2 := h r₂ b h2.le h2' (by linarith) hb'
  have e3 := B_neg hp hp2 h2 hb hb'
  have e4 := B_pos hp h1 ha ha'
  have := mul_le_mul_of_nonneg_left e1 (neg_pos.2 e3).le
  have := mul_le_mul_of_nonneg_left e2 e4.le
  nlinarith

lemma one_le_K (hp : 1 < p) (hp2 : p < 2) (hs : 0 < s) : 1 ≤ K p s := by
  refine le_trans (le_csSup (bddAbove_oneSet hp hp2 hs) ?_) (le_max_left _ _)
  refine ⟨0, 0, le_rfl, zero_le_one, le_rfl, pi_pos.le, ?_, ?_⟩
  · unfold B; rw [zero_rpow (by linarith)]; simp
  · simp [N, D, zero_rpow hs.ne']

/-- The separation: one coefficient `κ > 0` works at all states. -/
theorem exists_kappa (hp : 1 < p) (hp2 : p < 2) (hs : 0 < s) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ r t : ℝ, 0 ≤ r → r ≤ 1 → 0 ≤ t → t ≤ π →
      κ * B p r t ≤ K p s * D p r t - N p s r := by
  have hpi := pi_div_lt hp
  have hpp : 0 < π / p := by have := pi_pos; positivity
  let S : Set ℝ := {x | ∃ r t : ℝ, 0 < r ∧ r ≤ 1 ∧ π / p < t ∧ t ≤ π ∧
    x = (K p s * D p r t - N p s r) / B p r t}
  have key : ∀ x ∈ S, ∀ r t : ℝ, 0 < r → r ≤ 1 → 0 ≤ t → t < π / p →
      x ≤ (K p s * D p r t - N p s r) / B p r t := by
    rintro x ⟨r₂, b, h2, h2', hb, hb', rfl⟩ r₁ a h1 h1' ha ha'
    have e3 := B_neg hp hp2 h2 hb hb'
    have e4 := B_pos hp h1 ha ha'
    have hd := two_den_pos hp hp2 h1 h2 ha ha' hb hb'
    have hx : (-B p r₂ b * N p s r₁ + B p r₁ a * N p s r₂) /
        (-B p r₂ b * D p r₁ a + B p r₁ a * D p r₂ b) ≤ K p s :=
      (le_csSup (bddAbove_twoSet hp hp2 hs)
        ⟨r₁, r₂, a, b, h1, h1', h2, h2', ha, ha', hb, hb', rfl⟩).trans (le_max_right _ _)
    rw [div_le_iff₀ hd] at hx
    rw [le_div_iff₀ e4, div_mul_eq_mul_div, div_le_iff_of_neg e3]
    nlinarith
  have hne : S.Nonempty := ⟨_, 1, π, one_pos, le_rfl, hpi, le_rfl, rfl⟩
  have hbd : BddAbove S := ⟨_, fun x hx => key x hx 1 0 one_pos le_rfl le_rfl hpp⟩
  refine ⟨sSup S, ?_, fun r t h1 h2 h3 h4 => ?_⟩
  · refine lt_of_lt_of_le ?_ (le_csSup hbd ⟨1, π, one_pos, le_rfl, hpi, le_rfl, rfl⟩)
    apply div_pos_of_neg_of_neg _ (B_neg hp hp2 one_pos hpi le_rfl)
    have : D p 1 π = 0 := by
      unfold D; rw [cos_pi]; norm_num; rw [zero_rpow (by linarith)]
    rw [this]; have := N_pos (p := p) (s := s) 1 zero_le_one; linarith
  · rcases h1.eq_or_lt with h | hr
    · subst h
      have hB : B p 0 t = 0 := by unfold B; rw [zero_rpow (by linarith)]; simp
      have : N p s 0 / D p 0 t ≤ K p s :=
        (le_csSup (bddAbove_oneSet hp hp2 hs) ⟨0, t, le_rfl, h2, h3, h4, hB, rfl⟩).trans
          (le_max_left _ _)
      rw [div_le_iff₀ (D_pos_of_B_zero hp hp2 le_rfl h3 h4 hB)] at this
      rw [hB]; linarith
    · rcases lt_trichotomy t (π / p) with h | h | h
      · have : sSup S ≤ _ := csSup_le hne fun x hx => key x hx r t hr h2 h3 h
        exact (le_div_iff₀ (B_pos hp hr h3 h)).1 this
      · have hB : B p r t = 0 := by
          unfold B; rw [h]
          have : p / 2 * (π / p) = π / 2 := by field_simp
          rw [this, cos_pi_div_two, mul_zero]
        have : N p s r / D p r t ≤ K p s :=
          (le_csSup (bddAbove_oneSet hp hp2 hs) ⟨r, t, h1, h2, h3, h4, hB, rfl⟩).trans
            (le_max_left _ _)
        rw [div_le_iff₀ (D_pos_of_B_zero hp hp2 h1 h3 h4 hB)] at this
        rw [hB]; linarith
      · have : _ ≤ sSup S := le_csSup hbd ⟨r, t, hr, h2, h, h4, rfl⟩
        exact (div_le_iff_of_neg (B_neg hp hp2 hr h h4)).1 this

end RieszTwoPhase
