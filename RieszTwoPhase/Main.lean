module

public import RieszTwoPhase.Extend
public import RieszTwoPhase.Lower

@[expose] public section

/-! # The theorems -/

open MeasureTheory AddCircle

namespace RieszTwoPhase

variable {p s : ℝ}

/-- **The two projections.** For `1 < p < 2`, every `f` in `L^p` of the circle is `g + h` with `g` and `h` in `L^p`,
`g` with frequencies `n ≥ 0` only and `h` with frequencies `n < 0` only. -/
theorem exists_isSplit (hp : 1 < p) (hp2 : p < 2) {f : UnitAddCircle → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) haarAddCircle) :
    ∃ g h : UnitAddCircle → ℂ, MemLp g (ENNReal.ofReal p) haarAddCircle ∧
      MemLp h (ENNReal.ofReal p) haarAddCircle ∧ IsSplit f g h := by
  obtain ⟨g, h, hg, hh, H, _⟩ := exists_split hp hp2 one_pos hf
  exact ⟨g, h, hg, hh, H⟩

/-- The functions `g = P₊ f` and `h = P₋ f` are determined by `f` almost everywhere. -/
theorem isSplit_unique {f g h g' h' : UnitAddCircle → ℂ}
    (hg : Integrable g haarAddCircle) (hh : Integrable h haarAddCircle)
    (hg' : Integrable g' haarAddCircle) (hh' : Integrable h' haarAddCircle)
    (H : IsSplit f g h) (H' : IsSplit f g' h') :
    g =ᵐ[haarAddCircle] g' ∧ h =ᵐ[haarAddCircle] h' :=
  split_unique hg hh hg' hh' H H'

/-- The two suprema in the definition of `K` are suprema of nonempty bounded sets, so `K` is the
genuine maximum of the two suprema. -/
theorem K_wellDefined (hp : 1 < p) (hp2 : p < 2) (hs : 0 < s) :
    (oneSet p s).Nonempty ∧ BddAbove (oneSet p s) ∧ (twoSet p s).Nonempty ∧ BddAbove (twoSet p s) := by
  have hpi := Real.pi_pos
  refine ⟨⟨_, 0, 0, le_rfl, zero_le_one, le_rfl, hpi.le, ?_, rfl⟩, bddAbove_oneSet hp hp2 hs,
    ⟨_, 1, 1, 0, Real.pi, one_pos, le_rfl, one_pos, le_rfl, le_rfl, by positivity, pi_div_lt hp,
      le_rfl, rfl⟩, bddAbove_twoSet hp hp2 hs⟩
  unfold B; rw [Real.zero_rpow (by linarith), zero_mul]

/-- The first supremum is a maximum: it is attained at a state with `B = 0`. -/
theorem oneSet_isGreatest (hp : 1 < p) (hp2 : p < 2) (hs : 0 < s) :
    IsGreatest (oneSet p s) (sSup (oneSet p s)) := by
  let S : Set (ℝ × ℝ) := (Set.Icc 0 1 ×ˢ Set.Icc 0 Real.pi) ∩ {x | B p x.1 x.2 = 0}
  have cB : Continuous fun x : ℝ × ℝ => B p x.1 x.2 := by
    unfold B
    exact (continuous_fst.rpow_const fun _ => Or.inr (by linarith)).mul (by fun_prop)
  have hS : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_eq cB continuous_const)
  have cN : ContinuousOn (fun x : ℝ × ℝ => N p s x.1) S := by
    unfold N
    refine ContinuousOn.rpow_const (Continuous.continuousOn (continuous_const.add
      (continuous_fst.rpow_const fun _ => Or.inr hs.le))) fun x hx => Or.inl ?_
    have : 0 ≤ x.1 ^ s := Real.rpow_nonneg hx.1.1.1 s
    positivity
  have cD : ContinuousOn (fun x : ℝ × ℝ => D p x.1 x.2) S := by
    unfold D
    exact (Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by linarith)).continuousOn
  have hD : ∀ x ∈ S, D p x.1 x.2 ≠ 0 := fun x hx =>
    (D_pos_of_B_zero hp hp2 hx.1.1.1 hx.1.2.1 hx.1.2.2 hx.2).ne'
  have e : oneSet p s = (fun x : ℝ × ℝ => N p s x.1 / D p x.1 x.2) '' S := by
    ext y; constructor
    · rintro ⟨r, t, h1, h2, h3, h4, h5, rfl⟩
      exact ⟨(r, t), ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, rfl⟩
    · rintro ⟨⟨r, t⟩, ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, rfl⟩
      exact ⟨r, t, h1, h2, h3, h4, h5, rfl⟩
  have hc : IsCompact (oneSet p s) := by rw [e]; exact hS.image_of_continuousOn (cN.div cD hD)
  exact hc.isGreatest_sSup (K_wellDefined hp hp2 hs).1

/-- **The two-phase formula.** For `1 < p < 2` and `0 < s`, the best constant in
`‖(|P₊ f|^s + |P₋ f|^s)^(1/s)‖_p ≤ C ‖f‖_p`, for all `f` in `L^p` of the circle, is `K(p,s)^(1/p)`. -/
theorem isLeast_constant (hp : 1 < p) (hp2 : p < 2) (hs : 0 < s) :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ f g h : UnitAddCircle → ℂ,
      MemLp f (ENNReal.ofReal p) haarAddCircle → MemLp g (ENNReal.ofReal p) haarAddCircle →
      MemLp h (ENNReal.ofReal p) haarAddCircle → IsSplit f g h →
      eLpNorm (fun x => (‖g x‖ ^ s + ‖h x‖ ^ s) ^ (1 / s)) (ENNReal.ofReal p) haarAddCircle ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) haarAddCircle}
      (K p s ^ (1 / p)) := by
  have p0 : 0 < p := by linarith
  have hK : 0 ≤ K p s := zero_le_one.trans (one_le_K hp hp2 hs)
  obtain ⟨n1, _, n2, _⟩ := K_wellDefined hp hp2 hs
  refine ⟨⟨by positivity, fun f g h hf hg hh H => upper_bound hp hp2 hs hf hg hh H⟩, ?_⟩
  rintro C ⟨hC, H⟩
  have h1 : K p s ≤ C ^ p :=
    max_le (csSup_le n1 fun x hx => lower_one hp hp2 hs hC H hx)
      (csSup_le n2 fun x hx => lower_two hp hp2 hs hC H hx)
  calc K p s ^ (1 / p) ≤ (C ^ p) ^ (1 / p) := Real.rpow_le_rpow hK h1 (by positivity)
    _ = C := by rw [← Real.rpow_mul hC, mul_one_div_cancel p0.ne', Real.rpow_one]

end RieszTwoPhase
