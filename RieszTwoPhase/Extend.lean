module

public import RieszTwoPhase.PolyBound

@[expose] public section

/-! # Extension to all of `L^p` -/

open MeasureTheory Set Filter Topology ComplexConjugate Polynomial

namespace RieszTwoPhase

variable {p s : ℝ}

local notation "ν" => (AddCircle.haarAddCircle : Measure UnitAddCircle)
local notation "Lpp" => Lp ℂ (ENNReal.ofReal p) (AddCircle.haarAddCircle : Measure UnitAddCircle)

lemma norm_le_comb_left (hs : 0 < s) (g h : UnitAddCircle → ℂ) (x) : ‖g x‖ ≤ comb s g h x := by
  unfold comb
  calc ‖g x‖ = (‖g x‖ ^ s) ^ (1 / s) := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hs.ne', Real.rpow_one]
    _ ≤ _ := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        have : 0 ≤ ‖h x‖ ^ s := by positivity
        linarith

lemma norm_le_comb_right (hs : 0 < s) (g h : UnitAddCircle → ℂ) (x) : ‖h x‖ ≤ comb s g h x := by
  have := norm_le_comb_left hs h g x
  unfold comb at this ⊢
  rwa [add_comm] at this

lemma integrable_of_memLp (hp : 1 < p) {f : UnitAddCircle → ℂ} (hf : MemLp f (ENNReal.ofReal p) ν) :
    Integrable f ν :=
  hf.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le)

lemma norm_coef_le [Fact (1 ≤ ENNReal.ofReal p)] (G : Lpp) (n : ℤ) :
    ‖AddCircle.fourierCoeff G n‖ ≤ ‖G‖ := by
  have hG := Lp.memLp G
  have h1 : ‖AddCircle.fourierCoeff G n‖ₑ ≤ ‖G‖ₑ := by
    unfold AddCircle.fourierCoeff
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc ∫⁻ x, ‖AddCircle.fourier (-n) x • G x‖ₑ ∂ν = ∫⁻ x, ‖G x‖ₑ ∂ν := by
          refine lintegral_congr fun x => ?_
          rw [enorm_smul]
          have : ‖AddCircle.fourier (-n) x‖ₑ = 1 := by
            rw [← ofReal_norm, AddCircle.fourier_apply, Circle.norm_coe, ENNReal.ofReal_one]
          rw [this, one_mul]
      _ = eLpNorm G 1 ν := (eLpNorm_one_eq_lintegral_enorm hG.aestronglyMeasurable).symm
      _ ≤ eLpNorm G (ENNReal.ofReal p) ν :=
          eLpNorm_le_eLpNorm_of_exponent_le Fact.out
      _ = ‖G‖ₑ := (Lp.enorm_def G).symm
  rwa [enorm_le_iff_norm_le] at h1

/-- Splitting of an element of the span, with the bound. -/
lemma span_split (hp : 1 < p) (hp2 : p < 2) (hs : 0 < s) [Fact (1 ≤ ENNReal.ofReal p)] {F : Lpp}
    (hF : F ∈ Submodule.span ℂ (range (AddCircle.fourierLp (T := 1) (ENNReal.ofReal p)))) :
    ∃ G H : Lpp, IsSplit F G H ∧
      eLpNorm (comb s G H) (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (K p s ^ (1 / p)) * ‖F‖ₑ := by
  have h1 : F ∈ (Submodule.span ℂ (range (AddCircle.fourier (T := 1)))).map
      (ContinuousMap.toLp (E := ℂ) (ENNReal.ofReal p) ν ℂ).toLinearMap := by
    rw [Submodule.map_span, ← range_comp]; exact hF
  obtain ⟨φ, hφ, rfl⟩ := h1
  obtain ⟨P, Q, hPQ⟩ := exists_poly hφ
  have hP : Continuous fun x => P.eval (e x) := P.continuous.comp continuous_e
  have hQ : Continuous fun x => conj (e x * Q.eval (e x)) :=
    Complex.continuous_conj.comp (continuous_e.mul (Q.continuous.comp continuous_e))
  have mP := memLp_cont hP (ENNReal.ofReal p)
  have mQ := memLp_cont hQ (ENNReal.ofReal p)
  have eF : (ContinuousMap.toLp (E := ℂ) (ENNReal.ofReal p) ν ℂ φ : UnitAddCircle → ℂ) =ᵐ[ν]
      fun x => P.eval (e x) + conj (e x * Q.eval (e x)) :=
    (ContinuousMap.coeFn_toLp ν φ).trans (Eventually.of_forall hPQ)
  have sp := isSplit_disk (Z := fun z => P.eval z) (W := fun z => Q.eval z)
    P.differentiable.diffContOnCl Q.differentiable.diffContOnCl
  refine ⟨mP.toLp _, mQ.toLp _, ⟨?_, fun n hn => ?_, fun n hn => ?_⟩, ?_⟩
  · filter_upwards [eF, mP.coeFn_toLp, mQ.coeFn_toLp] with x h1 h2 h3
    rw [Pi.add_apply, h2, h3]; exact h1
  · rw [AddCircle.fourierCoeff_congr_ae mP.coeFn_toLp]; exact sp.nonneg n hn
  · rw [AddCircle.fourierCoeff_congr_ae mQ.coeFn_toLp]; exact sp.neg n hn
  · rw [Lp.enorm_def]
    calc _ = eLpNorm (comb s (fun x => P.eval (e x)) (fun x => conj (e x * Q.eval (e x))))
          (ENNReal.ofReal p) ν := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [mP.coeFn_toLp, mQ.coeFn_toLp] with x h2 h3
          unfold comb; rw [h2, h3]
      _ ≤ _ := poly_bound_norm hp hp2 hs P Q
      _ = _ := by congr 1; exact (eLpNorm_congr_ae eF).symm

lemma measurable_comb {g h : UnitAddCircle → ℂ} (hg : AEStronglyMeasurable g ν)
    (hh : AEStronglyMeasurable h ν) : AEStronglyMeasurable (comb s g h) ν := by
  unfold comb
  exact (((hg.norm.aemeasurable.pow_const s).add (hh.norm.aemeasurable.pow_const s)).pow_const
    (1 / s)).aestronglyMeasurable

lemma isSplit_sub (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] {F G H F' G' H' : Lpp}
    (h : IsSplit F G H) (h' : IsSplit F' G' H') :
    IsSplit (F - F' : Lpp) (G - G' : Lpp) (H - H' : Lpp) := by
  have hsub : ∀ (a b : Lpp) (n : ℤ), AddCircle.fourierCoeff (a - b : Lpp) n =
        AddCircle.fourierCoeff a n - AddCircle.fourierCoeff b n := by
    intro a b n
    have ha := integrable_of_memLp hp (Lp.memLp a)
    have hb := integrable_of_memLp hp (Lp.memLp b)
    have hab := integrable_of_memLp hp (Lp.memLp (a - b))
    have h1 := congrFun (AddCircle.fourierCoeff_add hab hb) n
    have h2 : (a : UnitAddCircle → ℂ) =ᵐ[ν] (a - b : Lpp) + b := by
      filter_upwards [Lp.coeFn_sub a b] with x hx
      rw [Pi.add_apply, hx, Pi.sub_apply, sub_add_cancel]
    rw [Pi.add_apply, ← AddCircle.fourierCoeff_congr_ae h2] at h1
    rw [h1]; ring
  refine ⟨?_, fun n hn => ?_, fun n hn => ?_⟩
  · filter_upwards [Lp.coeFn_sub F F', Lp.coeFn_sub G G', Lp.coeFn_sub H H', h.add, h'.add]
      with x h1 h2 h3 h4 h5
    rw [Pi.add_apply, h1, h2, h3, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, h4, h5,
      Pi.add_apply, Pi.add_apply]
    ring
  · rw [hsub, h.nonneg n hn, h'.nonneg n hn, sub_zero]
  · rw [hsub, h.neg n hn, h'.neg n hn, sub_zero]

lemma coef_limit [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) {G : ℕ → Lpp} {G₀ : Lpp}
    (hG : Tendsto G atTop (𝓝 G₀)) (n : ℤ) (h : ∀ k, AddCircle.fourierCoeff (G k) n = 0) :
    AddCircle.fourierCoeff G₀ n = 0 := by
  have h1 : ∀ k, ‖AddCircle.fourierCoeff G₀ n‖ ≤ ‖G₀ - G k‖ := by
    intro k
    have h2 := norm_coef_le (G₀ - G k) n
    have ha := integrable_of_memLp hp (Lp.memLp (G₀ - G k))
    have hb := integrable_of_memLp hp (Lp.memLp (G k))
    have h3 := congrFun (AddCircle.fourierCoeff_add ha hb) n
    have h4 : (G₀ : UnitAddCircle → ℂ) =ᵐ[ν] (G₀ - G k : Lpp) + G k := by
      filter_upwards [Lp.coeFn_sub G₀ (G k)] with x hx
      rw [Pi.add_apply, hx, Pi.sub_apply, sub_add_cancel]
    rw [Pi.add_apply, ← AddCircle.fourierCoeff_congr_ae h4, h k, add_zero] at h3
    rwa [h3]
  have h5 : Tendsto (fun k => ‖G₀ - G k‖) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := G₀)).sub hG
    simpa using this.norm
  have := ge_of_tendsto' h5 h1
  exact norm_le_zero_iff.1 this

/-- Every `f ∈ L^p` splits, with the bound. -/
theorem exists_split (hp : 1 < p) (hp2 : p < 2) (hs : 0 < s) {f : UnitAddCircle → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) ν) :
    ∃ g h : UnitAddCircle → ℂ, MemLp g (ENNReal.ofReal p) ν ∧ MemLp h (ENNReal.ofReal p) ν ∧
      IsSplit f g h ∧ eLpNorm (comb s g h) (ENNReal.ofReal p) ν ≤
        ENNReal.ofReal (K p s ^ (1 / p)) * eLpNorm f (ENNReal.ofReal p) ν := by
  haveI : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
  set A : ℝ := K p s ^ (1 / p) with hA
  have hK : 0 ≤ K p s := zero_le_one.trans (one_le_K hp hp2 hs)
  have hA0 : 0 ≤ A := by positivity
  let S := Submodule.span ℂ (range (AddCircle.fourierLp (T := 1) (ENNReal.ofReal p)))
  have hcl : hf.toLp f ∈ closure (S : Set Lpp) := by
    have := AddCircle.span_fourierLp_closure_eq_top (T := 1) (p := ENNReal.ofReal p) (by simp)
    rw [← Submodule.topologicalClosure_coe, this]; trivial
  obtain ⟨F, hFS, hF⟩ := mem_closure_iff_seq_limit.1 hcl
  choose G H hGH hb using fun n => span_split hp hp2 hs (hFS n)
  have key : ∀ n m, ‖G n - G m‖ ≤ A * ‖F n - F m‖ ∧ ‖H n - H m‖ ≤ A * ‖F n - F m‖ := by
    intro n m
    obtain ⟨G', H', h1, h2⟩ := span_split hp hp2 hs (S.sub_mem (hFS n) (hFS m))
    have i : ∀ a : Lpp, Integrable a ν := fun a => integrable_of_memLp hp (Lp.memLp a)
    obtain ⟨e1, e2⟩ := split_unique (i _) (i _) (i _) (i _) (isSplit_sub hp (hGH n) (hGH m)) h1
    have e1' : G n - G m = G' := Lp.ext e1
    have e2' : H n - H m = H' := Lp.ext e2
    rw [e1', e2']
    have conv : ∀ a : Lpp, (∀ x, ‖a x‖ ≤ comb s G' H' x) → ‖a‖ ≤ A * ‖F n - F m‖ := by
      intro a ha
      have : ‖a‖ₑ ≤ ENNReal.ofReal A * ‖F n - F m‖ₑ := by
        refine le_trans ?_ h2
        rw [Lp.enorm_def]
        exact eLpNorm_mono (Lp.aestronglyMeasurable a)
          fun x => (ha x).trans (le_abs_self _)
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hA0] at this
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this
    exact ⟨conv _ (norm_le_comb_left hs _ _), conv _ (norm_le_comb_right hs _ _)⟩
  have hc := cauchySeq_iff_tendsto_dist_atTop_0.1 hF.cauchySeq
  have hc' : Tendsto (fun x : ℕ × ℕ => A * ‖F x.1 - F x.2‖) atTop (𝓝 0) := by
    simpa [dist_eq_norm] using hc.const_mul A
  have cG : CauchySeq G := cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun x => by rw [dist_eq_norm]; exact (key x.1 x.2).1) hc')
  have cH : CauchySeq H := cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun x => by rw [dist_eq_norm]; exact (key x.1 x.2).2) hc')
  obtain ⟨G₀, hG₀⟩ := cauchySeq_tendsto_of_complete cG
  obtain ⟨H₀, hH₀⟩ := cauchySeq_tendsto_of_complete cH
  have hsum : hf.toLp f = G₀ + H₀ := by
    refine tendsto_nhds_unique hF ?_
    have : F = fun n => G n + H n := by
      funext n
      refine Lp.ext ?_
      filter_upwards [(hGH n).add, Lp.coeFn_add (G n) (H n)] with x h1 h2
      rw [h1, h2]
    rw [this]; exact hG₀.add hH₀
  refine ⟨G₀, H₀, Lp.memLp _, Lp.memLp _, ⟨?_, fun n hn => ?_, fun n hn => ?_⟩, ?_⟩
  · filter_upwards [hf.coeFn_toLp, Lp.coeFn_add G₀ H₀] with x h1 h2
    rw [← h1, hsum, h2]
  · exact coef_limit hp hG₀ n fun k => (hGH k).nonneg n hn
  · exact coef_limit hp hH₀ n fun k => (hGH k).neg n hn
  · obtain ⟨a, ha, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hG₀).exists_seq_tendsto_ae
    obtain ⟨b, hb', hbe⟩ := (tendstoInMeasure_of_tendsto_Lp
      (hH₀.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
    have hab : Tendsto (fun n => a (b n)) atTop atTop := ha.tendsto_atTop.comp hb'.tendsto_atTop
    have h1 := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal p)
      (f := fun n => comb s (G (a (b n))) (H (a (b n)))) (μ := ν)
      (fun n => measurable_comb (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _))
      (comb s G₀ H₀) (measurable_comb (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)) (by
        filter_upwards [hae, hbe] with x h1 h2
        have h3 := h1.comp hb'.tendsto_atTop
        unfold comb
        refine Tendsto.rpow_const (Tendsto.add ?_ ?_) (Or.inr (by positivity))
        · exact h3.norm.rpow_const (Or.inr hs.le)
        · exact h2.norm.rpow_const (Or.inr hs.le))
    refine h1.trans ?_
    have h2 : Tendsto (fun n => ENNReal.ofReal A * ‖F (a (b n))‖ₑ) atTop
        (𝓝 (ENNReal.ofReal A * ‖hf.toLp f‖ₑ)) :=
      ENNReal.Tendsto.const_mul ((hF.comp hab).enorm) (Or.inr ENNReal.ofReal_ne_top)
    have h3 : ‖hf.toLp f‖ₑ = eLpNorm f (ENNReal.ofReal p) ν := by
      rw [Lp.enorm_def]; exact eLpNorm_congr_ae hf.coeFn_toLp
    rw [← h3, ← h2.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n => hb _)

theorem upper_bound (hp : 1 < p) (hp2 : p < 2) (hs : 0 < s) {f g h : UnitAddCircle → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) ν) (hg : MemLp g (ENNReal.ofReal p) ν)
    (hh : MemLp h (ENNReal.ofReal p) ν) (H : IsSplit f g h) :
    eLpNorm (comb s g h) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal (K p s ^ (1 / p)) * eLpNorm f (ENNReal.ofReal p) ν := by
  obtain ⟨g', h', hg', hh', H', hb⟩ := exists_split hp hp2 hs hf
  obtain ⟨e1, e2⟩ := split_unique (integrable_of_memLp hp hg) (integrable_of_memLp hp hh)
    (integrable_of_memLp hp hg') (integrable_of_memLp hp hh') H H'
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) hb
  filter_upwards [e1, e2] with x h1 h2
  unfold comb; rw [h1, h2]

end RieszTwoPhase
