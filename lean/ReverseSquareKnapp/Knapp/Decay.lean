-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Basic

/-! # Decay at infinity of extensions of smooth densities, and separation of translates -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-! ### Uniform convergence to zero on products -/

/-- A function on a product tends to zero at infinity if it does so in the first variable uniformly
in the second, in the second variable for each value of the first, and if it is uniformly
equicontinuous in the first variable. -/
theorem tendsto_zero_of_uniform_of_pointwise {X Y : Type*} [PseudoMetricSpace X]
    [TopologicalSpace Y] {G : X → Y → ℂ}
    (h1 : ∀ ε > 0, ∀ᶠ x in cocompact X, ∀ y, ‖G x y‖ < ε)
    (h2 : ∀ x, Tendsto (G x) (cocompact Y) (𝓝 0))
    (h3 : ∀ ε > 0, ∃ δ > 0, ∀ x x' y, dist x x' < δ → ‖G x y - G x' y‖ < ε) :
    Tendsto (fun z : X × Y => G z.1 z.2) (cocompact (X × Y)) (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨K, hK, hKε⟩ := mem_cocompact.1 (h1 ε hε)
  obtain ⟨δ, hδ, h3'⟩ := h3 (ε / 2) (half_pos hε)
  obtain ⟨s, -, hs⟩ := hK.elim_nhds_subcover (fun x => Metric.ball x δ)
    (fun x _ => Metric.ball_mem_nhds x hδ)
  have h4 : ∀ᶠ y in cocompact Y, ∀ x ∈ s, ‖G x y‖ < ε / 2 := by
    rw [Filter.eventually_all_finset]
    exact fun x _ => NormedAddGroup.tendsto_nhds_zero.1 (h2 x) _ (half_pos hε)
  rw [← Filter.coprod_cocompact, Filter.coprod, Filter.eventually_sup]
  refine ⟨((h1 ε hε).comap Prod.fst).mono fun z hz => hz z.2,
    (h4.comap Prod.snd).mono fun z hz => ?_⟩
  by_cases hzK : z.1 ∈ K
  · obtain ⟨x, hx, hxz⟩ := mem_iUnion₂.1 (hs hzK)
    have h5 := h3' z.1 x z.2 (Metric.mem_ball.1 hxz)
    have h6 := hz x hx
    calc ‖G z.1 z.2‖ = ‖(G z.1 z.2 - G x z.2) + G x z.2‖ := by rw [sub_add_cancel]
      _ ≤ ‖G z.1 z.2 - G x z.2‖ + ‖G x z.2‖ := norm_add_le _ _
      _ < ε := by linarith
  · exact hKε hzK z.2

/-! ### Oscillatory integrals -/

section Oscillatory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Riemann--Lebesgue lemma with the phase `x·v`. -/
theorem tendsto_integral_exp_inner (f : E → ℂ) :
    Tendsto (fun x : E => ∫ v, cexp (I * (⟪x, v⟫ : ℝ)) * f v) (cocompact E) (𝓝 0) := by
  have hc : (-(2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by
    have := Real.pi_pos
    simp [this.ne']
  have h1 := (tendsto_integral_exp_inner_smul_cocompact f).comp
    (Homeomorph.smulOfNeZero _ hc (α := E)).isClosedEmbedding.tendsto_cocompact
  refine h1.congr fun x => ?_
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have h2 : (2 * Real.pi * -⟪v, (-(2 * Real.pi)⁻¹ : ℝ) • x⟫ : ℝ) = ⟪x, v⟫ := by
    have := Real.pi_pos.ne'
    rw [inner_smul_right, real_inner_comm]
    field_simp
  simp only [Homeomorph.smulOfNeZero_apply, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [h2, mul_comm I]

/-- One integration by parts in the direction `h`, for a phase without critical points in that
direction. -/
theorem exists_mul_norm_integral_exp_le {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) {β : E → ℂ}
    (hβ : ContDiff ℝ ∞ β) (hc : HasCompactSupport β) (h : E)
    (hne : ∀ w ∈ tsupport β, fderiv ℝ φ w h ≠ 0) :
    ∃ C : ℝ, ∀ t : ℝ, |t| * ‖∫ w, cexp (I * (t * φ w : ℝ)) * β w‖ ≤ C := by
  have hD : ContDiff ℝ 1 fun w => ((fderiv ℝ φ w h : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp ((hφ.fderiv_right (m := 1) (by norm_cast)).clm_apply contDiff_const)
  set u : E → ℂ := fun w => β w / ((fderiv ℝ φ w h : ℝ) : ℂ) with hu
  have hu1 : ContDiff ℝ 1 u := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ tsupport β
    · have h1 : ((fderiv ℝ φ w h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne w hw
      simp only [hu, div_eq_mul_inv]
      exact (hβ.of_le (by norm_cast)).contDiffAt.mul (hD.contDiffAt.inv h1)
    · have h0 : u =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hw] with y hy
        simp [hu, hy]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have huc : HasCompactSupport u := hc.mono fun w hw => by
    rw [Function.mem_support] at hw ⊢
    exact fun h0 => hw (by simp [hu, h0])
  have hDu : Continuous fun w => fderiv ℝ u w h :=
    (hu1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDuc : HasCompactSupport fun w => fderiv ℝ u w h := huc.fderiv_apply ℝ h
  refine ⟨∫ w, ‖fderiv ℝ u w h‖, fun t => ?_⟩
  set e : E → ℂ := fun w => cexp (I * (t * φ w : ℝ)) with he
  have hed : ∀ w, HasFDerivAt e (e w • (I • (ofRealCLM.comp (t • fderiv ℝ φ w)))) w := by
    intro w
    have h1 : HasFDerivAt φ (fderiv ℝ φ w) w :=
      (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun w => ((t * φ w : ℝ) : ℂ)) (ofRealCLM.comp (t • fderiv ℝ φ w)) w :=
      ofRealCLM.hasFDerivAt.comp w (h1.const_mul t)
    exact (h2.const_mul I).cexp
  have hec : Continuous e := by
    have := hφ.continuous
    fun_prop
  have hkey : ∀ w, fderiv ℝ e w h * u w = (I * t) * (e w * β w) := by
    intro w
    rw [(hed w).fderiv]
    by_cases hw : w ∈ tsupport β
    · have h1 : ((fderiv ℝ φ w h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne w hw
      simp only [hu, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
        ofRealCLM_apply, ofReal_mul]
      field_simp
    · simp [hu, image_eq_zero_of_notMem_tsupport hw]
  have hint : Integrable fun w => (I * t) * (e w * β w) :=
    (((hec.mul hβ.continuous).integrable_of_hasCompactSupport hc.mul_left)).const_mul _
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E))
    (f := e) (g := u) (v := h) (by simpa only [hkey] using hint)
    ((hec.mul hDu).integrable_of_hasCompactSupport hDuc.mul_left)
    ((hec.mul hu1.continuous).integrable_of_hasCompactSupport huc.mul_left)
    (fun w _ => (hed w).differentiableAt)
    (fun w _ => (hu1.differentiable (by norm_num)).differentiableAt)
  simp only [hkey] at hibp
  rw [integral_const_mul] at hibp
  have hnorm : ∀ w, ‖e w‖ = 1 := fun w => by
    simp only [he]
    rw [mul_comm]
    exact norm_exp_ofReal_mul_I _
  calc |t| * ‖∫ w, e w * β w‖ = ‖-(I * t * ∫ w, e w * β w)‖ := by
        rw [norm_neg, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    _ = ‖∫ w, e w * fderiv ℝ u w h‖ := by rw [hibp]
    _ ≤ ∫ w, ‖e w * fderiv ℝ u w h‖ := norm_integral_le_integral_norm _
    _ = ∫ w, ‖fderiv ℝ u w h‖ := by simp only [norm_mul, hnorm, one_mul]

/-- An oscillatory integral whose phase has no critical points in the direction `h` tends to
zero. -/
theorem tendsto_integral_exp_phase {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) {β : E → ℂ}
    (hβ : ContDiff ℝ ∞ β) (hc : HasCompactSupport β) (h : E)
    (hne : ∀ w ∈ tsupport β, fderiv ℝ φ w h ≠ 0) :
    Tendsto (fun t : ℝ => ∫ w, cexp (I * (t * φ w : ℝ)) * β w) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_mul_norm_integral_exp_le hφ hβ hc h hne
  have h1 : Tendsto (fun t : ℝ => C / ‖t‖) (cocompact ℝ) (𝓝 0) :=
    (tendsto_norm_cocompact_atTop (E := ℝ)).const_div_atTop C
  refine squeeze_zero_norm' ?_ h1
  have h2 : ∀ᶠ t : ℝ in cocompact ℝ, 0 < ‖t‖ :=
    (tendsto_norm_cocompact_atTop (E := ℝ)).eventually_gt_atTop 0
  filter_upwards [h2] with t ht
  rw [le_div_iff₀ ht, mul_comm]
  exact hC t

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The function `(h, w) ↦ F (w + h) conj (F w)` has compact support if `F` has. -/
theorem hasCompactSupport_autocorrelation {F : E → ℂ} (hFc : HasCompactSupport F) :
    HasCompactSupport fun p : E × E => F (p.2 + p.1) * (starRingEnd ℂ) (F p.2) := by
  refine HasCompactSupport.intro (K := (fun p : E × E => (p.1 - p.2, p.2)) ''
    (tsupport F ×ˢ tsupport F)) ((hFc.isCompact.prod hFc.isCompact).image (by fun_prop)) ?_
  rintro ⟨h, w⟩ hp
  by_cases hw : w ∈ tsupport F
  · by_cases hwh : w + h ∈ tsupport F
    · exact absurd ⟨(w + h, w), ⟨hwh, hw⟩, by simp⟩ hp
    · simp [image_eq_zero_of_notMem_tsupport hwh]
  · simp [image_eq_zero_of_notMem_tsupport hw]

/-- The square of an integral is at most the integral of the modulus of the autocorrelation. -/
theorem norm_sq_integral_le_autocorrelation {F : E → ℂ} (hF : Continuous F)
    (hFc : HasCompactSupport F) :
    ‖∫ v, F v‖ ^ 2 ≤ ∫ h, ‖∫ w, F (w + h) * (starRingEnd ℂ) (F w)‖ := by
  have h1 : ∫ h, ∫ w, F (w + h) * (starRingEnd ℂ) (F w) =
      (∫ v, F v) * (starRingEnd ℂ) (∫ v, F v) := by
    rw [integral_integral_swap_of_hasCompactSupport
      (f := fun h w => F (w + h) * (starRingEnd ℂ) (F w))
      (by simp only [Function.uncurry_def]; fun_prop) (hasCompactSupport_autocorrelation hFc)]
    simp only [integral_mul_const, integral_add_left_eq_self]
    rw [integral_const_mul, integral_conj]
  calc ‖∫ v, F v‖ ^ 2 = ‖∫ h, ∫ w, F (w + h) * (starRingEnd ℂ) (F w)‖ := by
        rw [h1, norm_mul, RCLike.norm_conj, sq]
    _ ≤ _ := norm_integral_le_integral_norm _

/-- The phase integral `∫ e^{i (x·v + t Ψ(v))} b(v) dv` over the whole space. -/
noncomputable def phaseIntegral (Ψ : E → ℝ) (b : E → ℂ) (x : E) (t : ℝ) : ℂ :=
  ∫ v, cexp (I * (⟪x, v⟫ + t * Ψ v : ℝ)) * b v

/-- The autocorrelation integral `∫ e^{i t (Ψ(w + h) - Ψ(w))} b(w + h) conj b(w) dw`. -/
noncomputable def shiftIntegral (Ψ : E → ℝ) (b : E → ℂ) (t : ℝ) (h : E) : ℂ :=
  ∫ w, cexp (I * (t * (Ψ (w + h) - Ψ w) : ℝ)) * (b (w + h) * (starRingEnd ℂ) (b w))

theorem norm_exp_I_mul (y : ℝ) : ‖cexp (I * (y : ℝ))‖ = 1 := by
  rw [mul_comm]
  exact norm_exp_ofReal_mul_I _

theorem norm_sq_phaseIntegral_le {Ψ : E → ℝ} (hΨ : Continuous Ψ) {b : E → ℂ} (hb : Continuous b)
    (hc : HasCompactSupport b) (x : E) (t : ℝ) :
    ‖phaseIntegral Ψ b x t‖ ^ 2 ≤ ∫ h, ‖shiftIntegral Ψ b t h‖ := by
  refine (norm_sq_integral_le_autocorrelation
    (F := fun v => cexp (I * (⟪x, v⟫ + t * Ψ v : ℝ)) * b v) (by fun_prop) hc.mul_left).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  have h1 : ∀ w, cexp (I * (⟪x, w + h⟫ + t * Ψ (w + h) : ℝ)) * b (w + h) *
      (starRingEnd ℂ) (cexp (I * (⟪x, w⟫ + t * Ψ w : ℝ)) * b w) =
      cexp (I * (⟪x, h⟫ : ℝ)) * (cexp (I * (t * (Ψ (w + h) - Ψ w) : ℝ)) *
        (b (w + h) * (starRingEnd ℂ) (b w))) := by
    intro w
    have h2 : cexp (I * (⟪x, w + h⟫ + t * Ψ (w + h) : ℝ)) *
        cexp (-I * (⟪x, w⟫ + t * Ψ w : ℝ)) =
        cexp (I * (⟪x, h⟫ : ℝ)) * cexp (I * (t * (Ψ (w + h) - Ψ w) : ℝ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, inner_add_right]
      congr 1
      push_cast
      ring
    rw [map_mul, ← Complex.exp_conj, map_mul, conj_I, conj_ofReal]
    linear_combination (b (w + h) * (starRingEnd ℂ) (b w)) * h2
  simp only [h1, integral_const_mul, norm_mul, norm_exp_I_mul, one_mul, shiftIntegral]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of a difference of a phase is nonzero in the direction of the difference. -/
theorem fderiv_shift_pos {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {U : Set E} (hU : Convex ℝ U)
    (hH : ∀ v ∈ U, ∀ w : E, w ≠ 0 → 0 < iteratedFDeriv ℝ 2 Ψ v ![w, w]) {w h : E} (hh : h ≠ 0)
    (hw : w ∈ U) (hwh : w + h ∈ U) :
    0 < fderiv ℝ (fun w => Ψ (w + h) - Ψ w) w h := by
  have hdiff : Differentiable ℝ Ψ := hΨ.differentiable (by simp)
  have hdiff2 : Differentiable ℝ (fderiv ℝ Ψ) :=
    (hΨ.fderiv_right (m := 1) (by norm_cast)).differentiable (by norm_num)
  have h1 : fderiv ℝ (fun w => Ψ (w + h) - Ψ w) w h = fderiv ℝ Ψ (w + h) h - fderiv ℝ Ψ w h := by
    have h2 : DifferentiableAt ℝ (fun w => Ψ (w + h)) w :=
      (hdiff.comp (differentiable_id.add_const h)).differentiableAt
    rw [fderiv_fun_sub h2 hdiff.differentiableAt, fderiv_comp_add_right]
    rfl
  have h2 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => fderiv ℝ Ψ (w + s • h) h)
      (iteratedFDeriv ℝ 2 Ψ (w + s • h) ![h, h]) s := by
    intro s
    have h3 : HasDerivAt (fun s : ℝ => w + s • h) h s := by
      simpa using ((hasDerivAt_id s).smul_const h).const_add w
    have h4 := (hdiff2 (w + s • h)).hasFDerivAt.comp_hasDerivAt s h3
    have h5 := h4.clm_apply (hasDerivAt_const s h)
    simpa [iteratedFDeriv_two_apply] using h5
  have h6 : StrictMonoOn (fun s : ℝ => fderiv ℝ Ψ (w + s • h) h) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun s _ => (h2 s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(h2 s).deriv]
    refine hH _ ?_ h hh
    have h7 := hU.add_smul_sub_mem hw hwh ⟨hs.1.le, hs.2.le⟩
    simpa using h7
  have h8 := h6 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  simp only [zero_smul, add_zero, one_smul] at h8
  rw [h1]
  linarith

theorem tendsto_shiftIntegral {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {b : E → ℂ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) {U : Set E} (hU : Convex ℝ U)
    (hH : ∀ v ∈ U, ∀ w : E, w ≠ 0 → 0 < iteratedFDeriv ℝ 2 Ψ v ![w, w]) (hbU : tsupport b ⊆ U)
    {h : E} (hh : h ≠ 0) :
    Tendsto (fun t => shiftIntegral Ψ b t h) (cocompact ℝ) (𝓝 0) := by
  have hshift : ContDiff ℝ ∞ fun w : E => w + h := contDiff_id.add contDiff_const
  have hconj : ContDiff ℝ ∞ fun w => (starRingEnd ℂ) (b w) := conjCLE.contDiff.comp hb
  have hcc : HasCompactSupport fun w => b (w + h) * (starRingEnd ℂ) (b w) :=
    (hc.comp_left (g := starRingEnd ℂ) (map_zero _)).mul_left
  refine tendsto_integral_exp_phase (φ := fun w => Ψ (w + h) - Ψ w)
    (β := fun w => b (w + h) * (starRingEnd ℂ) (b w))
    ((hΨ.comp hshift).sub hΨ) ((hb.comp hshift).mul hconj) hcc h fun w hw => ?_
  have hw1 : w ∈ tsupport b := by
    refine closure_mono (fun y hy => ?_) hw
    rw [Function.mem_support] at hy ⊢
    exact fun h0 => hy (by simp [h0])
  have hw2 : w + h ∈ tsupport b := by
    have h1 : tsupport (fun w => b (w + h) * (starRingEnd ℂ) (b w)) ⊆
        (fun w => w + h) ⁻¹' tsupport b := by
      refine closure_minimal (fun y hy => ?_) ((isClosed_tsupport b).preimage (by fun_prop))
      refine subset_tsupport b ?_
      rw [Function.mem_support] at hy ⊢
      exact fun h0 => hy (by simp [h0])
    exact h1 hw
  exact (fderiv_shift_pos hΨ hU hH hh (hbU hw1) (hbU hw2)).ne'

theorem tendsto_integral_norm_shiftIntegral [Nontrivial E] {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    {b : E → ℂ} (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) {U : Set E} (hU : Convex ℝ U)
    (hH : ∀ v ∈ U, ∀ w : E, w ≠ 0 → 0 < iteratedFDeriv ℝ 2 Ψ v ![w, w])
    (hbU : tsupport b ⊆ U) :
    Tendsto (fun t => ∫ h, ‖shiftIntegral Ψ b t h‖) (cocompact ℝ) (𝓝 0) := by
  have hbc := hb.continuous
  have hΨc := hΨ.continuous
  have hint : ∀ t : ℝ, Integrable (fun p : E × E =>
      cexp (I * (t * (Ψ (p.2 + p.1) - Ψ p.2) : ℝ)) * (b (p.2 + p.1) * (starRingEnd ℂ) (b p.2)))
      (volume.prod volume) := fun t =>
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hasCompactSupport_autocorrelation hc).mul_left
  have hint0 : Integrable (fun p : E × E => ‖b (p.2 + p.1) * (starRingEnd ℂ) (b p.2)‖)
      (volume.prod volume) :=
    (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hasCompactSupport_autocorrelation hc)).norm
  have h0 : (0 : ℝ) = ∫ _ : E, ‖(0 : ℂ)‖ := by simp
  rw [h0, cocompact_eq_atBot_atTop]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun h => ∫ w, ‖b (w + h) * (starRingEnd ℂ) (b w)‖) ?_ ?_ hint0.integral_prod_left ?_
  · exact Eventually.of_forall fun t => (hint t).integral_prod_left.aestronglyMeasurable.norm
  · refine Eventually.of_forall fun t => Eventually.of_forall fun h => ?_
    rw [norm_norm]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp only [norm_mul, norm_exp_I_mul, one_mul]
  · have h1 : ∀ᵐ h : E, h ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
    filter_upwards [h1] with h hh
    rw [← cocompact_eq_atBot_atTop]
    exact (tendsto_shiftIntegral hΨ hb hc hU hH hbU hh).norm

/-- Decay of the phase integral as `t → ∞`, uniformly in `x`. -/
theorem eventually_norm_phaseIntegral_lt [Nontrivial E] {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    {b : E → ℂ} (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) {U : Set E} (hU : Convex ℝ U)
    (hH : ∀ v ∈ U, ∀ w : E, w ≠ 0 → 0 < iteratedFDeriv ℝ 2 Ψ v ![w, w])
    (hbU : tsupport b ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in cocompact ℝ, ∀ x, ‖phaseIntegral Ψ b x t‖ < ε := by
  filter_upwards [(tendsto_integral_norm_shiftIntegral hΨ hb hc hU hH hbU).eventually_lt_const
    (pow_pos hε 2)] with t ht x
  exact lt_of_pow_lt_pow_left₀ 2 hε.le
    ((norm_sq_phaseIntegral_le hΨ.continuous hb.continuous hc x t).trans_lt ht)

theorem integrable_phaseIntegrand {Ψ : E → ℝ} (hΨ : Continuous Ψ) {b : E → ℂ} (hb : Continuous b)
    (hc : HasCompactSupport b) (x : E) (t : ℝ) :
    Integrable fun v => cexp (I * (⟪x, v⟫ + t * Ψ v : ℝ)) * b v :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) hc.mul_left

/-- The phase integral is Lipschitz in `t`, uniformly in `x`. -/
theorem norm_phaseIntegral_sub_le {Ψ : E → ℝ} (hΨ : Continuous Ψ) {b : E → ℂ} (hb : Continuous b)
    (hc : HasCompactSupport b) (x : E) (t t' : ℝ) :
    ‖phaseIntegral Ψ b x t - phaseIntegral Ψ b x t'‖ ≤ |t - t'| * ∫ v, ‖Ψ v‖ * ‖b v‖ := by
  rw [phaseIntegral, phaseIntegral, ← integral_sub (integrable_phaseIntegrand hΨ hb hc x t)
    (integrable_phaseIntegrand hΨ hb hc x t'), ← integral_const_mul]
  refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun v => ?_)
  · exact (Continuous.integrable_of_hasCompactSupport (by fun_prop) hc.norm.mul_left).const_mul _
  · have h1 : cexp (I * (⟪x, v⟫ + t * Ψ v : ℝ)) * b v - cexp (I * (⟪x, v⟫ + t' * Ψ v : ℝ)) * b v =
        cexp (I * (⟪x, v⟫ + t' * Ψ v : ℝ)) * ((cexp (I * ((t - t') * Ψ v : ℝ)) - 1) * b v) := by
      have h2 : cexp (I * (⟪x, v⟫ + t * Ψ v : ℝ)) =
          cexp (I * (⟪x, v⟫ + t' * Ψ v : ℝ)) * cexp (I * ((t - t') * Ψ v : ℝ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [h2]
      ring
    rw [h1, norm_mul, norm_exp_I_mul, one_mul, norm_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
    rw [norm_mul, Real.norm_eq_abs]

/-- The phase integral tends to zero at infinity. -/
theorem tendsto_phaseIntegral [Nontrivial E] {Ψ : E → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    {b : E → ℂ} (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) {U : Set E} (hU : Convex ℝ U)
    (hH : ∀ v ∈ U, ∀ w : E, w ≠ 0 → 0 < iteratedFDeriv ℝ 2 Ψ v ![w, w])
    (hbU : tsupport b ⊆ U) :
    Tendsto (fun z : E × ℝ => phaseIntegral Ψ b z.1 z.2) (cocompact (E × ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun z : ℝ × E => phaseIntegral Ψ b z.2 z.1) (cocompact (ℝ × E)) (𝓝 0) := by
    refine tendsto_zero_of_uniform_of_pointwise (G := fun t x => phaseIntegral Ψ b x t)
      (fun ε hε => eventually_norm_phaseIntegral_lt hΨ hb hc hU hH hbU hε) (fun t => ?_) ?_
    · refine (tendsto_integral_exp_inner fun v => cexp (I * (t * Ψ v : ℝ)) * b v).congr fun x => ?_
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · intro ε hε
      have hC : 0 ≤ ∫ v, ‖Ψ v‖ * ‖b v‖ := integral_nonneg fun v => by positivity
      refine ⟨ε / ((∫ v, ‖Ψ v‖ * ‖b v‖) + 1), by positivity, fun t t' x htt => ?_⟩
      refine (norm_phaseIntegral_sub_le hΨ.continuous hb.continuous hc x t t').trans_lt ?_
      rw [Real.dist_eq, lt_div_iff₀ (by positivity)] at htt
      nlinarith [abs_nonneg (t - t')]
  exact h1.comp (Homeomorph.prodComm E ℝ).isClosedEmbedding.tendsto_cocompact

theorem continuous_phaseIntegral {Ψ : E → ℝ} (hΨ : Continuous Ψ) {b : E → ℂ} (hb : Continuous b)
    (hc : HasCompactSupport b) : Continuous fun z : E × ℝ => phaseIntegral Ψ b z.1 z.2 := by
  refine continuous_of_dominated (bound := fun v => ‖b v‖)
    (fun z => (integrable_phaseIntegrand hΨ hb hc z.1 z.2).aestronglyMeasurable)
    (fun z => Eventually.of_forall fun v => ?_)
    (hb.integrable_of_hasCompactSupport hc).norm (Eventually.of_forall fun v => by fun_prop)
  rw [norm_mul, norm_exp_I_mul, one_mul]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A function smooth on a ball agrees on each smaller closed ball with a smooth function on the
whole space. -/
theorem exists_contDiff_eqOn_closedBall {ψ : E → ℝ} {δ η : ℝ} (hη : 0 < η) (hηδ : η < δ)
    (hψ : ContDiffOn ℝ ∞ ψ (Metric.ball 0 δ)) :
    ∃ Ψ : E → ℝ, ContDiff ℝ ∞ Ψ ∧ EqOn Ψ ψ (Metric.closedBall 0 η) := by
  let ρ : ContDiffBump (0 : E) := ⟨η, (η + δ) / 2, hη, by linarith⟩
  refine ⟨fun v => ρ v * ψ v, ?_, fun v hv => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : v ∈ Metric.ball (0 : E) δ
    · exact ρ.contDiff.contDiffAt.mul (hψ.contDiffAt (Metric.isOpen_ball.mem_nhds hv))
    · have hv' : v ∉ tsupport ρ := by
        rw [ρ.tsupport_eq]
        intro hv2
        refine hv (Metric.closedBall_subset_ball ?_ hv2)
        change (η + δ) / 2 < δ
        linarith
      have h0 : (fun v => ρ v * ψ v) =ᶠ[𝓝 v] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hv'] with y hy
        simp [hy]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · simp only [ρ.one_of_mem_closedBall hv, one_mul]

end Oscillatory

/-! ### The extension from the graph -/

/-- The extension of a smooth density from the graph of a convex phase is the phase integral of a
smooth phase whose Hessian is positive definite on the ball containing the support. -/
theorem exists_graphExtension_eq_phaseIntegral {d : ℕ} {ψ : Space d → ℝ} {δ η : ℝ}
    (hψ : IsConvexPhase ψ δ) (hη : 0 < η) (hηδ : η < δ) {b : Space d → ℂ}
    (hsupp : tsupport b ⊆ Metric.ball 0 η) :
    ∃ Ψ : Space d → ℝ, ContDiff ℝ ∞ Ψ ∧
      (∀ v ∈ Metric.ball (0 : Space d) η, ∀ w : Space d, w ≠ 0 →
        0 < iteratedFDeriv ℝ 2 Ψ v ![w, w]) ∧
      graphExtension ψ (Metric.closedBall 0 η) b = fun z => phaseIntegral Ψ b z.1 z.2 := by
  obtain ⟨Ψ, hΨ, hEq⟩ := exists_contDiff_eqOn_closedBall hη hηδ hψ.smooth
  refine ⟨Ψ, hΨ, fun v hv w hw => ?_, funext fun z => ?_⟩
  · have h1 : Ψ =ᶠ[𝓝 v] ψ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hv] with y hy
      exact hEq (Metric.ball_subset_closedBall hy)
    rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) h1 2).eq_of_nhds]
    exact hψ.hessian v (Metric.ball_subset_ball hηδ.le hv) w hw
  · have h0 : ∀ v, v ∉ Metric.closedBall (0 : Space d) η → b v = 0 := fun v hv =>
      image_eq_zero_of_notMem_tsupport fun h => hv (Metric.ball_subset_closedBall (hsupp h))
    have h2 : phaseIntegral Ψ b z.1 z.2 = ∫ v in Metric.closedBall (0 : Space d) η,
        cexp (I * (⟪z.1, v⟫ + z.2 * Ψ v : ℝ)) * b v :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => by
        rw [h0 v hv, mul_zero]).symm
    rw [graphExtension, h2]
    refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun v hv => ?_
    simp only [hEq hv]

theorem hasCompactSupport_of_tsupport_subset_ball {d : ℕ} {b : Space d → ℂ} {η : ℝ}
    (hsupp : tsupport b ⊆ Metric.ball 0 η) : HasCompactSupport b :=
  (isCompact_closedBall (0 : Space d) η).of_isClosed_subset (isClosed_tsupport b)
    (hsupp.trans Metric.ball_subset_closedBall)

/-- The extension of a smooth density from the graph of a convex phase tends to zero at infinity. -/
theorem graphExtension_tendsto_zero {d : ℕ} (hd : 1 ≤ d) {ψ : Space d → ℝ} {δ η : ℝ}
    (hψ : IsConvexPhase ψ δ) (hη : 0 < η) (hηδ : η < δ) {b : Space d → ℂ}
    (hb : ContDiff ℝ ∞ b) (hsupp : tsupport b ⊆ Metric.ball 0 η) :
    Tendsto (graphExtension ψ (Metric.closedBall 0 η) b) (cocompact (Space d × ℝ)) (𝓝 0) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨Ψ, hΨ, hH, hE⟩ := exists_graphExtension_eq_phaseIntegral hψ hη hηδ hsupp
  rw [hE]
  exact tendsto_phaseIntegral hΨ hb (hasCompactSupport_of_tsupport_subset_ball hsupp)
    (convex_ball 0 η) hH hsupp

/-- The extension of a smooth density from the graph is continuous. -/
theorem continuous_graphExtension {d : ℕ} {ψ : Space d → ℝ} {δ η : ℝ}
    (hψ : IsConvexPhase ψ δ) (hη : 0 < η) (hηδ : η < δ) {b : Space d → ℂ}
    (hb : ContDiff ℝ ∞ b) (hsupp : tsupport b ⊆ Metric.ball 0 η) :
    Continuous (graphExtension ψ (Metric.closedBall 0 η) b) := by
  obtain ⟨Ψ, hΨ, -, hE⟩ := exists_graphExtension_eq_phaseIntegral hψ hη hηδ hsupp
  rw [hE]
  exact continuous_phaseIntegral hΨ.continuous hb.continuous
    (hasCompactSupport_of_tsupport_subset_ball hsupp)

/-! ### Radial integration -/

/-- If `G` is continuous and vanishes at infinity, then so does the radial Fourier integral
`∫ e^{i r s} χ(r) G(r y) dr` in `(y, s)`. -/
theorem tendsto_radial_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {G : V → ℂ} (hG : Continuous G) (hG0 : Tendsto G (cocompact V) (𝓝 0))
    {χ : ℝ → ℂ} (hχ : Continuous χ) (hχs : tsupport χ ⊆ Ioo 1 2) :
    Tendsto (fun z : V × ℝ => ∫ r : ℝ, cexp (I * (r * z.2 : ℝ)) * χ r * G (r • z.1))
      (cocompact (V × ℝ)) (𝓝 0) := by
  have hχc : HasCompactSupport χ :=
    (isCompact_Icc (a := (1 : ℝ)) (b := 2)).of_isClosed_subset (isClosed_tsupport χ)
      (hχs.trans Ioo_subset_Icc_self)
  have hχi : Integrable fun r => ‖χ r‖ := (hχ.integrable_of_hasCompactSupport hχc).norm
  set M : ℝ := ∫ r, ‖χ r‖ with hM
  have hM0 : 0 ≤ M := integral_nonneg fun r => norm_nonneg _
  -- a pointwise bound for `H` on the support of `χ` bounds the integral
  have hbound : ∀ (H : ℝ → ℂ) (s ε : ℝ), 0 < ε → (∀ r ∈ Ioo (1 : ℝ) 2, ‖H r‖ ≤ ε / (M + 1)) →
      ‖∫ r : ℝ, cexp (I * (r * s : ℝ)) * χ r * H r‖ < ε := by
    intro H s ε hε hH
    have h1 : ‖∫ r : ℝ, cexp (I * (r * s : ℝ)) * χ r * H r‖ ≤ ∫ r, ε / (M + 1) * ‖χ r‖ := by
      refine norm_integral_le_of_norm_le (hχi.const_mul _) (Eventually.of_forall fun r => ?_)
      rw [norm_mul, norm_mul, norm_exp_I_mul, one_mul, mul_comm]
      by_cases hr : r ∈ tsupport χ
      · exact mul_le_mul_of_nonneg_right (hH r (hχs hr)) (norm_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hr]
    refine h1.trans_lt ?_
    rw [integral_const_mul, ← hM, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  refine tendsto_zero_of_uniform_of_pointwise
    (G := fun (y : V) (s : ℝ) => ∫ r : ℝ, cexp (I * (r * s : ℝ)) * χ r * G (r • y)) ?_ ?_ ?_
  · intro ε hε
    have h1 : ∀ᶠ v in cocompact V, ‖G v‖ < ε / (M + 1) :=
      NormedAddGroup.tendsto_nhds_zero.1 hG0 _ (by positivity)
    rw [← Metric.cobounded_eq_cocompact] at h1 ⊢
    obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.1 h1
    refine hasBasis_cobounded_norm.eventually_iff.2 ⟨max R 0, trivial, fun y hy s => ?_⟩
    refine hbound (fun r => G (r • y)) s ε hε fun r hr => (hR ?_).le
    have hy' : max R 0 ≤ ‖y‖ := hy
    change R ≤ ‖r • y‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hr.1])]
    nlinarith [hr.1, norm_nonneg y, le_max_left R 0]
  · intro y
    refine (tendsto_integral_exp_inner (E := ℝ) fun r => χ r * G (r • y)).congr fun s => ?_
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp [mul_assoc]
  · intro ε hε
    have hu := hG.uniformContinuous_of_tendsto_cocompact hG0
    obtain ⟨κ, hκ, hκG⟩ := Metric.uniformContinuous_iff.1 hu (ε / (M + 1)) (by positivity)
    refine ⟨κ / 2, by positivity, fun y y' s hyy => ?_⟩
    have hi : ∀ y : V, Integrable fun r : ℝ => cexp (I * (r * s : ℝ)) * χ r * G (r • y) :=
      fun y => Continuous.integrable_of_hasCompactSupport (by fun_prop) hχc.mul_left.mul_right
    rw [← integral_sub (hi y) (hi y')]
    simp only [← mul_sub]
    refine hbound (fun r => G (r • y) - G (r • y')) s ε hε fun r hr => ?_
    rw [← dist_eq_norm]
    refine (hκG ?_).le
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (by linarith [hr.1])]
    nlinarith [hr.1, hr.2, dist_nonneg (x := y) (y := y')]

/-- The same for the cone over the graph, with a smooth radial factor supported in `(1, 2)`. -/
theorem coneGraph_tendsto_zero {d : ℕ} (hd : 1 ≤ d) {ψ : Space d → ℝ} {δ η : ℝ}
    (hψ : IsConvexPhase ψ δ) (hη : 0 < η) (hηδ : η < δ) {b : Space d → ℂ} {χ : ℝ → ℂ}
    (hb : ContDiff ℝ ∞ b) (hsupp : tsupport b ⊆ Metric.ball 0 η) (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ Ioo 1 2) :
    Tendsto (fun z : (Space d × ℝ) × ℝ => ∫ r : ℝ, cexp (I * (r * z.2 : ℝ)) * χ r *
        graphExtension ψ (Metric.closedBall 0 η) b (r • z.1))
      (cocompact ((Space d × ℝ) × ℝ)) (𝓝 0) := by
  exact tendsto_radial_integral (continuous_graphExtension hψ hη hηδ hb hsupp)
    (graphExtension_tendsto_zero hd hψ hη hηδ hb hsupp) hχ.continuous hχs

/-- Finitely many functions vanishing at infinity can be translated so that on each translated
bounded set the other functions are small. -/
theorem exists_separating_translations {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] {J : ℕ} (F : Fin J → V → ℂ)
    (hF : ∀ j, Tendsto (F j) (cocompact V) (𝓝 0)) (B : Fin J → Set V)
    (hB : ∀ j, Bornology.IsBounded (B j)) (ε : ℝ) (hε : 0 < ε) :
    ∃ τ : Fin J → V, ∀ j, ∀ y ∈ B j, ∑ i ∈ Finset.univ.erase j, ‖F i (y + τ j - τ i)‖ ≤ ε := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · exact ⟨0, fun j => j.elim0⟩
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  -- outside a large ball all functions are at most `ε / J`
  have h1 : ∀ᶠ v in Bornology.cobounded V, ∀ i, ‖F i v‖ < ε / J := by
    rw [Metric.cobounded_eq_cocompact, eventually_all]
    exact fun i => NormedAddGroup.tendsto_nhds_zero.1 (hF i) _ (by positivity)
  obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.1 h1
  -- all sets lie in one ball
  obtain ⟨S, hS⟩ := (Bornology.isBounded_iUnion.2 hB).exists_norm_le
  obtain ⟨e, he⟩ := exists_norm_eq V (zero_le_one (α := ℝ))
  set L : ℝ := max (R + S) 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  refine ⟨fun j => ((j : ℝ) * L) • e, fun j y hy => ?_⟩
  have hterm : ∀ i ∈ Finset.univ.erase j,
      ‖F i (y + ((j : ℝ) * L) • e - ((i : ℝ) * L) • e)‖ ≤ ε / J := by
    intro i hi
    refine (hR ?_ i).le
    change R ≤ ‖y + ((j : ℝ) * L) • e - ((i : ℝ) * L) • e‖
    have hij : (1 : ℝ) ≤ |(j : ℝ) - i| := by
      have h2 : ((j : ℕ) : ℤ) - (i : ℕ) ≠ 0 := by
        have h3 : (i : ℕ) ≠ j := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
        omega
      exact_mod_cast Int.one_le_abs h2
    have h4 : ‖(((j : ℝ) - i) * L) • e‖ = |(j : ℝ) - i| * L := by
      rw [norm_smul, he, mul_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL0]
    have h5 : y + ((j : ℝ) * L) • e - ((i : ℝ) * L) • e = (((j : ℝ) - i) * L) • e + y := by
      rw [sub_mul, sub_smul]
      abel
    have h6 : ‖y‖ ≤ S := hS y (mem_iUnion.2 ⟨j, hy⟩)
    have h7 : ‖(((j : ℝ) - i) * L) • e‖ ≤ ‖(((j : ℝ) - i) * L) • e + y‖ + ‖y‖ := by
      simpa using norm_sub_le ((((j : ℝ) - i) * L) • e + y) y
    rw [h5]
    nlinarith [le_max_left (R + S) 0]
  calc ∑ i ∈ Finset.univ.erase j, ‖F i (y + ((j : ℝ) * L) • e - ((i : ℝ) * L) • e)‖
      ≤ (Finset.univ.erase j).card • (ε / J) := Finset.sum_le_card_nsmul _ _ _ hterm
    _ ≤ J * (ε / J) := by
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_erase_le).trans_eq (by simp)
    _ = ε := by field_simp

end ReverseSquareKnapp
