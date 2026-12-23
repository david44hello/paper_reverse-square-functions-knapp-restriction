-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.Basic

/-!
# Lifting functions on `ℝⁿ` to functions on `ℝⁿ × ℝ` near a hyperplane section

A Schwartz function `f` on `ℝⁿ` is multiplied by a fixed function of the extra variable whose
transform lives in `[1 - h, 1 + h]`, then composed with the isometry that exchanges the direction
`ν` with the extra axis, and dilated by `h⁻¹`. All `Lʳ` norms change by one common factor.
-/

@[expose] public section

namespace ReverseSquareKnapp.SurfaceSection

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap

/-! ### Tensor products of Schwartz functions -/

theorem norm_iteratedFDeriv_comp_le_of_norm_le_one {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (L : G →L[ℝ] E) (hL : ‖L‖ ≤ 1)
    (f : 𝓢(E, ℂ)) (i : ℕ) (z : G) :
    ‖iteratedFDeriv ℝ i (fun z => f (L z)) z‖ ≤ ‖iteratedFDeriv ℝ i f (L z)‖ := by
  have h := L.iteratedFDeriv_comp_right (f.smooth ⊤) z (i := i) (mod_cast le_top)
  change ‖iteratedFDeriv ℝ i (f ∘ L) z‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Finset.prod_const]
  exact pow_le_one₀ (norm_nonneg _) hL

/-- The Schwartz function `(x, s) ↦ f x * η s` on `ℝⁿ × ℝ`. -/
noncomputable def schwartzTensor {n : ℕ} (f : 𝓢(Space n, ℂ)) (η : 𝓢(ℝ, ℂ)) :
    𝓢(WithLp 2 (Space n × ℝ), ℂ) where
  toFun z := f z.fst * η z.snd
  smooth' := ((f.smooth ⊤).comp (WithLp.fstL 2 ℝ (Space n) ℝ).contDiff).mul
    ((η.smooth ⊤).comp (WithLp.sndL 2 ℝ (Space n) ℝ).contDiff)
  decay' k m := by
    have hfst : ‖WithLp.fstL 2 ℝ (Space n) ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
        simpa using WithLp.norm_fst_le _ z
    have hsnd : ‖WithLp.sndL 2 ℝ (Space n) ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
        simpa using WithLp.norm_snd_le _ z
    choose Cf hCf using fun k i : ℕ => f.decay k i
    choose Ce hCe using fun k i : ℕ => η.decay k i
    refine ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
      (2 ^ k * (Cf k i * Ce 0 (m - i) + Cf 0 i * Ce k (m - i))), fun z => ?_⟩
    have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞)
      ((f.smooth ⊤).comp (WithLp.fstL 2 ℝ (Space n) ℝ).contDiff)
      ((η.smooth ⊤).comp (WithLp.sndL 2 ℝ (Space n) ℝ).contDiff) z (n := m) (mod_cast le_top)
    refine (mul_le_mul_of_nonneg_left hmul (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := norm_iteratedFDeriv_comp_le_of_norm_le_one _ hfst f i z
    have h2 := norm_iteratedFDeriv_comp_le_of_norm_le_one _ hsnd η (m - i) z
    have hz : ‖z‖ ^ k ≤ 2 ^ k * (‖z.fst‖ ^ k + ‖z.snd‖ ^ k) := by
      have hle : ‖z‖ ≤ 2 * max ‖z.fst‖ ‖z.snd‖ := by
        have hsq := WithLp.prod_norm_sq_eq_of_L2 z
        have ha := le_max_left ‖z.fst‖ ‖z.snd‖
        have hb := le_max_right ‖z.fst‖ ‖z.snd‖
        have ha0 := norm_nonneg z.fst
        have hb0 := norm_nonneg z.snd
        nlinarith [norm_nonneg z]
      calc ‖z‖ ^ k ≤ (2 * max ‖z.fst‖ ‖z.snd‖) ^ k := by gcongr
        _ = 2 ^ k * (max ‖z.fst‖ ‖z.snd‖) ^ k := mul_pow _ _ _
        _ ≤ 2 ^ k * (‖z.fst‖ ^ k + ‖z.snd‖ ^ k) := by
          gcongr
          rcases max_cases ‖z.fst‖ ‖z.snd‖ with h | h <;> rw [h.1]
          · exact le_add_of_nonneg_right (by positivity)
          · exact le_add_of_nonneg_left (by positivity)
    set a := ‖iteratedFDeriv ℝ i f z.fst‖
    set b := ‖iteratedFDeriv ℝ (m - i) η z.snd‖
    have e1 : ‖z.fst‖ ^ k * a ≤ Cf k i := (hCf k i).2 _
    have e2 : a ≤ Cf 0 i := by simpa using (hCf 0 i).2 z.fst
    have e3 : ‖z.snd‖ ^ k * b ≤ Ce k (m - i) := (hCe k (m - i)).2 _
    have e4 : b ≤ Ce 0 (m - i) := by simpa using (hCe 0 (m - i)).2 z.snd
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have key : ‖z‖ ^ k * (a * b) ≤
        2 ^ k * (Cf k i * Ce 0 (m - i) + Cf 0 i * Ce k (m - i)) := by
      calc ‖z‖ ^ k * (a * b) ≤ 2 ^ k * (‖z.fst‖ ^ k + ‖z.snd‖ ^ k) * (a * b) := by gcongr
        _ = 2 ^ k * ((‖z.fst‖ ^ k * a) * b + a * (‖z.snd‖ ^ k * b)) := by ring
        _ ≤ _ := by
          gcongr
          · exact (hCf k i).1.le
          · exact (hCf 0 i).1.le
    calc ‖z‖ ^ k * ((m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f ∘ WithLp.fstL 2 ℝ (Space n) ℝ) z‖ *
          ‖iteratedFDeriv ℝ (m - i) (η ∘ WithLp.sndL 2 ℝ (Space n) ℝ) z‖)
        ≤ ‖z‖ ^ k * ((m.choose i : ℝ) * a * b) := by
          gcongr
          · exact h1
          · exact h2
      _ = (m.choose i : ℝ) * (‖z‖ ^ k * (a * b)) := by ring
      _ ≤ _ := by gcongr

theorem schwartzTensor_apply {n : ℕ} (f : 𝓢(Space n, ℂ)) (η : 𝓢(ℝ, ℂ))
    (z : WithLp 2 (Space n × ℝ)) : schwartzTensor f η z = f z.fst * η z.snd := rfl

theorem fourier_schwartzTensor {n : ℕ} (f : 𝓢(Space n, ℂ)) (η : 𝓢(ℝ, ℂ))
    (ζ : WithLp 2 (Space n × ℝ)) :
    𝓕 (schwartzTensor f η : WithLp 2 (Space n × ℝ) → ℂ) ζ
      = 𝓕 (f : Space n → ℂ) ζ.fst * 𝓕 (η : ℝ → ℂ) ζ.snd := by
  rw [Real.fourier_eq', Real.fourier_eq', Real.fourier_eq', ← integral_prod_mul,
    ← (WithLp.volume_preserving_toLp (Space n) ℝ).integral_comp
      (MeasurableEquiv.toLp 2 (Space n × ℝ)).measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [schwartzTensor_apply, WithLp.prod_inner_apply, smul_eq_mul, mul_add,
    Complex.ofReal_add, add_mul, Complex.exp_add]
  change _ * _ * (f z.1 * η z.2) = (_ * f z.1) * (_ * η z.2)
  rw [mul_mul_mul_comm]
  rfl

/-! ### The exchange isometry -/

/-- The vector `(ν, -1)`. -/
noncomputable def swapAxis {n : ℕ} (ν : Space n) : WithLp 2 (Space n × ℝ) := WithLp.toLp 2 (ν, -1)

/-- The reflection of `ℝⁿ × ℝ` that exchanges the unit vector `ν` with the last axis. -/
noncomputable def swapIso {n : ℕ} (ν : Space n) :
    WithLp 2 (Space n × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (Space n × ℝ) :=
  (ℝ ∙ swapAxis ν)ᗮ.reflection

theorem swapIso_apply {n : ℕ} {ν : Space n} (hν : ‖ν‖ = 1) (z : WithLp 2 (Space n × ℝ)) :
    swapIso ν z = WithLp.toLp 2 (z.fst - ⟪z.fst, ν⟫ • ν + z.snd • ν, ⟪z.fst, ν⟫) := by
  have hn : ‖swapAxis ν‖ ^ 2 = 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [swapAxis, hν]; norm_num
  have hi : ⟪swapAxis ν, z⟫ = ⟪z.fst, ν⟫ - z.snd := by
    simp [swapAxis, WithLp.prod_inner_apply, real_inner_comm, sub_eq_add_neg]
  rw [swapIso, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id, hn, hi]
  have e : (2 : ℕ) • ((⟪z.fst, ν⟫ - z.snd) / 2) • swapAxis ν
      = (⟪z.fst, ν⟫ - z.snd) • swapAxis ν := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; congr 1; push_cast; ring
  rw [e]
  apply (WithLp.ofLp_injective 2)
  ext1
  · simp [swapAxis, sub_smul]; abel
  · simp [swapAxis]

theorem swapIso_swapIso {n : ℕ} (ν : Space n) (z : WithLp 2 (Space n × ℝ)) :
    swapIso ν (swapIso ν z) = z := Submodule.reflection_reflection _ _

/-! ### The lift -/

/-- The dilation `z ↦ h⁻¹ z` followed by the exchange isometry. -/
noncomputable def liftMap {n : ℕ} (ν : Space n) {h : ℝ} (hh : 0 < h) :
    WithLp 2 (Space n × ℝ) ≃L[ℝ] WithLp 2 (Space n × ℝ) :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 h⁻¹ (inv_ne_zero hh.ne'))).trans
    (swapIso ν).toContinuousLinearEquiv

theorem liftMap_apply {n : ℕ} (ν : Space n) {h : ℝ} (hh : 0 < h) (z : WithLp 2 (Space n × ℝ)) :
    liftMap ν hh z = swapIso ν (h⁻¹ • z) := rfl

/-- The lift of `f`. -/
noncomputable def lift {n : ℕ} (ν : Space n) {h : ℝ} (hh : 0 < h) (η : 𝓢(ℝ, ℂ))
    (f : 𝓢(Space n, ℂ)) : 𝓢(WithLp 2 (Space n × ℝ), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (liftMap ν hh) (schwartzTensor f η)

theorem lift_apply {n : ℕ} (ν : Space n) {h : ℝ} (hh : 0 < h) (η : 𝓢(ℝ, ℂ)) (f : 𝓢(Space n, ℂ))
    (z : WithLp 2 (Space n × ℝ)) :
    lift ν hh η f z = f (liftMap ν hh z).fst * η (liftMap ν hh z).snd := rfl

theorem fourier_comp_inv_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (F : E → ℂ) {h : ℝ} (hh : 0 < h)
    (ζ : E) :
    𝓕 (fun z => F (h⁻¹ • z)) ζ = |h ^ Module.finrank ℝ E| • 𝓕 F (h • ζ) := by
  rw [Real.fourier_eq', Real.fourier_eq', ← Measure.integral_comp_inv_smul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have : ⟪h⁻¹ • z, h • ζ⟫ = ⟪z, ζ⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right]; field_simp
  simp only [this]

theorem fourier_lift {n : ℕ} (ν : Space n) {h : ℝ} (hh : 0 < h) (η : 𝓢(ℝ, ℂ)) (f : 𝓢(Space n, ℂ))
    (ζ : WithLp 2 (Space n × ℝ)) :
    𝓕 (lift ν hh η f : WithLp 2 (Space n × ℝ) → ℂ) ζ
      = |h ^ Module.finrank ℝ (WithLp 2 (Space n × ℝ))| •
        (𝓕 (f : Space n → ℂ) (swapIso ν (h • ζ)).fst * 𝓕 (η : ℝ → ℂ) (swapIso ν (h • ζ)).snd) := by
  have h1 : (lift ν hh η f : WithLp 2 (Space n × ℝ) → ℂ)
      = fun z => ((schwartzTensor f η : WithLp 2 (Space n × ℝ) → ℂ) ∘ swapIso ν) (h⁻¹ • z) := rfl
  rw [h1, fourier_comp_inv_smul _ hh, Real.fourier_comp_linearIsometry, fourier_schwartzTensor]

/-! ### Norms -/

theorem eLpNorm_tensor {n : ℕ} {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≠ ⊤) {u : Space n → ℝ} {v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    eLpNorm (fun z : WithLp 2 (Space n × ℝ) => u z.fst * v z.snd) r volume
      = eLpNorm u r volume * eLpNorm v r volume := by
  have hc : Continuous fun z : Space n × ℝ => u z.1 * v z.2 := by fun_prop
  have h1 : eLpNorm (fun z : WithLp 2 (Space n × ℝ) => u z.fst * v z.snd) r volume
      = eLpNorm (fun z : Space n × ℝ => u z.1 * v z.2) r volume :=
    eLpNorm_comp_measurePreserving hc.aestronglyMeasurable
      (WithLp.volume_preserving_ofLp (Space n) ℝ)
  rw [h1, eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr hc.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr hu.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hr hv.aestronglyMeasurable,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← lintegral_prod_mul]
  · congr 1
    refine lintegral_congr fun z => ?_
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
  · exact (hu.enorm.measurable.pow_const _).aemeasurable
  · exact (hv.enorm.measurable.pow_const _).aemeasurable

/-- The common factor of all norms of lifts. -/
noncomputable def liftFactor (n : ℕ) (h : ℝ) (r : ℝ≥0∞) (η : 𝓢(ℝ, ℂ)) : ℝ≥0∞ :=
  ENNReal.ofReal |((h⁻¹) ^ Module.finrank ℝ (WithLp 2 (Space n × ℝ)))⁻¹| ^ (1 / r).toReal *
    eLpNorm η r volume

theorem eLpNorm_lift {n : ℕ} (ν : Space n) {h : ℝ} (hh : 0 < h) {r : ℝ≥0∞} (hr0 : r ≠ 0)
    (hr : r ≠ ⊤) (η : 𝓢(ℝ, ℂ)) {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {u : Space n → E₁} {w : WithLp 2 (Space n × ℝ) → E₂} (hu : Continuous u) (hw : Continuous w)
    (huw : ∀ z, ‖w z‖ = ‖u (liftMap ν hh z).fst‖ * ‖η (liftMap ν hh z).snd‖) :
    eLpNorm w r volume = liftFactor n h r η * eLpNorm u r volume := by
  set F : WithLp 2 (Space n × ℝ) → ℝ := fun z => ‖u z.fst‖ * ‖η z.snd‖ with hF
  have hη : Continuous η := η.continuous
  have hFc : Continuous F := by
    have h1 : Continuous fun z : WithLp 2 (Space n × ℝ) => z.fst :=
      (WithLp.fstL 2 ℝ (Space n) ℝ).continuous
    have h2 : Continuous fun z : WithLp 2 (Space n × ℝ) => z.snd :=
      (WithLp.sndL 2 ℝ (Space n) ℝ).continuous
    exact (hu.comp h1).norm.mul (hη.comp h2).norm
  have hG : Continuous (F ∘ swapIso ν) := hFc.comp (swapIso ν).continuous
  have e1 : eLpNorm w r volume = eLpNorm ((F ∘ swapIso ν) ∘ (h⁻¹ • ·)) r volume := by
    refine eLpNorm_congr_norm_ae hw.aestronglyMeasurable
      (hG.comp (continuous_const_smul _)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [huw z]
    simp only [Function.comp_apply, hF, norm_mul, norm_norm]
    rfl
  have hh' : h⁻¹ ≠ 0 := inv_ne_zero hh.ne'
  have hs : Continuous fun z : WithLp 2 (Space n × ℝ) => h⁻¹ • z := continuous_const_smul _
  have e2 : eLpNorm ((F ∘ swapIso ν) ∘ (h⁻¹ • ·)) r volume
      = eLpNorm (F ∘ swapIso ν) r (Measure.map (h⁻¹ • ·) volume) :=
    (eLpNorm_map_measure hG.aestronglyMeasurable hs.measurable.aemeasurable).symm
  rw [e1, e2, Measure.map_addHaar_smul _ hh',
    eLpNorm_smul_measure_of_ne_top hr _ _ hG.aestronglyMeasurable,
    eLpNorm_comp_measurePreserving hFc.aestronglyMeasurable (swapIso ν).measurePreserving,
    hF, eLpNorm_tensor hr0 hr hu.norm hη.norm, eLpNorm_norm _ hu.aestronglyMeasurable,
    eLpNorm_norm _ hη.aestronglyMeasurable, liftFactor, smul_eq_mul]
  ring

/-- A nonzero Schwartz function on the line with frequencies in `[1 - h, 1 + h]`. -/
theorem exists_unit_frequency {h : ℝ} (hh : 0 < h) :
    ∃ η : 𝓢(ℝ, ℂ), η ≠ 0 ∧ ∀ s : ℝ, 𝓕 (η : ℝ → ℂ) ((2 * Real.pi)⁻¹ * s) ≠ 0 → |s - 1| ≤ h := by
  have hpi : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
  let b : ContDiffBump ((2 * Real.pi)⁻¹ : ℝ) :=
    ⟨(2 * Real.pi)⁻¹ * h / 2, (2 * Real.pi)⁻¹ * h, by positivity, by linarith [mul_pos hpi hh]⟩
  have hbs : ContDiff ℝ ∞ (fun x => ((b x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  have hbc : HasCompactSupport (fun x => ((b x : ℝ) : ℂ)) :=
    b.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  let B : 𝓢(ℝ, ℂ) := hbc.toSchwartzMap hbs
  have hB : ∀ x, B x = ((b x : ℝ) : ℂ) := fun _ => rfl
  refine ⟨𝓕⁻ B, fun h0 => ?_, fun s hs => ?_⟩
  · have h1 : 𝓕 (𝓕⁻ B) = B := FourierTransform.fourier_fourierInv_eq B
    rw [h0] at h1
    have h2 : B (2 * Real.pi)⁻¹ = 0 := by
      rw [← h1]
      simp
    rw [hB, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)] at h2
    simp at h2
  · have h1 : 𝓕 (𝓕⁻ B) = B := FourierTransform.fourier_fourierInv_eq B
    rw [← SchwartzMap.fourier_coe, h1, hB] at hs
    have h2 : b ((2 * Real.pi)⁻¹ * s) ≠ 0 := by simpa using hs
    have h3 : (2 * Real.pi)⁻¹ * s ∈ Function.support b := h2
    rw [b.support_eq, Metric.mem_ball, Real.dist_eq] at h3
    have h4 : (2 * Real.pi)⁻¹ * s - (2 * Real.pi)⁻¹ = (2 * Real.pi)⁻¹ * (s - 1) := by ring
    rw [h4, abs_mul, abs_of_pos hpi] at h3
    exact (lt_of_mul_lt_mul_left h3 hpi.le).le

theorem liftFactor_ne_zero {n : ℕ} {h : ℝ} (hh : 0 < h) {r : ℝ≥0∞} (hr0 : r ≠ 0) {η : 𝓢(ℝ, ℂ)}
    (hη : η ≠ 0) : liftFactor n h r η ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · refine (ENNReal.rpow_pos ?_ ENNReal.ofReal_ne_top).ne'
    rw [ENNReal.ofReal_pos]
    positivity
  · rw [Ne, eLpNorm_eq_zero_iff hr0]
    intro h0
    exact hη (DFunLike.coe_injective ((η.continuous.ae_eq_iff_eq volume continuous_zero).1 h0))

theorem liftFactor_ne_top {n : ℕ} {h : ℝ} {r : ℝ≥0∞} (η : 𝓢(ℝ, ℂ)) :
    liftFactor n h r η ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
    (η.memLp r volume).eLpNorm_ne_top

theorem continuous_squareFunction {α : Type*} [TopologicalSpace α] {m : ℕ} {f : Fin m → α → ℂ}
    (hf : ∀ j, Continuous (f j)) : Continuous (squareFunction f) := by
  unfold squareFunction
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ => (hf j).norm.pow 2)

/-- The lift: frequencies move to a neighborhood of a section of a cone, and all `Lʳ` norms of sums
and square functions are multiplied by one common factor. -/
theorem exists_lift {n : ℕ} {ν : Space n} (hν : ‖ν‖ = 1) {h : ℝ} (hh : 0 < h) {r : ℝ≥0∞}
    (hr0 : r ≠ 0) (hr : r ≠ ⊤) :
    ∃ (L : 𝓢(Space n, ℂ) → 𝓢(WithLp 2 (Space n × ℝ), ℂ)) (A : ℝ≥0∞), A ≠ 0 ∧ A ≠ ⊤ ∧
      (∀ f ζ, 𝓕 (L f : WithLp 2 (Space n × ℝ) → ℂ) ((2 * Real.pi)⁻¹ • ζ) ≠ 0 →
        ∃ (x : Space n) (s : ℝ), 𝓕 (f : Space n → ℂ) ((2 * Real.pi)⁻¹ • x) ≠ 0 ∧ |s - 1| ≤ h ∧
          h • ζ.fst = x - ⟪x, ν⟫ • ν + s • ν ∧ h * ζ.snd = ⟪x, ν⟫) ∧
      (∀ (m : ℕ) (f : Fin m → 𝓢(Space n, ℂ)), eLpNorm (fun z => ∑ j, L (f j) z) r volume
        = A * eLpNorm (fun x => ∑ j, f j x) r volume) ∧
      ∀ (m : ℕ) (f : Fin m → 𝓢(Space n, ℂ)), eLpNorm (squareFunction fun j => ⇑(L (f j))) r volume
        = A * eLpNorm (squareFunction fun j => ⇑(f j)) r volume := by
  obtain ⟨η, hη0, hη⟩ := exists_unit_frequency hh
  refine ⟨lift ν hh η, liftFactor n h r η, liftFactor_ne_zero hh hr0 hη0, liftFactor_ne_top η,
    fun f ζ hζ => ?_, fun m f => ?_, fun m f => ?_⟩
  · set z := swapIso ν (h • ζ) with hz
    have hz' : swapIso ν (h • ((2 * Real.pi)⁻¹ • ζ)) = (2 * Real.pi)⁻¹ • z := by
      rw [hz, smul_comm, map_smul]
    rw [fourier_lift, hz'] at hζ
    have h1 := right_ne_zero_of_smul hζ
    have h2 := left_ne_zero_of_mul h1
    have h3 := right_ne_zero_of_mul h1
    refine ⟨z.fst, z.snd, h2, hη _ h3, ?_⟩
    have h4 : h • ζ = swapIso ν z := (swapIso_swapIso ν _).symm
    rw [swapIso_apply hν] at h4
    exact ⟨congrArg WithLp.fst h4, congrArg WithLp.snd h4⟩
  · refine eLpNorm_lift ν hh hr0 hr η
      (continuous_finsetSum _ fun j _ => (f j).continuous)
      (continuous_finsetSum _ fun j _ => (lift ν hh η (f j)).continuous) fun z => ?_
    simp only [lift_apply, ← Finset.sum_mul, norm_mul]
  · refine eLpNorm_lift ν hh hr0 hr η (continuous_squareFunction fun j => (f j).continuous)
      (continuous_squareFunction fun j => (lift ν hh η (f j)).continuous) fun z => ?_
    simp only [squareFunction, lift_apply, norm_mul, mul_pow, ← Finset.sum_mul]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), norm_mul, norm_norm]

end ReverseSquareKnapp.SurfaceSection
