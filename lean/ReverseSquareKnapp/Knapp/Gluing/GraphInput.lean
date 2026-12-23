-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Charts
public import ReverseSquareKnapp.Knapp.Gluing.Rescale

/-! # The open-range extension bound for graphs of convex functions -/

@[expose] public section

namespace ReverseSquareKnapp.Gluing

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

theorem exists_frame (d : ℕ) :
    Nonempty (Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ)) := by
  have h : Module.finrank ℝ (WithLp 2 (Space d × ℝ)) = d + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (Space d × ℝ)).finrank_eq]
    simp
  exact ⟨((stdOrthonormalBasis ℝ (WithLp 2 (Space d × ℝ))).reindex (finCongr h)).repr.symm⟩

section frame

variable {d : ℕ} (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ))

/-- The horizontal part of a point in the frame `O`. -/
noncomputable def horizontal : Space (d + 1) →L[ℝ] Space d :=
  (WithLp.fstL 2 ℝ (Space d) ℝ).comp (O.toContinuousLinearEquiv : Space (d + 1) →L[ℝ] _)

/-- The vertical part of a point in the frame `O`. -/
noncomputable def vertical : Space (d + 1) →L[ℝ] ℝ :=
  (WithLp.sndL 2 ℝ (Space d) ℝ).comp (O.toContinuousLinearEquiv : Space (d + 1) →L[ℝ] _)

theorem horizontal_symm (v : Space d) (t : ℝ) :
    horizontal O (O.symm (WithLp.toLp 2 (v, t))) = v := by
  simp [horizontal]

theorem vertical_symm (v : Space d) (t : ℝ) :
    vertical O (O.symm (WithLp.toLp 2 (v, t))) = t := by
  simp [vertical]

theorem horizontal_graphPoint (Ψ : Space d → ℝ) (v : Space d) :
    horizontal O (graphPoint O 0 Ψ v) = v := by
  rw [graphPoint, zero_add, horizontal_symm]

theorem vertical_graphPoint (Ψ : Space d → ℝ) (v : Space d) :
    vertical O (graphPoint O 0 Ψ v) = Ψ v := by
  rw [graphPoint, zero_add, vertical_symm]

theorem eq_symm_toLp (x : Space (d + 1)) :
    x = O.symm (WithLp.toLp 2 (horizontal O x, vertical O x)) := by
  apply O.injective
  rw [O.apply_symm_apply]
  rfl

theorem lipschitzWith_horizontal : LipschitzWith 1 (horizontal O) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub, ← O.norm_map (x - y)]
  exact WithLp.norm_fst_le _ (O (x - y))

theorem graphPoint_continuousOn {Ψ : Space d → ℝ} {K : Set (Space d)} (h : ContinuousOn Ψ K) :
    ContinuousOn (graphPoint O 0 Ψ) K := by
  have h1 : Continuous fun p : Space d × ℝ => (0 : Space (d + 1)) + O.symm (WithLp.toLp 2 p) := by
    fun_prop
  exact h1.comp_continuousOn (continuousOn_id.prodMk h)

/-! ### The graph as a hypersurface -/

/-- The function defining the graph of `Ψ`. -/
noncomputable def graphDefining (Ψ : Space d → ℝ) (x : Space (d + 1)) : ℝ :=
  Ψ (horizontal O x) - vertical O x

theorem hasFDerivAt_graphDefining {Ψ : Space d → ℝ} {x : Space (d + 1)}
    (h : DifferentiableAt ℝ Ψ (horizontal O x)) :
    HasFDerivAt (graphDefining O Ψ)
      ((fderiv ℝ Ψ (horizontal O x)).comp (horizontal O) - vertical O) x :=
  (h.hasFDerivAt.comp x (horizontal O).hasFDerivAt).sub (vertical O).hasFDerivAt

theorem isLocalDefining_graph {Ψ : Space d → ℝ} {U : Set (Space d)} (hU : IsOpen U)
    (hΨ : ContDiffOn ℝ ∞ Ψ U) {p : Space d} (hp : p ∈ U) :
    IsLocalDefining (graphPoint O 0 Ψ '' U) (graphPoint O 0 Ψ p) (horizontal O ⁻¹' U)
      (graphDefining O Ψ) where
  isOpen := hU.preimage (horizontal O).continuous
  mem := by rw [mem_preimage, horizontal_graphPoint]; exact hp
  smooth := (hΨ.comp (horizontal O).contDiff.contDiffOn fun _ hx => hx).sub
    (vertical O).contDiff.contDiffOn
  zeroSet := by
    ext x
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hx⟩
      exact ⟨hx, by rw [graphDefining, horizontal_graphPoint, vertical_graphPoint, sub_self]⟩
    · rintro ⟨hx, h0⟩
      refine ⟨⟨horizontal O x, hx, ?_⟩, hx⟩
      rw [graphPoint, zero_add, sub_eq_zero.1 h0]
      exact (eq_symm_toLp O x).symm
  fderiv_ne_zero := by
    have hd : DifferentiableAt ℝ Ψ (horizontal O (graphPoint O 0 Ψ p)) := by
      rw [horizontal_graphPoint]
      exact (hΨ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    rw [(hasFDerivAt_graphDefining O hd).fderiv]
    intro h
    have h1 := congrArg (fun T : Space (d + 1) →L[ℝ] ℝ => T (O.symm (WithLp.toLp 2 (0, 1)))) h
    simp [horizontal_symm, vertical_symm] at h1

theorem fderiv_fderiv_graphDefining {Ψ : Space d → ℝ} {U : Set (Space d)} (hU : IsOpen U)
    (hΨ : ContDiffOn ℝ ∞ Ψ U) {p : Space d} (hp : p ∈ U) (v w : Space (d + 1)) :
    fderiv ℝ (fderiv ℝ (graphDefining O Ψ)) (graphPoint O 0 Ψ p) v w
      = fderiv ℝ (fderiv ℝ Ψ) p (horizontal O v) (horizontal O w) := by
  set ξ := graphPoint O 0 Ψ p
  have hξ : horizontal O ξ = p := horizontal_graphPoint O Ψ p
  have hev : fderiv ℝ (graphDefining O Ψ) =ᶠ[𝓝 ξ] fun x =>
      ((ContinuousLinearMap.compL ℝ (Space (d + 1)) (Space d) ℝ).flip (horizontal O))
        (fderiv ℝ Ψ (horizontal O x)) - vertical O := by
    have hm : horizontal O ⁻¹' U ∈ 𝓝 ξ :=
      (hU.preimage (horizontal O).continuous).mem_nhds (by rw [mem_preimage, hξ]; exact hp)
    filter_upwards [hm] with x hx
    exact (hasFDerivAt_graphDefining O
      ((hΨ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))).fderiv
  have hdd : DifferentiableAt ℝ (fderiv ℝ Ψ) (horizontal O ξ) := by
    rw [hξ]
    exact ((hΨ.contDiffAt (hU.mem_nhds hp)).fderiv_right (m := 1) (by norm_cast)).differentiableAt
      (by simp)
  have h1 : HasFDerivAt (fun x =>
      ((ContinuousLinearMap.compL ℝ (Space (d + 1)) (Space d) ℝ).flip (horizontal O))
        (fderiv ℝ Ψ (horizontal O x)) - vertical O)
      (((ContinuousLinearMap.compL ℝ (Space (d + 1)) (Space d) ℝ).flip (horizontal O)).comp
        ((fderiv ℝ (fderiv ℝ Ψ) (horizontal O ξ)).comp (horizontal O))) ξ :=
    (((ContinuousLinearMap.compL ℝ (Space (d + 1)) (Space d) ℝ).flip
      (horizontal O)).hasFDerivAt.comp ξ
        (hdd.hasFDerivAt.comp ξ (horizontal O).hasFDerivAt)).sub_const _
  rw [hev.fderiv_eq, h1.fderiv, hξ]
  rfl

theorem hasDefiniteSecondForm_graph {Ψ : Space d → ℝ} {U : Set (Space d)} (hU : IsOpen U)
    (hΨ : ContDiffOn ℝ ∞ Ψ U) {p : Space d} (hp : p ∈ U)
    (hpos : ∀ w : Space d, w ≠ 0 → 0 < iteratedFDeriv ℝ 2 Ψ p ![w, w]) :
    HasDefiniteSecondForm (graphPoint O 0 Ψ '' U) (graphPoint O 0 Ψ p) := by
  refine ⟨_, _, isLocalDefining_graph O hU hΨ hp, fun v hv hv0 => ?_⟩
  have h1 := hpos (horizontal O v) (by
    intro h0
    apply hv0
    have hd : DifferentiableAt ℝ Ψ (horizontal O (graphPoint O 0 Ψ p)) := by
      rw [horizontal_graphPoint]
      exact (hΨ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    rw [(hasFDerivAt_graphDefining O hd).fderiv] at hv
    have h2 : vertical O v = 0 := by simpa [h0] using hv
    rw [eq_symm_toLp O v, h0, h2]
    exact map_zero _)
  rw [iteratedFDeriv_two_apply] at h1 ⊢
  simpa [fderiv_fderiv_graphDefining O hU hΨ hp] using h1

theorem isEllipticPatch_graph {Ψ : Space d → ℝ} {U K : Set (Space d)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (hpos : ∀ v ∈ U, ∀ w : Space d, w ≠ 0 → 0 < iteratedFDeriv ℝ 2 Ψ v ![w, w]) :
    IsEllipticPatch (graphPoint O 0 Ψ '' U) (graphPoint O 0 Ψ '' K) where
  hypersurface := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, _, isLocalDefining_graph O hU hΨ hp⟩
  subset := image_mono hKU
  isCompact := hK.image_of_continuousOn (graphPoint_continuousOn O (hΨ.continuousOn.mono hKU))
  definite := by
    rintro _ ⟨p, hp, rfl⟩
    exact hasDefiniteSecondForm_graph O hU hΨ (hKU hp) (hpos p (hKU hp))

/-! ### Parameter measure and area -/

theorem volume_le_area_graph (Ψ : Space d → ℝ) (A : Set (Space d)) :
    volume A ≤ (μHE[d] : Measure (Space (d + 1))) (graphPoint O 0 Ψ '' A) := by
  have h1 : horizontal O '' (graphPoint O 0 Ψ '' A) = A := by
    rw [image_image]
    simp [horizontal_graphPoint]
  have h2 := (lipschitzWith_horizontal O).hausdorffMeasure_image_le (d := (d : ℝ))
    (Nat.cast_nonneg d) (graphPoint O 0 Ψ '' A)
  rw [h1] at h2
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume d]
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
  gcongr
  simpa using h2

theorem map_graphPoint_le_area {Ψ : Space d → ℝ} {K : Set (Space d)} (hK : MeasurableSet K)
    (hΨ : ContinuousOn Ψ K) :
    Measure.map (graphPoint O 0 Ψ) (volume.restrict K) ≤ areaMeasure (graphPoint O 0 Ψ '' K) := by
  refine Measure.le_iff.2 fun B hB => ?_
  rw [Measure.map_apply_of_aemeasurable ((graphPoint_continuousOn O hΨ).aemeasurable hK) hB,
    Measure.restrict_apply' hK, areaMeasure, Measure.restrict_apply hB]
  refine (volume_le_area_graph O Ψ _).trans (measure_mono ?_)
  rintro _ ⟨v, ⟨hv, hvK⟩, rfl⟩
  exact ⟨hv, v, hvK, rfl⟩

theorem area_graph_lt_top {Ψ : Space d → ℝ} {U K : Set (Space d)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hΨ : ContDiffOn ℝ ∞ Ψ U) :
    (μHE[d] : Measure (Space (d + 1))) (graphPoint O 0 Ψ '' K) < ⊤ := by
  refine hK.induction_on
    (p := fun A => (μHE[d] : Measure (Space (d + 1))) (graphPoint O 0 Ψ '' A) < ⊤) ?_ ?_ ?_ ?_
  · simp
  · exact fun A B hAB hB => (measure_mono (image_mono hAB)).trans_lt hB
  · intro A B hA hB
    rw [image_union]
    exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hA, hB⟩)
  · intro x hx
    have h1 : ContDiffAt ℝ 1 (graphPoint O 0 Ψ) x := by
      have h2 : ContDiffAt ℝ 1 (fun v => (v, Ψ v)) x :=
        contDiffAt_id.prodMk ((hΨ.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by simp))
      have h3 : ContDiff ℝ 1 fun p : Space d × ℝ =>
          (0 : Space (d + 1)) + O.symm ((WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) ℝ).symm p) :=
        contDiff_const.add (O.symm.contDiff.comp (ContinuousLinearEquiv.contDiff _))
      exact h3.contDiffAt.comp x h2
    obtain ⟨L, t, ht, hL⟩ := h1.exists_lipschitzOnWith
    refine ⟨t ∩ Metric.ball x 1,
      mem_nhdsWithin_of_mem_nhds (inter_mem ht (Metric.ball_mem_nhds x one_pos)), ?_⟩
    have h4 := (hL.mono inter_subset_left).hausdorffMeasure_image_le (d := (d : ℝ))
      (Nat.cast_nonneg d) (s := t ∩ Metric.ball x 1)
    have h5 : (μHE[d] : Measure (Space (d + 1))) (graphPoint O 0 Ψ '' (t ∩ Metric.ball x 1))
        ≤ (L : ℝ≥0∞) ^ (d : ℝ) * volume (t ∩ Metric.ball x 1) := by
      rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume d]
      simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
      rw [mul_smul_comm]
      gcongr
    refine h5.trans_lt (ENNReal.mul_lt_top (by finiteness) ?_)
    exact (measure_mono inter_subset_right).trans_lt measure_ball_lt_top

/-- Data on the graph whose surface extension is the extension of `g` with parameter measure. -/
noncomputable def liftedData (Ψ : Space d → ℝ) (K : Set (Space d)) (g : Space d → ℂ)
    (ξ : Space (d + 1)) : ℂ :=
  ((Measure.map (graphPoint O 0 Ψ) (volume.restrict K)).rnDeriv
    (areaMeasure (graphPoint O 0 Ψ '' K)) ξ).toReal • g (horizontal O ξ)

theorem inner_graphPoint (x : Space d × ℝ) (Ψ : Space d → ℝ) (v : Space d) :
    ⟪O.symm (WithLp.toLp 2 x), graphPoint O 0 Ψ v⟫ = ⟪x.1, v⟫ + x.2 * Ψ v := by
  rw [graphPoint, zero_add, LinearIsometryEquiv.inner_map_map, WithLp.prod_inner_apply]
  simp [mul_comm]

theorem extension_liftedData {Ψ : Space d → ℝ} {K : Set (Space d)} (hK : MeasurableSet K)
    [IsFiniteMeasure (volume.restrict K)]
    [IsFiniteMeasure (areaMeasure (graphPoint O 0 Ψ '' K))]
    (hΨ : ContinuousOn Ψ K) {g : Space d → ℂ} (hg : StronglyMeasurable g) (x : Space d × ℝ) :
    extension (graphPoint O 0 Ψ '' K) (liftedData O Ψ K g) (O.symm (WithLp.toLp 2 x))
      = graphExtension Ψ K g x := by
  set ν := Measure.map (graphPoint O 0 Ψ) (volume.restrict K) with hν
  set σ := areaMeasure (graphPoint O 0 Ψ '' K)
  have hac : ν ≪ σ := (map_graphPoint_le_area O hK hΨ).absolutelyContinuous
  set F : Space (d + 1) → ℂ := fun ξ =>
    cexp (I * (⟪O.symm (WithLp.toLp 2 x), ξ⟫ : ℝ)) * g (horizontal O ξ)
  have h1 : extension (graphPoint O 0 Ψ '' K) (liftedData O Ψ K g) (O.symm (WithLp.toLp 2 x))
      = ∫ ξ, (ν.rnDeriv σ ξ).toReal • F ξ ∂σ := by
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [liftedData, F]
    rw [mul_smul_comm]
  have hF : StronglyMeasurable F :=
    (Continuous.stronglyMeasurable (by fun_prop)).mul
      (hg.comp_measurable (horizontal O).continuous.measurable)
  rw [h1, integral_rnDeriv_smul hac, hν,
    integral_map ((graphPoint_continuousOn O hΨ).aemeasurable hK) hF.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [F, inner_graphPoint, horizontal_graphPoint]

theorem eLpNorm_liftedData_le {Ψ : Space d → ℝ} {K : Set (Space d)} (hK : MeasurableSet K)
    [IsFiniteMeasure (volume.restrict K)]
    [IsFiniteMeasure (areaMeasure (graphPoint O 0 Ψ '' K))]
    (hΨ : ContinuousOn Ψ K) {g : Space d → ℂ} (hg : StronglyMeasurable g) {s : ℝ} (hs : 1 ≤ s) :
    eLpNorm (liftedData O Ψ K g) (ENNReal.ofReal s) (areaMeasure (graphPoint O 0 Ψ '' K))
      ≤ eLpNorm g (ENNReal.ofReal s) (volume.restrict K) := by
  set ν := Measure.map (graphPoint O 0 Ψ) (volume.restrict K) with hν
  set σ := areaMeasure (graphPoint O 0 Ψ '' K)
  have hle : ν ≤ σ := map_graphPoint_le_area O hK hΨ
  have hac : ν ≪ σ := hle.absolutelyContinuous
  have hgm : StronglyMeasurable fun ξ => g (horizontal O ξ) :=
    hg.comp_measurable (horizontal O).continuous.measurable
  have hlm : StronglyMeasurable (liftedData O Ψ K g) :=
    ((Measure.measurable_rnDeriv ν σ).ennreal_toReal.stronglyMeasurable).smul hgm
  have hs0 : 0 < s := by linarith
  have h0 : ENNReal.ofReal s ≠ 0 := by simpa using hs0
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ENNReal.ofReal_ne_top hlm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hs0.le]
  gcongr ?_ ^ (1 / s)
  have hmeas : Measurable fun ξ => ‖g (horizontal O ξ)‖ₑ ^ s := hgm.enorm.pow_const s
  calc ∫⁻ ξ, ‖liftedData O Ψ K g ξ‖ₑ ^ s ∂σ
      ≤ ∫⁻ ξ, ν.rnDeriv σ ξ * ‖g (horizontal O ξ)‖ₑ ^ s ∂σ := by
        refine lintegral_mono_ae ?_
        filter_upwards [Measure.rnDeriv_le_one_of_le hle] with ξ hξ
        have hξ1 : ν.rnDeriv σ ξ ≤ 1 := hξ
        have h1 : ‖liftedData O Ψ K g ξ‖ₑ = ν.rnDeriv σ ξ * ‖g (horizontal O ξ)‖ₑ := by
          rw [liftedData, enorm_smul, Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (hξ1.trans_lt ENNReal.one_lt_top).ne]
        rw [h1, ENNReal.mul_rpow_of_nonneg _ _ hs0.le]
        gcongr
        calc ν.rnDeriv σ ξ ^ s ≤ ν.rnDeriv σ ξ ^ (1 : ℝ) :=
              ENNReal.rpow_le_rpow_of_exponent_ge hξ1 hs
          _ = _ := ENNReal.rpow_one _
    _ = ∫⁻ ξ, ‖g (horizontal O ξ)‖ₑ ^ s ∂ν := lintegral_rnDeriv_mul hac hmeas.aemeasurable
    _ = ∫⁻ v, ‖g v‖ₑ ^ s ∂(volume.restrict K) := by
        rw [hν, lintegral_map' hmeas.aemeasurable
          ((graphPoint_continuousOn O hΨ).aemeasurable hK)]
        simp only [horizontal_graphPoint]

end frame

theorem chen_exponents {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 2 * ((d : ℝ) + 1) / d < s) :
    1 < s ∧ 2 * ((d + 1 : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) - 1) < s ∧
      (((d + 1 : ℕ) : ℝ) + 1) / (((d + 1 : ℕ) : ℝ) - 1) * (s / (s - 1)) < s := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_lt_iff₀ hd0] at hs
  have h1 : 1 < s := by nlinarith
  refine ⟨h1, ?_, ?_⟩
  · push_cast
    rw [add_sub_cancel_right, div_lt_iff₀ hd0]
    linarith
  · push_cast
    rw [add_sub_cancel_right, div_mul_div_comm, div_lt_iff₀ (by nlinarith)]
    nlinarith

/-- The open-range bound for the graph of a function with positive definite Hessian, over a compact
set and with parameter measure. -/
theorem graphBound_of_chen {d : ℕ} (hd : 1 ≤ d) (hChen : ChenOpenRange (d + 1))
    {Ψ : Space d → ℝ} {U K : Set (Space d)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (hpos : ∀ v ∈ U, ∀ w : Space d, w ≠ 0 → 0 < iteratedFDeriv ℝ 2 Ψ v ![w, w])
    {s : ℝ} (hs : 2 * ((d : ℝ) + 1) / d < s) : ∃ C : ℝ≥0, GraphBound Ψ K s C := by
  obtain ⟨O⟩ := exists_frame d
  obtain ⟨h1, h2, h3⟩ := chen_exponents hd hs
  have hpatch := isEllipticPatch_graph O hU hK hKU hΨ hpos
  obtain ⟨C, hC⟩ := hChen _ _ hpatch s s h1 h2 h3
  refine ⟨C, fun g hg => ?_⟩
  have hKm := hK.measurableSet
  have hΨK : ContinuousOn Ψ K := hΨ.continuousOn.mono hKU
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have : IsFiniteMeasure (areaMeasure (graphPoint O 0 Ψ '' K)) :=
    ⟨by simpa [areaMeasure] using area_graph_lt_top O hU hK hKU hΨ⟩
  obtain ⟨g₀, hg₀, hgg₀⟩ := hg.aestronglyMeasurable
  have hnorm : eLpNorm g₀ (ENNReal.ofReal s) (volume.restrict K)
      = eLpNorm g (ENNReal.ofReal s) (volume.restrict K) := (eLpNorm_congr_ae hgg₀).symm
  have hext : graphExtension Ψ K g = graphExtension Ψ K g₀ := by
    funext x
    refine integral_congr_ae ?_
    filter_upwards [hgg₀] with v hv
    rw [hv]
  have hle := eLpNorm_liftedData_le O hKm hΨK hg₀ h1.le
  rw [hnorm] at hle
  have hb := (hC _ (hle.trans_lt hg)).trans (mul_le_mul_right hle _)
  have hmeas : AEStronglyMeasurable
      (extension (graphPoint O 0 Ψ '' K) (liftedData O Ψ K g₀)) volume := by
    by_contra hne
    rw [eLpNorm_of_not_aestronglyMeasurable hne, top_le_iff] at hb
    exact (ENNReal.mul_lt_top ENNReal.coe_lt_top hg).ne hb
  have hmp : MeasurePreserving (fun x : Space d × ℝ => O.symm (WithLp.toLp 2 x)) volume volume :=
    O.symm.measurePreserving.comp (WithLp.volume_preserving_toLp (Space d) ℝ)
  have hfin := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal s) hmeas hmp
  have hcomp : extension (graphPoint O 0 Ψ '' K) (liftedData O Ψ K g₀) ∘
      (fun x : Space d × ℝ => O.symm (WithLp.toLp 2 x)) = graphExtension Ψ K g₀ :=
    funext fun x => extension_liftedData O hKm hΨK hg₀ x
  rw [hext, ← hcomp, hfin]
  exact hb

end ReverseSquareKnapp.Gluing
