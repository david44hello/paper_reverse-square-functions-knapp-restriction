-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.HausdorffYoung
public import ReverseSquareKnapp.Knapp.Curve.Line

/-! # The restricted bound for plane curves -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-- The identification of the line with one-dimensional Euclidean space. -/
noncomputable def lineIso : ℝ ≃ₗᵢ[ℝ] Space 1 := (OrthonormalBasis.singleton (Fin 1) ℝ).repr

/-- In one variable, a convex phase has a strongly increasing derivative on compact subintervals. -/
theorem IsConvexPhase.exists_line {ψ : Space 1 → ℝ} {δ : ℝ} (hψ : IsConvexPhase ψ δ) {η : ℝ}
    (hη : 0 < η) (hηδ : η < δ) :
    ∃ (φ : ℝ → ℝ) (c : ℝ), 0 < c ∧ Measurable φ ∧ (∀ s ∈ Icc (-η) η, φ s = ψ (lineIso s)) ∧
      (∀ s ∈ Icc (-η) η, DifferentiableAt ℝ φ s) ∧
      ∀ v ∈ Icc (-η) η, ∀ w ∈ Icc (-η) η, v ≤ w → c * (w - v) ≤ deriv φ w - deriv φ v := by
  set U : Set (Space 1) := Metric.ball 0 δ with hU
  have hUo : IsOpen U := Metric.isOpen_ball
  set e : Space 1 := lineIso 1 with he
  have hLd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => lineIso s) e s := fun s =>
    (lineIso.toContinuousLinearEquiv : ℝ →L[ℝ] Space 1).hasDerivAt
  have hmem : ∀ s : ℝ, lineIso s ∈ U ↔ s ∈ Ioo (-δ) δ := fun s => by
    rw [hU, mem_ball_zero_iff, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_lt, mem_Ioo]
  have hsub : Icc (-η) η ⊆ Ioo (-δ) δ := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ ψ) U := hψ.smooth.fderiv_of_isOpen hUo (by simp)
  have h2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ ψ)) U := h1.fderiv_of_isOpen hUo (by simp)
  -- first and second derivatives along the line
  set d : ℝ → ℝ := fun s => fderiv ℝ ψ (lineIso s) e with hd
  set κ : ℝ → ℝ := fun s => fderiv ℝ (fderiv ℝ ψ) (lineIso s) e e with hκ
  have hφ0 : ∀ s ∈ Ioo (-δ) δ, HasDerivAt (fun s => ψ (lineIso s)) (d s) s := fun s hs => by
    have hdiff : DifferentiableAt ℝ ψ (lineIso s) :=
      (hψ.smooth.contDiffAt (hUo.mem_nhds ((hmem s).2 hs))).differentiableAt (by simp)
    exact hdiff.hasFDerivAt.comp_hasDerivAt s (hLd s)
  have hd1 : ∀ s ∈ Ioo (-δ) δ, HasDerivAt d (κ s) s := fun s hs => by
    have hdiff : DifferentiableAt ℝ (fderiv ℝ ψ) (lineIso s) :=
      (h1.contDiffAt (hUo.mem_nhds ((hmem s).2 hs))).differentiableAt (by simp)
    have h := hdiff.hasFDerivAt.comp_hasDerivAt s (hLd s)
    exact (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt s h
  have hκc : ContinuousOn κ (Icc (-η) η) := by
    have hc : ContinuousOn (fun s : ℝ => fderiv ℝ (fderiv ℝ ψ) (lineIso s)) (Icc (-η) η) :=
      h2.continuousOn.comp lineIso.continuous.continuousOn fun s hs => (hmem s).2 (hsub hs)
    exact (hc.clm_apply continuousOn_const).clm_apply continuousOn_const
  have he0 : e ≠ 0 := by
    rw [he, Ne, LinearIsometryEquiv.map_eq_zero_iff]; exact one_ne_zero
  have hκpos : ∀ s ∈ Icc (-η) η, 0 < κ s := fun s hs => by
    have := hψ.hessian (lineIso s) ((hmem s).2 (hsub hs)) e he0
    rw [iteratedFDeriv_two_apply] at this
    simpa using this
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by linarith : -η ≤ η)) hκc
  set φ : ℝ → ℝ := (Ioo (-δ) δ).indicator fun s => ψ (lineIso s) with hφ
  have hφe : ∀ s ∈ Ioo (-δ) δ, φ =ᶠ[𝓝 s] fun s => ψ (lineIso s) := fun s hs => by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    exact indicator_of_mem hr _
  have hφ' : ∀ s ∈ Ioo (-δ) δ, HasDerivAt φ (d s) s := fun s hs =>
    (hφ0 s hs).congr_of_eventuallyEq (hφe s hs)
  refine ⟨φ, κ s₀, hκpos s₀ hs₀, ?_, fun s hs => indicator_of_mem (hsub hs) _,
    fun s hs => (hφ' s (hsub hs)).differentiableAt, fun v hv w hw hvw => ?_⟩
  · have hcont : ContinuousOn (fun s => ψ (lineIso s)) (Ioo (-δ) δ) := fun s hs =>
      (hφ0 s hs).continuousAt.continuousWithinAt
    have h := hcont.measurable_piecewise (g := 0) continuous_zero.continuousOn measurableSet_Ioo
    rwa [piecewise_eq_indicator] at h
  · rw [(hφ' v (hsub hv)).deriv, (hφ' w (hsub hw)).deriv]
    refine (convex_Icc (-η) η).mul_sub_le_image_sub_of_le_deriv
      (fun s hs => (hd1 s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => (hd1 s (hsub (interior_subset hs))).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_) v hv w hw hvw
    rw [(hd1 s (hsub (interior_subset hs))).deriv]
    exact hmin (interior_subset hs)

/-- For `d = 1` the restricted bound holds on the whole scaling line `q > 4`, with no outside
input: square the extension, change variables and apply the Hausdorff-Young inequality. -/
theorem graphRestricted_one {q a : ℝ} (hq : 4 < q) (hqa : 1 / a = 1 - 3 / q) :
    GraphRestricted 1 q a := by
  intro ψ δ hψ
  have hδ := hψ.pos
  have hη : 0 < δ / 2 := by linarith
  refine ⟨δ / 2, hη, by linarith, ?_⟩
  set η : ℝ := δ / 2 with hηdef
  obtain ⟨φ, c, hc, hφm, hφψ, hφ, hmono⟩ := hψ.exists_line hη (by linarith)
  obtain ⟨C, hC⟩ := lineExtension_restricted hq hc hφm hφ hmono
  refine ⟨C, fun A g hA hAη hg hgA => ?_⟩
  have hL : MeasurePreserving (fun s : ℝ => lineIso s) := lineIso.measurePreserving
  have hLe : MeasurableEmbedding (fun s : ℝ => lineIso s) :=
    lineIso.toHomeomorph.measurableEmbedding
  have hmem : ∀ s : ℝ, lineIso s ∈ Metric.closedBall (0 : Space 1) η ↔ s ∈ Icc (-η) η :=
    fun s => by
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_le, mem_Icc]
  have hg0 : ∀ v, v ∉ Metric.closedBall (0 : Space 1) η → g v = 0 := fun v hv => by
    have := hgA v
    rw [indicator_of_notMem fun h => hv (hAη h)] at this
    exact norm_le_zero_iff.1 this
  have hbound := hC ((fun s : ℝ => lineIso s) ⁻¹' A) (fun s => g (lineIso s)) (hL.measurable hA)
    (fun s hs => (hmem s).1 (hAη hs)) (hg.comp hL.measurable) (fun s => hgA (lineIso s))
  rw [hL.measure_preimage hA.nullMeasurableSet, ← hqa] at hbound
  have hP : MeasurePreserving (Prod.map (fun x : Space 1 => lineIso.symm x) (id : ℝ → ℝ))
      (volume : Measure (Space 1 × ℝ)) (volume : Measure (ℝ × ℝ)) :=
    lineIso.symm.measurePreserving.prod (MeasurePreserving.id volume)
  have hE : graphExtension ψ (Metric.closedBall 0 η) g =
      lineExtension φ (fun s => g (lineIso s)) ∘
        Prod.map (fun x : Space 1 => lineIso.symm x) (id : ℝ → ℝ) := by
    funext z
    simp only [graphExtension, lineExtension, Function.comp_apply, Prod.map_fst, Prod.map_snd, id]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun v hv => by rw [hg0 v hv, mul_zero]), ← hL.integral_comp hLe]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Icc (-η) η
    · simp only
      have hin : ⟪z.1, lineIso s⟫ = lineIso.symm z.1 * s := by
        rw [← lineIso.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
        simp [mul_comm]
      rw [hin, hφψ s hs]
    · simp only
      rw [hg0 _ fun h => hs ((hmem s).1 h), mul_zero, mul_zero]
  have hm : AEStronglyMeasurable (lineExtension φ fun s => g (lineIso s)) volume :=
    aestronglyMeasurable_lineExtension hφm (hg.comp hL.measurable)
  rw [hE, eLpNorm_comp_measurePreserving hm hP]
  exact hbound

end ReverseSquareKnapp
