-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Charts
public import ReverseSquareKnapp.Knapp.Necessary.Index

/-! # Extension from a patch in graph coordinates, and the index lemma -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

variable {d : ℕ}

/-! ### Coordinates in a frame -/

/-- The coordinates of a vector in the frame `O`. -/
noncomputable def frameCoord (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ))
    (x : Space (d + 1)) : Space d × ℝ :=
  WithLp.ofLp (O x)

/-- The vector with given coordinates in the frame `O`. -/
noncomputable def frameVec (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ))
    (y : Space d × ℝ) : Space (d + 1) :=
  O.symm (WithLp.toLp 2 y)

/-- The parameter of the graph point over which `ξ` lies. -/
noncomputable def chartProj (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ))
    (ξ₀ : Space (d + 1)) (ξ : Space (d + 1)) : Space d :=
  (frameCoord O (ξ - ξ₀)).1

variable (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ)) (ξ₀ : Space (d + 1))

@[simp] theorem frameCoord_frameVec (y : Space d × ℝ) : frameCoord O (frameVec O y) = y := by
  simp [frameCoord, frameVec]

theorem frameCoord_sub (x y : Space (d + 1)) :
    frameCoord O (x - y) = frameCoord O x - frameCoord O y := by
  simp [frameCoord]

theorem continuous_frameCoord : Continuous (frameCoord O) :=
  (WithLp.prod_continuous_ofLp 2 (Space d) ℝ).comp O.continuous

theorem measurePreserving_frameCoord : MeasurePreserving (frameCoord O) volume volume :=
  (WithLp.volume_preserving_ofLp (Space d) ℝ).comp O.measurePreserving

theorem continuous_chartProj : Continuous (chartProj O ξ₀) :=
  continuous_fst.comp ((continuous_frameCoord O).comp (continuous_id.sub continuous_const))

@[simp] theorem chartProj_graphPoint (ψ : Space d → ℝ) (v : Space d) :
    chartProj O ξ₀ (graphPoint O ξ₀ ψ v) = v := by
  simp [chartProj, graphPoint, frameCoord]

theorem graphPoint_injective (ψ : Space d → ℝ) : Function.Injective (graphPoint O ξ₀ ψ) :=
  Function.LeftInverse.injective (chartProj_graphPoint O ξ₀ ψ)

theorem inner_frame_graphPoint (ψ : Space d → ℝ) (x : Space (d + 1)) (v : Space d) :
    ⟪x, graphPoint O ξ₀ ψ v⟫ =
      ⟪x, ξ₀⟫ + (⟪(frameCoord O x).1, v⟫ + (frameCoord O x).2 * ψ v) := by
  rw [graphPoint, inner_add_right, ← LinearIsometryEquiv.inner_map_eq_flip, WithLp.prod_inner_apply]
  simp [frameCoord, mul_comm]

theorem continuousOn_graphPoint {ψ : Space d → ℝ} {D : Set (Space d)} (hψ : ContinuousOn ψ D) :
    ContinuousOn (graphPoint O ξ₀ ψ) D := by
  have h1 : ContinuousOn (fun v => (v, ψ v)) D := continuousOn_id.prodMk hψ
  have h2 : Continuous fun y : Space d × ℝ => ξ₀ + O.symm (WithLp.toLp 2 y) :=
    continuous_const.add (O.symm.continuous.comp (WithLp.prod_continuous_toLp 2 (Space d) ℝ))
  exact h2.comp_continuousOn h1

theorem measurableSet_graph_image {ψ : Space d → ℝ} {D : Set (Space d)} (hD : IsCompact D)
    (hψ : ContinuousOn ψ D) : MeasurableSet (graphPoint O ξ₀ ψ '' D) :=
  (hD.image_of_continuousOn (continuousOn_graphPoint O ξ₀ hψ)).measurableSet

/-! ### The weight that turns area into Lebesgue measure -/

/-- There is a measurable weight with values in `[0, 1]` such that area on the graph times the
weight is Lebesgue measure in the parameter. -/
theorem exists_area_weight {ψ : Space d → ℝ} {δ η : ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Metric.ball 0 δ)) (hη : 0 < η) (hηδ : η < δ) :
    ∃ k : Space d → ℝ, Measurable k ∧ (∀ v, 0 ≤ k v) ∧ (∀ v, k v ≤ 1) ∧
      ∀ F : Space d → ℂ, ContinuousOn F (Metric.closedBall 0 η) →
        ∫ ξ in graphPoint O ξ₀ ψ '' Metric.closedBall 0 η,
            F (chartProj O ξ₀ ξ) * (k (chartProj O ξ₀ ξ) : ℂ) ∂μHE[d] =
          ∫ v in Metric.closedBall 0 η, F v := by
  obtain ⟨L, hL⟩ := area_graph_bounds O ξ₀ hψ hη hηδ
  set D : Set (Space d) := Metric.closedBall 0 η with hD
  have hψD : ContinuousOn ψ D := hψ.continuousOn.mono (Metric.closedBall_subset_ball hηδ)
  have hDm : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
  have hDt : volume D < ⊤ := measure_closedBall_lt_top
  set m : Measure (Space (d + 1)) := μHE[d].restrict (graphPoint O ξ₀ ψ '' D) with hm
  have hΦ : Measurable (chartProj O ξ₀) := (continuous_chartProj O ξ₀).measurable
  set ν : Measure (Space d) := m.map (chartProj O ξ₀) with hν
  set lam : Measure (Space d) := volume.restrict D with hlam
  have hνA : ∀ A, MeasurableSet A → ν A = μHE[d] (graphPoint O ξ₀ ψ '' (A ∩ D)) := by
    intro A hA
    rw [hν, Measure.map_apply hΦ hA, hm, Measure.restrict_apply (hΦ hA)]
    congr 1
    ext ξ
    constructor
    · rintro ⟨h1, v, hv, rfl⟩
      rw [mem_preimage, chartProj_graphPoint] at h1
      exact ⟨v, ⟨h1, hv⟩, rfl⟩
    · rintro ⟨v, ⟨h1, hv⟩, rfl⟩
      exact ⟨by simpa using h1, v, hv, rfl⟩
  have h1 : lam ≤ ν := Measure.le_iff.2 fun A hA => by
    rw [hlam, Measure.restrict_apply hA, hνA A hA]
    exact (hL _ inter_subset_right).1
  have h2 : ν ≪ lam := Measure.AbsolutelyContinuous.mk fun A hA h0 => by
    rw [hlam, Measure.restrict_apply hA] at h0
    rw [hνA A hA]
    refine le_antisymm ((hL _ inter_subset_right).2.trans ?_) zero_le
    rw [h0, mul_zero]
  have hfin : IsFiniteMeasure ν := ⟨by
    rw [hνA _ MeasurableSet.univ]
    exact (hL _ inter_subset_right).2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      ((measure_mono inter_subset_right).trans_lt hDt))⟩
  have hlfin : IsFiniteMeasure lam := ⟨by rw [hlam, Measure.restrict_apply_univ]; exact hDt⟩
  have hk1 : lam.rnDeriv ν ≤ᵐ[ν] 1 := Measure.rnDeriv_le_one_of_le h1
  refine ⟨fun v => min (lam.rnDeriv ν v).toReal 1,
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.min measurable_const,
    fun v => le_min ENNReal.toReal_nonneg zero_le_one, fun v => min_le_right _ _, fun F hF => ?_⟩
  have hFν : AEStronglyMeasurable F ν := (hF.aestronglyMeasurable hDm).mono_ac h2
  have hkm : Measurable fun v => ((min (lam.rnDeriv ν v).toReal 1 : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp
      ((Measure.measurable_rnDeriv _ _).ennreal_toReal.min measurable_const)
  calc ∫ ξ, F (chartProj O ξ₀ ξ) * ((min (lam.rnDeriv ν (chartProj O ξ₀ ξ)).toReal 1 : ℝ) : ℂ) ∂m
      = ∫ v, F v * ((min (lam.rnDeriv ν v).toReal 1 : ℝ) : ℂ) ∂ν :=
        (integral_map hΦ.aemeasurable (hFν.mul hkm.aestronglyMeasurable)).symm
    _ = ∫ v, (lam.rnDeriv ν v).toReal • F v ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hk1] with v hv
        have h3 : (lam.rnDeriv ν v).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using hv)
        simp only [min_eq_left h3, Complex.real_smul, mul_comm]
    _ = ∫ v, F v ∂(ν.withDensity (lam.rnDeriv ν)) :=
        (integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
          (Measure.rnDeriv_lt_top _ _) F).symm
    _ = ∫ v, F v ∂lam := by
        rw [Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le h1)]

/-- The extension of a function given in chart coordinates, times the area weight. -/
theorem extension_chart {ψ : Space d → ℝ} {η : ℝ} (hψ : ContinuousOn ψ (Metric.closedBall 0 η))
    {S : Set (Space (d + 1))} (hS : graphPoint O ξ₀ ψ '' Metric.closedBall 0 η ⊆ S)
    {k : Space d → ℝ}
    (hk : ∀ F : Space d → ℂ, ContinuousOn F (Metric.closedBall 0 η) →
        ∫ ξ in graphPoint O ξ₀ ψ '' Metric.closedBall 0 η,
            F (chartProj O ξ₀ ξ) * (k (chartProj O ξ₀ ξ) : ℂ) ∂μHE[d] =
          ∫ v in Metric.closedBall 0 η, F v)
    {G : Space d → ℂ} (hG : ContinuousOn G (Metric.closedBall 0 η)) (x : Space (d + 1)) :
    extension S ((graphPoint O ξ₀ ψ '' Metric.closedBall 0 η).indicator
        fun ξ => G (chartProj O ξ₀ ξ) * (k (chartProj O ξ₀ ξ) : ℂ)) x =
      ∫ v in Metric.closedBall 0 η, cexp (I * (⟪x, graphPoint O ξ₀ ψ v⟫ : ℝ)) * G v := by
  have hΓ := continuousOn_graphPoint O ξ₀ hψ
  have hm := measurableSet_graph_image O ξ₀ (isCompact_closedBall 0 η) hψ
  rw [← hk _ (by fun_prop), extension, areaMeasure]
  change ∫ ξ in S, _ ∂μHE[d] = _
  have e : ∀ ξ, cexp (I * (⟪x, ξ⟫ : ℝ)) * (graphPoint O ξ₀ ψ '' Metric.closedBall 0 η).indicator
      (fun ξ => G (chartProj O ξ₀ ξ) * (k (chartProj O ξ₀ ξ) : ℂ)) ξ =
      (graphPoint O ξ₀ ψ '' Metric.closedBall 0 η).indicator (fun ξ => cexp (I * (⟪x, ξ⟫ : ℝ)) *
        (G (chartProj O ξ₀ ξ) * (k (chartProj O ξ₀ ξ) : ℂ))) ξ := fun ξ => by
    by_cases h : ξ ∈ graphPoint O ξ₀ ψ '' Metric.closedBall 0 η
    · simp only [indicator_of_mem h]
    · simp only [indicator_of_notMem h, mul_zero]
  simp_rw [e]
  rw [setIntegral_indicator hm, inter_eq_right.2 hS]
  refine setIntegral_congr_fun hm ?_
  rintro _ ⟨v, hv, rfl⟩
  simp only [chartProj_graphPoint, mul_assoc]

/-! ### The index lemma -/

/-- If `c J^{1/w} ≤ C J^{1/u}` for all `J ≥ 1`, then `u ≤ w`. -/
theorem index_le_of_growth {u w : ℝ≥0∞} (hu : 1 ≤ u) (hw : 1 ≤ w) {c : ℝ≥0} (hc : 0 < c) (C : ℝ≥0)
    (h : ∀ J : ℕ, 1 ≤ J → (c : ℝ≥0∞) * (J : ℝ≥0∞) ^ (if w = ⊤ then 0 else 1 / w.toReal) ≤
      C * (J : ℝ≥0∞) ^ (if u = ⊤ then 0 else 1 / u.toReal)) : u ≤ w := by
  have hexp : ∀ v : ℝ≥0∞, (if v = ⊤ then (0 : ℝ) else 1 / v.toReal) = lorentzInvExp v := fun v => by
    unfold lorentzInvExp; split_ifs <;> simp
  refine index_le_of_forall_rpow_le u w hu hw (C + 1) 1 c (by positivity)
    one_pos (by exact_mod_cast hc) fun J hJ => ?_
  have hJ0 : (J : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : J ≠ 0)
  have h1 := h J hJ
  rw [hexp, hexp, ← ENNReal.coe_natCast, ← ENNReal.coe_rpow_of_ne_zero hJ0,
    ← ENNReal.coe_rpow_of_ne_zero hJ0] at h1
  have h2 : c * (J : ℝ≥0) ^ lorentzInvExp w ≤ C * (J : ℝ≥0) ^ lorentzInvExp u := by
    exact_mod_cast h1
  have h3 : (c : ℝ) * (J : ℝ) ^ lorentzInvExp w ≤ C * (J : ℝ) ^ lorentzInvExp u := by
    exact_mod_cast h2
  have h4 : 0 ≤ (J : ℝ) ^ lorentzInvExp u := by positivity
  linarith

end ReverseSquareKnapp
