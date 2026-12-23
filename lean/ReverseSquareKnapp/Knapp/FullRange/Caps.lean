-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Necessary

/-! # One cap as a test function: the scaling condition is necessary -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

variable {d : ℕ}

/-- A density `b` with values in `[0, 1]` on the parameter ball gives a bounded function on the patch
whose extension has the absolute value of the extension of `b` from the graph. -/
theorem exists_input_of_chart (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ)) (ξ₀ : Space (d + 1))
    {ψ : Space d → ℝ} {δ η : ℝ} (hψ : ContDiffOn ℝ ∞ ψ (Metric.ball 0 δ)) (hη : 0 < η)
    (hηδ : η < δ) {S : Set (Space (d + 1))}
    (hS : graphPoint O ξ₀ ψ '' Metric.closedBall 0 η ⊆ S) {b : Space d → ℝ} (hb : Continuous b)
    (hb0 : ∀ v, 0 ≤ b v) (hb1 : ∀ v, b v ≤ 1) {B : Set (Space d)}
    (hbB : ∀ v, v ∉ B → b v = 0) :
    ∃ g : Space (d + 1) → ℂ, Measurable g ∧
      (∀ ξ, ‖g ξ‖ ≤ (graphPoint O ξ₀ ψ '' B).indicator (fun _ => (1 : ℝ)) ξ) ∧
      ∀ x, ‖extension S g x‖ =
        ‖graphExtension ψ (Metric.closedBall 0 η) (fun v => (b v : ℂ)) (frameCoord O x)‖ := by
  have hψD : ContinuousOn ψ (Metric.closedBall 0 η) :=
    hψ.continuousOn.mono (Metric.closedBall_subset_ball hηδ)
  obtain ⟨k, hkm, hk0, hk1, hk⟩ := exists_area_weight O ξ₀ hψ hη hηδ
  have hG : ContinuousOn (fun v => (b v : ℂ)) (Metric.closedBall 0 η) := by fun_prop
  refine ⟨_, measurable_chart_fun O ξ₀ hψD hG hkm, fun ξ => ?_, fun x => ?_⟩
  · by_cases h1 : ξ ∈ graphPoint O ξ₀ ψ '' Metric.closedBall 0 η
    · obtain ⟨v, hv, rfl⟩ := h1
      rw [indicator_of_mem (mem_image_of_mem _ hv), chartProj_graphPoint]
      by_cases h2 : v ∈ B
      · rw [indicator_of_mem (mem_image_of_mem _ h2), norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (hb0 v), Real.norm_of_nonneg (hk0 v)]
        exact (mul_le_mul (hb1 v) (hk1 v) (hk0 v) zero_le_one).trans_eq (one_mul 1)
      · rw [hbB v h2]
        simpa using indicator_nonneg (fun _ _ => zero_le_one) _
    · rw [indicator_of_notMem h1, norm_zero]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  · rw [extension_chart O ξ₀ hψD hS hk hG x, graphExtension]
    have h1 : ∀ v, cexp (I * (⟪x, graphPoint O ξ₀ ψ v⟫ : ℝ)) * (b v : ℂ) =
        cexp (I * (⟪x, ξ₀⟫ : ℝ)) * (cexp (I * (⟪(frameCoord O x).1, v⟫ +
          (frameCoord O x).2 * ψ v : ℝ)) * (b v : ℂ)) := fun v => by
      rw [inner_frame_graphPoint, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [h1]
    rw [integral_const_mul, norm_mul, norm_exp_I_mul, one_mul]

/-- The `L^a` norm of a function bounded by one on the graph over a set. -/
theorem eLpNorm_input_le (O : Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ)) (ξ₀ : Space (d + 1))
    {ψ : Space d → ℝ} {η : ℝ} {S : Set (Space (d + 1))} {L : ℝ≥0}
    (hL : ∀ A : Set (Space d), A ⊆ Metric.closedBall 0 η →
      volume A ≤ μHE[d] (graphPoint O ξ₀ ψ '' A) ∧ μHE[d] (graphPoint O ξ₀ ψ '' A) ≤ L * volume A)
    {B : Set (Space d)} (hB : B ⊆ Metric.closedBall 0 η)
    (hBm : MeasurableSet (graphPoint O ξ₀ ψ '' B)) {g : Space (d + 1) → ℂ} (hg : Measurable g)
    (hgB : ∀ ξ, ‖g ξ‖ ≤ (graphPoint O ξ₀ ψ '' B).indicator (fun _ => (1 : ℝ)) ξ) (a : ℝ≥0∞) :
    eLpNorm g a (areaMeasure S) ≤ (L * volume B) ^ (1 / a.toReal) := by
  refine (eLpNorm_mono_real hg.aestronglyMeasurable hgB).trans 
    ((eLpNorm_indicator_const_le (c := (1 : ℝ)) a hBm.nullMeasurableSet).trans ?_)
  rw [enorm_one, one_mul]
  gcongr
  exact (Measure.restrict_apply_le _ _).trans (hL B hB).2

/-- A power bound for all small radii compares the exponents. -/
theorem exponent_le_of_bound {c C s s' η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (h : ∀ r, 0 < r → r ≤ η → c * r ^ s ≤ C * r ^ s') : s' ≤ s := by
  by_contra hcon
  have hpos : 0 < s' - s := by linarith [not_le.1 hcon]
  have h1 : Tendsto (fun r : ℝ => C * r ^ (s' - s)) (𝓝[>] 0) (𝓝 (C * 0)) := by
    have h2 : Tendsto (fun r : ℝ => r ^ (s' - s)) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (s' - s) (Or.inr hpos.le)).tendsto
      rw [Real.zero_rpow hpos.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact h2.const_mul C
  rw [mul_zero] at h1
  refine absurd (ge_of_tendsto h1 (b := c) ?_) (not_le.2 hc)
  filter_upwards [Ioc_mem_nhdsGT hη] with r hr
  have h3 := h r hr.1 hr.2
  have h4 : 0 < r ^ s := Real.rpow_pos_of_pos hr.1 _
  rw [Real.rpow_sub hr.1, ← mul_div_assoc, le_div_iff₀ h4]
  exact h3

/-- If the extension operator of a patch with nonempty relative interior is bounded from `L^a` to
`L^q` with `q < ∞`, then `(d+2)/q ≤ d (1 - 1/a)`. Here `1/a` stands for `0` if `a = ∞`. -/
theorem scaling_of_bound {M S : Set (Space (d + 1))} (hS : IsEllipticPatch M S)
    (hint : HasRelativeInterior M S) {a : ℝ≥0∞} {q : ℝ} (hq : 1 ≤ q) (C : ℝ≥0)
    (hbound : ∀ g : Space (d + 1) → ℂ, Measurable g → (∃ B : ℝ, ∀ ξ, ‖g ξ‖ ≤ B) →
      eLpNorm (extension S g) (ENNReal.ofReal q) volume ≤ C * eLpNorm g a (areaMeasure S)) :
    ((d : ℝ) + 2) / q ≤ d * (1 - 1 / a.toReal) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨O, ξ₀, ψ, δ, η, hψ, hη, hηδ, hΓS⟩ := exists_chart_in_patch hS hint
  obtain ⟨L, hL⟩ := area_graph_bounds O ξ₀ hψ.smooth hη hηδ
  obtain ⟨c, hc, hlow⟩ := exists_box_lower_bound hψ.smooth hηδ
  set vd : ℝ := volume.real (Metric.ball (0 : Space d) 1) with hvd
  have hvd0 : 0 < vd := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne'
    measure_ball_lt_top.ne
  set c₂ : ℝ := vd / 2 ^ (d + 1) with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  set A : ℝ := 2 * c ^ (d + 1) * vd with hA
  have hA0 : 0 < A := by positivity
  set α : ℝ := 1 / a.toReal with hα
  have hα0 : 0 ≤ α := by positivity
  have key : ∀ r, 0 < r → r ≤ η → c₂ ^ q * A * r ^ (d * q - (d + 2)) ≤
      (C * (L * vd) ^ α) ^ q * r ^ (d * α * q) := fun r hr hrη => by
    obtain ⟨b, hbs, hb0, hb1, hbone, hbout, -⟩ := exists_cap_bump (0 : Space d) hr
    have hsub : Metric.closedBall (0 : Space d) r ⊆ Metric.closedBall 0 η :=
      Metric.closedBall_subset_closedBall hrη
    obtain ⟨g, hgm, hgB, hgE⟩ := exists_input_of_chart O ξ₀ hψ.smooth hη hηδ hΓS hbs.continuous
      hb0 hb1 hbout
    have hg1 : ∃ B : ℝ, ∀ ξ, ‖g ξ‖ ≤ B := ⟨1, fun ξ => (hgB ξ).trans
      (indicator_le_self' (fun _ _ => zero_le_one) _)⟩
    have h1 := hbound g hgm hg1
    have h2 := eLpNorm_input_le (S := S) O ξ₀ hL hsub (measurableSet_graph_image O ξ₀
      (isCompact_closedBall _ _) (hψ.smooth.continuousOn.mono
        (hsub.trans (Metric.closedBall_subset_ball hηδ)))) hgm hgB a
    have h3 : (L : ℝ≥0∞) * volume (Metric.closedBall (0 : Space d) r) =
        ENNReal.ofReal (L * vd * r ^ d) := by
      rw [Measure.addHaar_closedBall _ _ hr.le, finrank_euclideanSpace_fin,
        ← ofReal_measureReal (measure_ball_lt_top).ne, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    rw [h3, ENNReal.ofReal_rpow_of_nonneg (by positivity) hα0] at h2
    have h4 : eLpNorm (extension S g) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (C * (L * vd * r ^ d) ^ α) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
      exact h1.trans (by gcongr)
    have hqE : ENNReal.ofReal q ≠ 0 := by simpa using hq0
    have h5 := mul_meas_ge_le_pow_eLpNorm' volume hqE ENNReal.ofReal_ne_top
      (f := extension S g) (ENNReal.ofReal (c₂ * r ^ d))
    rw [ENNReal.toReal_ofReal hq0.le] at h5
    have h6 : volume (frameCoord O ⁻¹' knappBox (gradient ψ 0) c r) ≤
        volume {x | ENNReal.ofReal (c₂ * r ^ d) ≤ ‖extension S g x‖ₑ} := by
      refine measure_mono fun x hx => ?_
      rw [mem_ofPred_eq, ← ofReal_norm, hgE x]
      exact ENNReal.ofReal_le_ofReal (hlow 0 r b hr hsub hbs.continuous hb0 hbone hbout _ hx)
    rw [(measurePreserving_frameCoord O).measure_preimage
      (isClosed_knappBox _ _ _).measurableSet.nullMeasurableSet, volume_knappBox _ hc hr] at h6
    have h7 : ENNReal.ofReal (c₂ * r ^ d) ^ q * ENNReal.ofReal (A * r ^ (-((d : ℝ) + 2))) ≤
        ENNReal.ofReal (C * (L * vd * r ^ d) ^ α) ^ q := by
      refine le_trans ?_ (h5.trans (ENNReal.rpow_le_rpow h4 hq0.le))
      gcongr
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h7
    have e1 : (c₂ * r ^ d) ^ q * (A * r ^ (-((d : ℝ) + 2))) =
        c₂ ^ q * A * r ^ (d * q - (d + 2)) := by
      rw [Real.mul_rpow hc₂0.le (by positivity), ← Real.rpow_natCast r d, ← Real.rpow_mul hr.le,
        sub_eq_add_neg, Real.rpow_add hr]
      ring
    have e2 : (C * (L * vd * r ^ d) ^ α) ^ q = (C * (L * vd) ^ α) ^ q * r ^ (d * α * q) := by
      have e0 : (L * vd * r ^ d) ^ α = (L * vd) ^ α * r ^ ((d : ℝ) * α) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast r d,
          ← Real.rpow_mul hr.le]
      rw [e0, ← mul_assoc, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hr.le]
    rwa [e1, e2] at h7
  have h8 := exponent_le_of_bound (by positivity : 0 < c₂ ^ q * A) hη key
  rw [div_le_iff₀ hq0]
  nlinarith

end ReverseSquareKnapp
