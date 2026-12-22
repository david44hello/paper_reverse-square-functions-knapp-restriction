-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Gluing.GluedPhase
public import ReverseSquareKnapp.Knapp.Gluing.GraphInput

/-! # Uniform diagonal bounds at small scales -/

@[expose] public section

namespace ReverseSquareKnapp.Gluing

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

variable {d : ℕ}

/-- If no bound were uniform near `z₀`, there would be a sequence of rescaled phases with rapidly
growing constants and rapidly decreasing distance to the quadratic form. -/
theorem exists_bad_sequence {χ ψ : Space d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ)
    {z₀ : Space d} {ϱ s η : ℝ} (hϱ : 0 < ϱ) (hη : 0 < η)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 (2 * ϱ))
    (hbad : ∀ (C : ℝ≥0) (δ : ℝ), 0 < δ → ∃ z r, dist z z₀ < δ ∧ 0 < r ∧ r < δ ∧
      ¬ GraphBound (rescaledPhase ψ z r) (Metric.closedBall 0 ϱ) s C) (k : ℕ) :
    ∃ (z : Space d) (r : ℝ),
      (∀ m ≤ k + 2, ∀ v, ‖iteratedFDeriv ℝ m (cutError χ ψ z₀ z r) v‖ ≤ glueTol η k) ∧
      ¬ GraphBound (rescaledPhase ψ z r) (Metric.closedBall 0 ϱ) s ((2 ^ k) ^ d * k) := by
  have h1 : ∀ᶠ p : Space d × ℝ in 𝓝 (z₀, 0), ∀ m ∈ Finset.range (k + 3), 0 < p.2 → ∀ v,
      ‖iteratedFDeriv ℝ m (cutError χ ψ z₀ p.1 p.2) v‖ ≤ glueTol η k := by
    rw [eventually_all_finset]
    exact fun m _ => eventually_cutError_small hχ hψ z₀ (by positivity) hsupp m (glueTol_pos hη k)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨z, r, hz, hr0, hrδ, hno⟩ := hbad ((2 ^ k) ^ d * k) δ hδ
  refine ⟨z, r, fun m hm => ?_, hno⟩
  refine hball (y := (z, r)) ?_ m (Finset.mem_range.2 (by omega)) hr0
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨hz, by simpa [abs_of_pos hr0] using hrδ⟩

/-- Near a point with positive definite Hessian the rescaled phases satisfy a uniform bound at small
scales. -/
theorem small_scale_bound (hd : 1 ≤ d) (hChen : ChenOpenRange (d + 1)) {ψ : Space d → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {z₀ : Space d} (hpos : ∀ w, w ≠ 0 → 0 < hessian ψ z₀ w w) {ϱ : ℝ}
    (hϱ : 0 < ϱ) {s : ℝ} (hs : 2 * ((d : ℝ) + 1) / d < s) :
    ∃ (C : ℝ≥0) (δ : ℝ), 0 < δ ∧ ∀ z r, dist z z₀ < δ → 0 < r → r < δ →
      GraphBound (rescaledPhase ψ z r) (Metric.closedBall 0 ϱ) s C := by
  by_contra hcon
  have hbad : ∀ (C : ℝ≥0) (δ : ℝ), 0 < δ → ∃ z r, dist z z₀ < δ ∧ 0 < r ∧ r < δ ∧
      ¬ GraphBound (rescaledPhase ψ z r) (Metric.closedBall 0 ϱ) s C := by
    intro C δ hδ
    by_contra h
    refine hcon ⟨C, δ, hδ, fun z r hz hr hrδ => ?_⟩
    by_contra hno
    exact h ⟨z, r, hz, hr, hrδ, hno⟩
  obtain ⟨c, hc, hcoer⟩ := exists_coercive hpos
  let χ : ContDiffBump (0 : Space d) := ⟨ϱ, 2 * ϱ, hϱ, by linarith⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  choose z r hsmall hno using fun k => exists_bad_sequence hχ hψ hϱ (half_pos hc)
    (z₀ := z₀) (s := s) (χ.tsupport_eq.subset) hbad k
  set e : Space d := EuclideanSpace.single ⟨0, by omega⟩ 1 with he
  have he1 : ‖e‖ = 1 := by simp [he]
  set F : ℕ → Space d → ℝ := fun k => cutError χ ψ z₀ (z k) (r k)
  have hF : ∀ k, ContDiff ℝ ∞ (F k) := fun k => contDiff_cutError hχ hψ z₀ (z k) (r k)
  set Ψ := gluedPhase ψ z₀ F (8 * ϱ) e
  have hΨ : ContDiff ℝ ∞ Ψ :=
    (contDiff_halfHessian ψ z₀).add (contDiff_glueSum hF (half_pos hc) hsmall _ _)
  obtain ⟨C, hC⟩ := graphBound_of_chen hd hChen isOpen_univ
    (isCompact_closedBall (0 : Space d) (9 * ϱ)) (subset_univ _) hΨ.contDiffOn
    (fun v _ w hw => gluedPhase_hessian_pos hψ hF hc hcoer hsmall _ e v w hw) hs
  obtain ⟨k, hk⟩ := exists_nat_ge C
  refine hno k ?_
  have hρ : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have hρ1 : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1 := hC.rescale (Φ := rescaledPhase ψ (z k) (r k)) (D := Metric.closedBall 0 ϱ)
    measurableSet_closedBall measurableSet_closedBall (p := gluePoint (8 * ϱ) e k) hρ hρ1
    (c := halfHessian ψ z₀ (gluePoint (8 * ϱ) e k))
    ((1 / 2 : ℝ) ^ k • hessian ψ z₀ (gluePoint (8 * ϱ) e k))
    (fun v hv => by
      rw [mem_closedBall_zero_iff] at hv ⊢
      have h2 : ‖gluePoint (8 * ϱ) e k‖ ≤ 8 * ϱ := by
        rw [gluePoint, norm_smul, he1, mul_one, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) hρ1
      have h3 : ‖(1 / 2 : ℝ) ^ k • v‖ ≤ ϱ := by
        rw [norm_smul, Real.norm_of_nonneg hρ.le]
        exact (mul_le_of_le_one_left (norm_nonneg v) hρ1).trans hv
      exact (norm_add_le _ _).trans (by linarith))
    (fun v hv => gluedPhase_copy hψ z₀ z r hϱ
      (fun u hu => χ.one_of_mem_closedBall (by simpa using hu))
      (fun u hu => χ.zero_of_le_dist (by simpa using hu)) he1 k (by simpa using hv))
  refine h1.mono ?_
  have h4 : ((((1 / 2 : ℝ) ^ k)⁻¹) ^ d).toNNReal = (2 ^ k) ^ d := by
    rw [← inv_pow, one_div, inv_inv]
    ext
    rw [Real.coe_toNNReal _ (by positivity)]
    push_cast
    rfl
  rw [h4]
  gcongr

/-! ### Reduction to globally smooth phases -/

theorem exists_global_phase {ψ : Space d → ℝ} {Ω : Set (Space d)} (hΩ : IsOpen Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) {z₀ : Space d} (hz₀ : z₀ ∈ Ω) :
    ∃ (ψ' : Space d → ℝ) (ε : ℝ), ContDiff ℝ ∞ ψ' ∧ 0 < ε ∧ ∀ v ∈ Metric.ball z₀ ε, ψ' v = ψ v := by
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hz₀)
  let χ : ContDiffBump z₀ := ⟨ε / 2, ε, by positivity, by linarith⟩
  refine ⟨fun v => χ v * ψ v, ε / 2, ?_, by positivity, fun v hv => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : v ∈ Ω
    · exact χ.contDiffAt.mul (hψ.contDiffAt (hΩ.mem_nhds hv))
    · have hv' : v ∉ tsupport χ := fun h => hv (hball (χ.tsupport_eq ▸ h))
      have h1 : (fun v => χ v * ψ v) =ᶠ[𝓝 v] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hv'] with u hu
        rw [image_eq_zero_of_notMem_tsupport hu, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h1
  · beta_reduce
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hv), one_mul]

theorem rescaledPhase_congr {ψ ψ' : Space d → ℝ} {z₀ z : Space d} {ε r : ℝ}
    (h : ∀ v ∈ Metric.ball z₀ ε, ψ' v = ψ v) (hz : z ∈ Metric.ball z₀ ε) {v : Space d}
    (hv : z + r • v ∈ Metric.ball z₀ ε) : rescaledPhase ψ' z r v = rescaledPhase ψ z r v := by
  have h1 : ψ' =ᶠ[𝓝 z] ψ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu using h u hu
  rw [rescaledPhase, rescaledPhase, h _ hv, h _ hz, h1.fderiv_eq]

theorem local_small_scale (hd : 1 ≤ d) (hChen : ChenOpenRange (d + 1)) {ψ : Space d → ℝ}
    {Ω : Set (Space d)} (hΩ : IsOpen Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω) {z₀ : Space d} (hz₀ : z₀ ∈ Ω)
    (hpos : ∀ w : Space d, w ≠ 0 → 0 < iteratedFDeriv ℝ 2 ψ z₀ ![w, w]) {ϱ : ℝ} (hϱ : 0 < ϱ)
    {s : ℝ} (hs : 2 * ((d : ℝ) + 1) / d < s) :
    ∃ (C : ℝ≥0) (δ : ℝ), 0 < δ ∧ ∀ z r, dist z z₀ < δ → 0 < r → r < δ →
      GraphBound (rescaledPhase ψ z r) (Metric.closedBall 0 ϱ) s C := by
  obtain ⟨ψ', ε, hψ', hε, heq⟩ := exists_global_phase hΩ hψ hz₀
  have hev : ψ' =ᶠ[𝓝 z₀] ψ := by
    filter_upwards [Metric.ball_mem_nhds z₀ hε] with u hu using heq u hu
  have hpos' : ∀ w, w ≠ 0 → 0 < hessian ψ' z₀ w w := by
    intro w hw
    have h1 := hpos w hw
    rw [iteratedFDeriv_two_apply] at h1
    rw [hessian, hev.fderiv.fderiv_eq]
    exact h1
  obtain ⟨C, δ, hδ, hC⟩ := small_scale_bound hd hChen hψ' hpos' hϱ hs
  refine ⟨C, min δ (min (ε / 2) (ε / (2 * ϱ))), by positivity, fun z r hz hr hrδ => ?_⟩
  simp only [lt_min_iff] at hz hrδ
  refine (hC z r hz.1 hr hrδ.1).congr measurableSet_closedBall fun v hv => ?_
  refine rescaledPhase_congr heq (by rw [Metric.mem_ball]; linarith) ?_
  rw [mem_closedBall_zero_iff] at hv
  rw [Metric.mem_ball, dist_eq_norm, add_sub_right_comm]
  have h2 : ‖z - z₀‖ < ε / 2 := by rw [← dist_eq_norm]; exact hz.2.1
  have h3 : ‖r • v‖ ≤ ε / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    calc r * ‖v‖ ≤ ε / (2 * ϱ) * ϱ := by
          gcongr
          exact hrδ.2.2.le
      _ = ε / 2 := by field_simp
  exact (norm_add_le _ _).trans_lt (by linarith)

end ReverseSquareKnapp.Gluing
