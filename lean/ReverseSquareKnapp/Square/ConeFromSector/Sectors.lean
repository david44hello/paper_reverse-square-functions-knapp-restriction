-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.ConeFromSector.Chart

/-! # Sectors of a cone in a homogeneous graph chart -/

@[expose] public section

namespace ReverseSquareKnapp

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

/-! ### Elementary inequalities -/

theorem norm_direction_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖b‖⁻¹ * ‖a - b‖ := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  have h1 : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖b‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • a := by
    rw [smul_sub, sub_smul]
    abel
  have h2 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • a‖ = ‖b‖⁻¹ * |‖b‖ - ‖a‖| := by
    have h3 : ‖a‖⁻¹ - ‖b‖⁻¹ = ‖a‖⁻¹ * ‖b‖⁻¹ * (‖b‖ - ‖a‖) := by
      field_simp
    rw [norm_smul, h3, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    field_simp
  have h4 : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
    rw [norm_sub_rev]
    exact abs_norm_sub_norm_le b a
  rw [h1]
  calc _ ≤ ‖‖b‖⁻¹ • (a - b)‖ + ‖(‖a‖⁻¹ - ‖b‖⁻¹) • a‖ := norm_add_le _ _
    _ ≤ ‖b‖⁻¹ * ‖a - b‖ + ‖b‖⁻¹ * ‖a - b‖ := by
        rw [h2, norm_smul, norm_inv, norm_norm]
        gcongr
    _ = _ := by ring

theorem norm_withLp_le {n : ℕ} (x : WithLp 2 (Space n × ℝ)) : ‖x‖ ≤ ‖x.fst‖ + |x.snd| := by
  have h1 := WithLp.prod_norm_sq_eq_of_L2 x
  rw [Real.norm_eq_abs] at h1
  refine le_of_not_gt fun h => ?_
  nlinarith [norm_nonneg x.fst, abs_nonneg x.snd, norm_nonneg x,
    mul_nonneg (norm_nonneg x.fst) (abs_nonneg x.snd)]

/-- Bounds for the first derivative and the Taylor remainder on a ball of directions. -/
theorem IsSmoothHomogeneous.exists_constants {n : ℕ} {φ : Space n → ℝ} {Ω : Set (Space n)}
    (h : IsSmoothHomogeneous φ Ω) {e₀ : Space n} {R₀ : ℝ} (hball : Metric.closedBall e₀ R₀ ⊆ Ω) :
    ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧ (∀ e ∈ Metric.closedBall e₀ R₀, ‖fderiv ℝ φ e‖ ≤ L) ∧
      ∀ e ∈ Metric.closedBall e₀ R₀, ∀ e' ∈ Metric.closedBall e₀ R₀,
        |φ e - φ e'| ≤ L * ‖e - e'‖ ∧ |φ e - fderiv ℝ φ e' e| ≤ M * ‖e - e'‖ ^ 2 := by
  have hcomp : IsCompact (Metric.closedBall e₀ R₀) := isCompact_closedBall _ _
  have hconv : Convex ℝ (Metric.closedBall e₀ R₀) := convex_closedBall _ _
  obtain ⟨L, hL⟩ := hcomp.exists_bound_of_continuousOn (f := fderiv ℝ φ) fun e he =>
    (h.contDiffAt_fderiv (hball he)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ φ)) fun e he =>
    ((h.contDiffAt_fderiv (hball he)).fderiv_right (m := 0)
      (by simp)).continuousAt.continuousWithinAt
  refine ⟨max L 0, max M 0, le_max_right _ _, le_max_right _ _,
    fun e he => (hL e he).trans (le_max_left _ _), fun e he e' he' => ⟨?_, ?_⟩⟩
  · exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x hx => h.differentiableAt (hball hx))
      (fun x hx => (hL x hx).trans (le_max_left _ _)) hconv he' he
  · have hseg : segment ℝ e' e ⊆ Metric.closedBall e₀ R₀ := hconv.segment_subset he' he
    have h1 : ∀ x ∈ segment ℝ e' e, ‖fderiv ℝ φ x - fderiv ℝ φ e'‖ ≤ max M 0 * ‖e - e'‖ := by
      intro x hx
      refine (Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun x hx => h.differentiableAt_fderiv (hball hx))
        (fun x hx => (hM x hx).trans (le_max_left M 0)) hconv he' (hseg hx)).trans ?_
      gcongr
      exact norm_sub_le_of_mem_segment hx
    have h2 := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (fun x hx => h.differentiableAt (hball (hseg hx))) h1 (convex_segment e' e)
      (left_mem_segment ℝ e' e) (right_mem_segment ℝ e' e)
    have h3 : φ e - φ e' - fderiv ℝ φ e' (e - e') = φ e - fderiv ℝ φ e' e := by
      rw [map_sub, h.fderiv_self (hball he')]
      ring
    rw [h3, Real.norm_eq_abs] at h2
    refine h2.trans_eq (by ring)

/-! ### The normal in a chart -/

variable {n : ℕ} {Γ : Set (Space (n + 1))} {ζ₀ : Space (n + 1)}
  {O : Space (n + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space n × ℝ)} {φ : Space n → ℝ} {Ω : Set (Space n)}

/-- `θ` is a point of the graph of `-φ` in the frame `O`. -/
def IsGraphPoint (O : Space (n + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space n × ℝ)) (φ : Space n → ℝ)
    (Ω : Set (Space n)) (θ : Space (n + 1)) : Prop :=
  (O θ).fst ∈ Ω ∧ (O θ).snd = -φ (O θ).fst

theorem frameMap_coords (O : Space (n + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space n × ℝ)) (x : Space (n + 1)) :
    frameMap O ((O x).fst, (O x).snd) = x := by
  rw [frameMap_apply]
  have : WithLp.toLp 2 ((O x).fst, (O x).snd) = O x := rfl
  rw [this, O.symm_apply_apply]

theorem inner_eq_coords (O : Space (n + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space n × ℝ))
    (x y : Space (n + 1)) :
    ⟪x, y⟫ = ⟪(O x).fst, (O y).fst⟫ + (O x).snd * (O y).snd := by
  rw [← O.inner_map_map x y, WithLp.prod_inner_apply]
  simp [mul_comm]

/-- The linearized equation of the cone at `θ` is controlled by the unit normal. -/
theorem IsConeChart.abs_linear_le (hc : IsConeChart Γ ζ₀ O φ Ω) {θ ν : Space (n + 1)}
    (hθ : IsGraphPoint O φ Ω θ) (hν : IsUnitNormal Γ θ ν) (ζ : Space (n + 1)) :
    |(O ζ).snd + fderiv ℝ φ (O θ).fst (O ζ).fst|
      ≤ (1 + ‖fderiv ℝ φ (O θ).fst‖) * |⟪ζ, ν⟫| := by
  obtain ⟨hν1, U, ρ, ⟨hU, hθU, hρ, hzero, -⟩, hker⟩ := hν
  obtain ⟨hξΩ, hξ⟩ := hθ
  have hφ := hc.phase.toSmooth
  set ξ : Space n := (O θ).fst with hξd
  let χ : Space n → ℝ := fun v => -φ v
  have hχat : ContDiffAt ℝ ∞ χ ξ := (hφ.contDiffAt hξΩ).neg
  have hz : (0 : Space (n + 1)) + frameMap O (ξ, χ ξ) = θ := by
    rw [zero_add]
    change frameMap O (ξ, -φ ξ) = θ
    rw [← hξ, hξd, frameMap_coords]
  have hev : ∀ᶠ v in 𝓝 ξ, ρ (0 + frameMap O (v, χ v)) = 0 := by
    have hc1 : ContinuousAt (fun v => (0 : Space (n + 1)) + frameMap O (v, χ v)) ξ :=
      continuousAt_const.add
        ((frameMap O).continuous.continuousAt.comp (continuousAt_id.prodMk hχat.continuousAt))
    have h2 : ∀ᶠ v in 𝓝 ξ, (0 : Space (n + 1)) + frameMap O (v, χ v) ∈ U :=
      hc1.eventually_mem (by rw [hz]; exact hU.mem_nhds hθU)
    filter_upwards [h2, hφ.isOpen.mem_nhds hξΩ] with v hv hv'
    refine (hzero.subset ⟨?_, hv⟩).2
    rw [zero_add]
    exact hc.mem v hv'
  have hρat : ContDiffAt ℝ ∞ ρ (0 + frameMap O (ξ, χ ξ)) := by
    rw [hz]
    exact hρ.contDiffAt (hU.mem_nhds hθU)
  set D : Space n →L[ℝ] ℝ := fderiv ℝ φ ξ with hD
  have hDχ : fderiv ℝ χ ξ = -D := fderiv_fun_neg
  set a : Space n := (O ν).fst with ha
  set b : ℝ := (O ν).snd with hb
  have htan : ∀ w : Space n, ⟪w, a⟫ = D w * b := by
    intro w
    have h1 := (fderiv_graph_relations (ξ₀ := 0) (frameMap O) hρat hχat hev w).1
    rw [hz] at h1
    have h2 := hker _ h1
    rw [inner_eq_coords O, frameMap_apply, O.apply_symm_apply, hDχ] at h2
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, neg_apply] at h2
    linarith
  have hab : ‖a‖ ≤ ‖D‖ * |b| := by
    rcases (norm_nonneg a).eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    · have h1 : ‖a‖ * ‖a‖ ≤ ‖D‖ * |b| * ‖a‖ := by
        rw [← real_inner_self_eq_norm_mul_norm, htan a]
        calc D a * b ≤ |D a * b| := le_abs_self _
          _ = ‖D a‖ * |b| := by rw [abs_mul, Real.norm_eq_abs]
          _ ≤ ‖D‖ * ‖a‖ * |b| := by
              gcongr
              exact D.le_opNorm a
          _ = _ := by ring
      exact le_of_mul_le_mul_right h1 h0
  have hone : 1 ≤ (1 + ‖D‖) * |b| := by
    have h1 := norm_withLp_le (O ν)
    rw [O.norm_map, hν1] at h1
    linarith
  have hin : ⟪ζ, ν⟫ = b * ((O ζ).snd + D (O ζ).fst) := by
    rw [inner_eq_coords O, htan]
    ring
  rw [hin, abs_mul]
  calc |(O ζ).snd + D (O ζ).fst| = 1 * |(O ζ).snd + D (O ζ).fst| := (one_mul _).symm
    _ ≤ (1 + ‖D‖) * |b| * |(O ζ).snd + D (O ζ).fst| := by gcongr
    _ = _ := by ring

/-! ### Sectors in a chart -/

/-- The direction of the first component. -/
noncomputable def chartDirection (O : Space (n + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space n × ℝ))
    (θ : Space (n + 1)) : Space n :=
  ‖(O θ).fst‖⁻¹ • (O θ).fst

theorem norm_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E} (ha : a ≠ 0) :
    ‖‖a‖⁻¹ • a‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)]

/-- Constants of a chart on a ball of directions. -/
structure IsChartBall (φ : Space n → ℝ) (Ω : Set (Space n)) (e₀ : Space n) (R₀ L M : ℝ) :
    Prop where
  subset : Metric.closedBall e₀ R₀ ⊆ Ω
  L_nonneg : 0 ≤ L
  M_nonneg : 0 ≤ M
  fderiv_le : ∀ e ∈ Metric.closedBall e₀ R₀, ‖fderiv ℝ φ e‖ ≤ L
  lipschitz : ∀ e ∈ Metric.closedBall e₀ R₀, ∀ e' ∈ Metric.closedBall e₀ R₀,
    |φ e - φ e'| ≤ L * ‖e - e'‖
  taylor : ∀ e ∈ Metric.closedBall e₀ R₀, ∀ e' ∈ Metric.closedBall e₀ R₀,
    |φ e - fderiv ℝ φ e' e| ≤ M * ‖e - e'‖ ^ 2

theorem IsSmoothHomogeneous.exists_isChartBall (h : IsSmoothHomogeneous φ Ω) {e₀ : Space n}
    {R₀ : ℝ} (hball : Metric.closedBall e₀ R₀ ⊆ Ω) : ∃ L M : ℝ, IsChartBall φ Ω e₀ R₀ L M := by
  obtain ⟨L, M, hL, hM, h1, h2⟩ := h.exists_constants hball
  exact ⟨L, M, hball, hL, hM, h1, fun e he e' he' => (h2 e he e' he').1,
    fun e he e' he' => (h2 e he e' he').2⟩

/-- The directions of the first components stay separated. -/
theorem norm_sub_le_of_isGraphPoint (h : IsSmoothHomogeneous φ Ω) {e₀ : Space n} {R₀ L M : ℝ}
    (hB : IsChartBall φ Ω e₀ R₀ L M) {θ θ' : Space (n + 1)} (h1 : ‖θ‖ = 1) (h1' : ‖θ'‖ = 1)
    (hθ : IsGraphPoint O φ Ω θ) (hθ' : IsGraphPoint O φ Ω θ')
    (he : chartDirection O θ ∈ Metric.closedBall e₀ R₀)
    (he' : chartDirection O θ' ∈ Metric.closedBall e₀ R₀) :
    ‖θ - θ'‖ ≤ 2 * (1 + L) * ‖chartDirection O θ - chartDirection O θ'‖ := by
  let X : Space n → WithLp 2 (Space n × ℝ) := fun e => WithLp.toLp 2 (e, -φ e)
  have hne : ∀ ϑ : Space (n + 1), IsGraphPoint O φ Ω ϑ → (O ϑ).fst ≠ 0 := fun ϑ hϑ h0 =>
    h.zero_notMem (h0 ▸ hϑ.1)
  have key : ∀ ϑ : Space (n + 1), ‖ϑ‖ = 1 → IsGraphPoint O φ Ω ϑ →
      ‖X (chartDirection O ϑ)‖⁻¹ • X (chartDirection O ϑ) = O ϑ ∧
        1 ≤ ‖X (chartDirection O ϑ)‖ := by
    intro ϑ hϑ1 hϑ
    have hn : 0 < ‖(O ϑ).fst‖ := norm_pos_iff.2 (hne ϑ hϑ)
    have hX : X (chartDirection O ϑ) = ‖(O ϑ).fst‖⁻¹ • O ϑ := by
      have h2 : -φ (chartDirection O ϑ) = ‖(O ϑ).fst‖⁻¹ * (O ϑ).snd := by
        rw [chartDirection, h.homogeneous _ (inv_pos.2 hn) _ hϑ.1, hϑ.2]
        ring
      change WithLp.toLp 2 (chartDirection O ϑ, -φ (chartDirection O ϑ)) = _
      rw [h2]
      rfl
    have hO1 : ‖O ϑ‖ = 1 := by rw [O.norm_map, hϑ1]
    constructor
    · rw [hX, norm_smul, norm_inv, norm_norm, hO1, mul_one, inv_inv, smul_inv_smul₀ hn.ne']
    · refine le_trans (le_of_eq ?_) (WithLp.norm_fst_le _ (X (chartDirection O ϑ)))
      exact (norm_direction (hne ϑ hϑ)).symm
  obtain ⟨k1, k2⟩ := key θ h1 hθ
  obtain ⟨k1', k2'⟩ := key θ' h1' hθ'
  have hX0 : ∀ e, 1 ≤ ‖X e‖ → X e ≠ 0 := fun e he h0 => by
    rw [h0, norm_zero] at he
    linarith
  rw [← O.norm_map, map_sub, ← k1, ← k1']
  refine (norm_direction_sub_le (hX0 _ k2) (hX0 _ k2')).trans ?_
  have h3 : ‖X (chartDirection O θ) - X (chartDirection O θ')‖
      ≤ (1 + L) * ‖chartDirection O θ - chartDirection O θ'‖ := by
    refine (norm_withLp_le _).trans ?_
    have h4 : |(X (chartDirection O θ) - X (chartDirection O θ')).snd|
        = |φ (chartDirection O θ) - φ (chartDirection O θ')| := by
      rw [abs_sub_comm (φ _)]
      congr 1
      simp [X]
      ring
    rw [h4]
    have h5 : (X (chartDirection O θ) - X (chartDirection O θ')).fst
        = chartDirection O θ - chartDirection O θ' := rfl
    rw [h5, add_mul, one_mul]
    gcongr
    exact hB.lipschitz _ he _ he'
  calc 2 * ‖X (chartDirection O θ')‖⁻¹ * ‖X (chartDirection O θ) - X (chartDirection O θ')‖
      ≤ 2 * 1 * ((1 + L) * ‖chartDirection O θ - chartDirection O θ'‖) := by
        gcongr
        exact inv_le_one_of_one_le₀ k2'
    _ = _ := by ring

/-- The support constant in a chart. -/
noncomputable def chartConst (L M C₁ C₀ : ℝ) : ℝ :=
  4 * |C₀| + (1 + L) * |C₀| + 16 * M * |C₁| * C₀ ^ 2

/-- A cone sector is contained in the sector over a spatial cap. -/
theorem IsConeChart.sector_mem (hc : IsConeChart Γ ζ₀ O φ Ω) {e₀ : Space n} {R₀ L M : ℝ}
    (hB : IsChartBall φ Ω e₀ R₀ L M) {θ ν ζ : Space (n + 1)} (hθ : IsGraphPoint O φ Ω θ)
    (hν : IsUnitNormal Γ θ ν) (hhalf : 1 / 2 ≤ ‖(O θ).fst‖)
    (hdir : ‖chartDirection O θ - e₀‖ ≤ R₀ / 2) {h c₁ C₁ C₀ : ℝ} (hh : 0 < h) (hc₁ : 0 < c₁)
    (hs1 : C₀ * √h ≤ 1 / 4) (hs2 : C₀ * √h ≤ R₀ / 8) (hζ : ζ ∈ coneSector θ ν h c₁ C₁ C₀) :
    O ζ ∈ sector φ (spatialCap (Metric.sphere 0 1 ∩ Metric.closedBall e₀ R₀) h (c₁ / 4) C₁
      (chartConst L M C₁ C₀ * √h) (chartDirection O θ)) (chartConst L M C₁ C₀) := by
  obtain ⟨h1, h2, h3, h4⟩ := hζ
  have hφ := hc.phase.toSmooth
  have hsq : 0 < √h := Real.sqrt_pos.2 hh
  have hL := hB.L_nonneg
  have hM := hB.M_nonneg
  have hC₀ : 0 ≤ C₀ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h3) hsq
  have hζn : 0 < ‖ζ‖ := pos_of_mul_pos_right (hc₁.trans_le h1) hh.le
  have hC₁ : 0 < C₁ := (hc₁.trans_le h1).trans_le h2
  have hconst : chartConst L M C₁ C₀ = 4 * C₀ + (1 + L) * C₀ + 16 * M * C₁ * C₀ ^ 2 := by
    rw [chartConst, abs_of_nonneg hC₀, abs_of_pos hC₁]
  set ξ : Space n := (O ζ).fst with hξ
  set η : Space n := (O θ).fst with hη
  have hηn : 0 < ‖η‖ := by linarith
  have hη0 : η ≠ 0 := norm_pos_iff.1 hηn
  -- the normalized first component
  set a : Space n := ‖ζ‖⁻¹ • ξ with ha
  have haη : ‖a - η‖ ≤ C₀ * √h := by
    have h5 : a - η = (O (‖ζ‖⁻¹ • ζ - θ)).fst := by
      rw [map_sub, map_smul]
      rfl
    rw [h5]
    exact (WithLp.norm_fst_le _ _).trans ((O.norm_map _).trans_le h3)
  have han : 1 / 4 ≤ ‖a‖ := by
    have := norm_sub_norm_le η a
    rw [norm_sub_rev] at this
    linarith
  have ha0 : a ≠ 0 := norm_pos_iff.1 (by linarith)
  have hξa : ‖ξ‖ = ‖ζ‖ * ‖a‖ := by
    rw [ha, norm_smul, norm_inv, norm_norm, mul_inv_cancel_left₀ hζn.ne']
  have hξle : ‖ξ‖ ≤ ‖ζ‖ := (WithLp.norm_fst_le _ _).trans_eq (O.norm_map _)
  have hξn : 0 < ‖ξ‖ := by
    rw [hξa]
    exact mul_pos hζn (by linarith)
  have hξ0 : ξ ≠ 0 := norm_pos_iff.1 hξn
  -- the directions
  set e : Space n := ‖ξ‖⁻¹ • ξ with he
  set e' : Space n := chartDirection O θ with he'
  have hee' : ‖e - e'‖ ≤ 4 * C₀ * √h := by
    have h5 : e = ‖a‖⁻¹ • a := (direction_smul (inv_pos.2 hζn) ξ).symm
    rw [h5]
    refine (norm_direction_sub_le ha0 hη0).trans ?_
    have h6 : ‖η‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hηn two_pos]
      linarith
    calc 2 * ‖η‖⁻¹ * ‖a - η‖ ≤ 2 * 2 * (C₀ * √h) := by gcongr
      _ = _ := by ring
  have he'mem : e' ∈ Metric.closedBall e₀ R₀ := by
    rw [mem_closedBall_iff_norm]
    linarith [norm_nonneg (e' - e₀)]
  have hemem : e ∈ Metric.closedBall e₀ R₀ := by
    rw [mem_closedBall_iff_norm]
    have h5 : e - e₀ = (e - e') + (e' - e₀) := by abel
    rw [h5]
    linarith [norm_add_le (e - e') (e' - e₀)]
  have hcg : 4 * C₀ ≤ chartConst L M C₁ C₀ := by
    rw [hconst]
    have : 0 ≤ (1 + L) * C₀ := by positivity
    have : 0 ≤ 16 * M * C₁ * C₀ ^ 2 := by positivity
    linarith
  refine ⟨⟨?_, ?_, ⟨?_, hemem⟩, ?_⟩, ?_⟩
  · rw [← hξ, hξa]
    have : h * ‖ζ‖ * (1 / 4) ≤ h * ‖ζ‖ * ‖a‖ := by gcongr
    linarith
  · exact (mul_le_mul_of_nonneg_left hξle hh.le).trans h2
  · rw [mem_sphere_zero_iff_norm]
    exact norm_direction hξ0
  · exact hee'.trans (by gcongr)
  · have hηe' : fderiv ℝ φ η = fderiv ℝ φ e' :=
      (hφ.fderiv_smul (inv_pos.2 hηn) hθ.1).symm
    have hξe : ξ = ‖ξ‖ • e := (smul_inv_smul₀ hξn.ne' ξ).symm
    have h5 : |(O ζ).snd + fderiv ℝ φ η ξ| ≤ (1 + L) * C₀ := by
      refine (hc.abs_linear_le hθ hν ζ).trans ?_
      gcongr
      rw [← hη, hηe']
      exact hB.fderiv_le _ he'mem
    have h6 : φ ξ - fderiv ℝ φ η ξ = ‖ξ‖ * (φ e - fderiv ℝ φ e' e) := by
      rw [hηe']
      conv_lhs => rw [hξe]
      rw [hφ.homogeneous _ hξn _ (hB.subset hemem), map_smul, smul_eq_mul]
      ring
    have h7 : |φ ξ - fderiv ℝ φ η ξ| ≤ 16 * M * C₁ * C₀ ^ 2 := by
      rw [h6, abs_mul, abs_of_pos hξn]
      calc ‖ξ‖ * |φ e - fderiv ℝ φ e' e| ≤ ‖ξ‖ * (M * (4 * C₀ * √h) ^ 2) := by
            gcongr
            refine (hB.taylor _ hemem _ he'mem).trans ?_
            gcongr
        _ = 16 * M * C₀ ^ 2 * (√h ^ 2 * ‖ξ‖) := by ring
        _ = 16 * M * C₀ ^ 2 * (h * ‖ξ‖) := by rw [Real.sq_sqrt hh.le]
        _ ≤ 16 * M * C₀ ^ 2 * C₁ := by
            gcongr
            exact (mul_le_mul_of_nonneg_left hξle hh.le).trans h2
        _ = _ := by ring
    change |(O ζ).snd + φ ξ| ≤ _
    have h8 : (O ζ).snd + φ ξ
        = ((O ζ).snd + fderiv ℝ φ η ξ) + (φ ξ - fderiv ℝ φ η ξ) := by ring
    rw [h8, hconst]
    refine (abs_add_le _ _).trans ?_
    linarith

end ReverseSquareKnapp
