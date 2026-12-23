-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.FreeFromPeriodic.Weight

/-! # Widening of caps, the scaled frequency region, and the number of caps -/

@[expose] public section

namespace ReverseSquareKnapp.FreePer

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {n : ℕ}

/-- A slightly larger angular patch. -/
theorem exists_larger_patch {φ : Space n → ℝ} {Ω K : Set (Space n)}
    (hφ : IsHomogeneousPhase φ Ω) (hK : IsAngularPatch K Ω) :
    ∃ (K' : Set (Space n)) (δ : ℝ), 0 < δ ∧ IsAngularPatch K' Ω ∧
      ∀ ω ∈ K, ∀ ω' : Space n, ‖ω'‖ = 1 → ‖ω' - ω‖ ≤ δ → ω' ∈ K' := by
  obtain ⟨δ, hδ, hsub⟩ := hK.isCompact.exists_cthickening_subset_open hφ.isOpen hK.subset
  refine ⟨Metric.cthickening δ K ∩ Metric.sphere 0 1, δ, hδ, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (isCompact_sphere (0 : Space n) 1).inter_left Metric.isClosed_cthickening
  · exact inter_subset_left.trans hsub
  · exact fun θ hθ => by simpa using hθ.2
  · intro ω hω ω' h1 h2
    exact ⟨Metric.mem_cthickening_of_dist_le ω' ω δ K hω (by rwa [dist_eq_norm]), by simpa using h1⟩

/-- The scaled frequency region. -/
def region (K : Set (Space n)) (c₁ C₁ : ℝ) : Set (Space n) :=
  (fun p : ℝ × Space n => p.1 • p.2) '' (Icc c₁ C₁ ×ˢ K)

theorem isCompact_region {K : Set (Space n)} (hK : IsCompact K) (c₁ C₁ : ℝ) :
    IsCompact (region K c₁ C₁) :=
  (isCompact_Icc.prod hK).image (by fun_prop)

theorem region_subset {φ : Space n → ℝ} {Ω K : Set (Space n)} (hφ : IsHomogeneousPhase φ Ω)
    (hK : K ⊆ Ω) {c₁ C₁ : ℝ} (hc : 0 < c₁) : region K c₁ C₁ ⊆ Ω := by
  rintro _ ⟨⟨r, ω⟩, ⟨hr, hω⟩, rfl⟩
  exact hφ.cone r (hc.trans_le hr.1) ω (hK hω)

theorem smul_mem_region {K : Set (Space n)} {h c₁ C₁ ϱ : ℝ} (hc : 0 < c₁) {θ ξ : Space n}
    (hξ : ξ ∈ spatialCap K h c₁ C₁ ϱ θ) : h • ξ ∈ region K c₁ C₁ := by
  refine ⟨(h * ‖ξ‖, ‖ξ‖⁻¹ • ξ), ⟨⟨hξ.1, hξ.2.1⟩, hξ.2.2.1⟩, ?_⟩
  have h0 : ‖ξ‖ ≠ 0 := by
    intro h0
    have := hξ.1
    rw [h0, mul_zero] at this
    linarith
  simp only
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ h0, mul_one]

theorem norm_normalize_sub_le {x y : Space n} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ * ‖y‖⁻¹ := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  have h1 : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = (‖x‖⁻¹ - ‖y‖⁻¹) • x + ‖y‖⁻¹ • (x - y) := by
    rw [sub_smul, smul_sub]
    abel
  have h2 : ‖(‖x‖⁻¹ - ‖y‖⁻¹) • x‖ ≤ ‖x - y‖ * ‖y‖⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs]
    have h3 : (‖x‖⁻¹ - ‖y‖⁻¹) = (‖y‖ - ‖x‖) * (‖x‖⁻¹ * ‖y‖⁻¹) := by
      field_simp
    rw [h3, abs_mul, abs_of_pos (a := ‖x‖⁻¹ * ‖y‖⁻¹) (by positivity)]
    have h4 := abs_norm_sub_norm_le y x
    rw [norm_sub_rev] at h4
    calc |‖y‖ - ‖x‖| * (‖x‖⁻¹ * ‖y‖⁻¹) * ‖x‖ = |‖y‖ - ‖x‖| * ‖y‖⁻¹ := by
          field_simp
      _ ≤ ‖x - y‖ * ‖y‖⁻¹ := by gcongr
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul ‖y‖⁻¹, norm_inv, norm_norm]
  linarith

/-- Moving a frequency of a cap by `O(h^{-1/2})` stays in an enlarged cap. -/
theorem mem_spatialCap_of_near {K K' : Set (Space n)} {δ c₁ : ℝ} (hc₁ : 0 < c₁)
    (hKK' : ∀ ω ∈ K, ∀ ω' : Space n, ‖ω'‖ = 1 → ‖ω' - ω‖ ≤ δ → ω' ∈ K') {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ c₁ / 2) (hρ2 : ρ ≤ δ * c₁ / 2) {C₁ C₀ h η : ℝ} (hh : 0 < h) (hh1 : h < 1)
    (hη : 0 ≤ η) {θ ξ₀ ξ : Space n} (hξ₀ : ξ₀ ∈ spatialCap K h c₁ C₁ (C₀ * √h) θ)
    (hξ : ‖ξ - ξ₀‖ ≤ ρ / √h) :
    ξ ∈ spatialCap K' h (c₁ / 2) (C₁ + c₁ / 2) ((|C₀| + 2 * ρ / c₁) * h ^ (1 / 2 - η)) θ := by
  obtain ⟨h1, h2, h3, h4⟩ := hξ₀
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hs1 : √h ≤ 1 := Real.sqrt_le_one.2 hh1.le
  have hss : √h * √h = h := Real.mul_self_sqrt hh.le
  have h5 : h * ‖ξ - ξ₀‖ ≤ ρ * √h := by
    calc h * ‖ξ - ξ₀‖ ≤ h * (ρ / √h) := by gcongr
      _ = ρ * √h := by
        rw [mul_div_assoc', div_eq_iff hs.ne', mul_assoc, hss, mul_comm]
  have h6 : h * ‖ξ - ξ₀‖ ≤ c₁ / 2 := by nlinarith
  have h7 : ‖ξ₀‖ ≤ ‖ξ‖ + ‖ξ - ξ₀‖ := by
    have := norm_sub_norm_le ξ₀ ξ
    rw [norm_sub_rev] at this
    linarith
  have h8 : ‖ξ‖ ≤ ‖ξ₀‖ + ‖ξ - ξ₀‖ := by
    have := norm_sub_norm_le ξ ξ₀
    linarith
  have h9 : h * ‖ξ₀‖ ≤ h * ‖ξ‖ + h * ‖ξ - ξ₀‖ := by
    rw [← mul_add]
    gcongr
  have h10 : h * ‖ξ‖ ≤ h * ‖ξ₀‖ + h * ‖ξ - ξ₀‖ := by
    rw [← mul_add]
    gcongr
  have h11 : ξ₀ ≠ 0 := by
    rintro rfl
    rw [norm_zero, mul_zero] at h1
    linarith
  have h12 : ξ ≠ 0 := by
    rintro rfl
    rw [norm_zero, mul_zero] at h9
    linarith
  have h13 : 0 < ‖ξ₀‖ := norm_pos_iff.2 h11
  have h14 : ‖‖ξ‖⁻¹ • ξ - ‖ξ₀‖⁻¹ • ξ₀‖ ≤ 2 * ρ / c₁ * √h := by
    refine (norm_normalize_sub_le h12 h11).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ h13]
    have h15 : 2 * ρ / c₁ * √h * ‖ξ₀‖ = 2 * (ρ / √h) * ((√h * √h * ‖ξ₀‖) / c₁) := by
      field_simp
    rw [hss] at h15
    rw [h15]
    have h16 : 1 ≤ (h * ‖ξ₀‖) / c₁ := (one_le_div hc₁).2 h1
    calc 2 * ‖ξ - ξ₀‖ ≤ 2 * (ρ / √h) * 1 := by linarith
      _ ≤ _ := by gcongr
  have h17 : 2 * ρ / c₁ * √h ≤ δ := by
    have h18 : 2 * ρ / c₁ ≤ δ := by
      rw [div_le_iff₀ hc₁]
      linarith
    calc 2 * ρ / c₁ * √h ≤ 2 * ρ / c₁ * 1 := by gcongr
      _ ≤ δ := by linarith
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · refine hKK' _ h3 _ ?_ (h14.trans h17)
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h12)]
  · have h19 : √h ≤ h ^ (1 / 2 - η) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hh hh1.le (by linarith)
    calc ‖‖ξ‖⁻¹ • ξ - θ‖
        ≤ ‖‖ξ‖⁻¹ • ξ - ‖ξ₀‖⁻¹ • ξ₀‖ + ‖‖ξ₀‖⁻¹ • ξ₀ - θ‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * ρ / c₁ * √h + |C₀| * √h := by
          gcongr
          refine h4.trans ?_
          gcongr
          exact le_abs_self C₀
      _ = (|C₀| + 2 * ρ / c₁) * √h := by ring
      _ ≤ _ := by gcongr

/-- The number of separated directions is at most polynomial. -/
theorem exists_card_le {K Ω : Set (Space n)} (hK : IsAngularPatch K Ω) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ h : ℝ, 0 < h → h < 1 → ∀ (m : ℕ) (θ : Fin m → Space n),
      IsSeparatedFamily K (c * √h) θ → (m : ℝ) ≤ C * h⁻¹ ^ n := by
  refine ⟨((1 + c / 2) / (c / 2)) ^ n, fun h hh hh1 m θ hθ => ?_⟩
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hs1 : √h ≤ 1 := Real.sqrt_le_one.2 hh1.le
  set r : ℝ := c * √h / 2 with hr
  have hr0 : 0 < r := by positivity
  have hdisj : Pairwise (Function.onFun Disjoint fun j => Metric.ball (θ j) r) := by
    intro i j hij
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm]
    have := hθ.separated i j hij
    linarith
  have hsub : ⋃ j, Metric.ball (θ j) r ⊆ Metric.ball (0 : Space n) (1 + c / 2) := by
    refine iUnion_subset fun j => ?_
    refine Metric.ball_subset_ball' ?_
    rw [dist_zero_right, hK.unit _ (hθ.mem j)]
    nlinarith
  have h1 := measure_mono (μ := (volume : Measure (Space n))) hsub
  rw [measure_iUnion hdisj fun j => measurableSet_ball, tsum_fintype] at h1
  have hb0 := (Metric.measure_ball_pos (volume : Measure (Space n)) 0 one_pos).ne'
  have hbt := (measure_ball_lt_top (μ := (volume : Measure (Space n))) (x := 0) (r := 1)).ne
  simp only [Measure.addHaar_ball_of_pos volume _ hr0,
    Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < 1 + c / 2), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, finrank_euclideanSpace_fin, nsmul_eq_mul] at h1
  rw [← mul_assoc, ENNReal.mul_le_mul_iff_left hb0 hbt, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  rw [← le_div_iff₀ (by positivity), ← div_pow] at h1
  refine h1.trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  have h2 : (1 + c / 2) / r = (1 + c / 2) / (c / 2) * (√h)⁻¹ := by
    rw [hr]
    field_simp
  rw [h2]
  gcongr
  calc h = √h * √h := (Real.mul_self_sqrt hh.le).symm
    _ ≤ √h * 1 := by gcongr
    _ = √h := mul_one _

end ReverseSquareKnapp.FreePer
