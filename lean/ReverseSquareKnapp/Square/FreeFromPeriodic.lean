-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.Basic
public import ReverseSquareKnapp.Square.FreeFromPeriodic.Cube

/-! # Free waves in `ℝⁿ` from periodic waves -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap

namespace FreePer

theorem continuous_freeWave_sum {n : ℕ} {φ : Space n → ℝ} {Ω K : Set (Space n)}
    (hφ : IsHomogeneousPhase φ Ω) (hK : IsAngularPatch K Ω) {h c₁ C₁ ϱ : ℝ} (hh : 0 < h)
    (hc₁ : 0 < c₁) {m : ℕ} {θ : Fin m → Space n} (f : Fin m → 𝓢(Space n, ℂ))
    (hf : ∀ j, FourierSupportedIn (f j) (spatialCap K h c₁ C₁ ϱ (θ j))) :
    Continuous fun z : Space n × ℝ => ∑ j, freeWave φ z.2 (f j) z.1 := by
  obtain ⟨κ, D, -, -, -, hκ⟩ := exists_kernel hφ (isCompact_region hK.isCompact c₁ C₁)
    (region_subset hφ hK.subset hc₁)
  refine continuous_finsetSum _ fun j _ =>
    continuous_freeWave (κ := κ h) (hκ h hh) (f j) fun ζ hζ => ?_
  refine smul_mem_region hc₁ (hf j _ ?_)
  rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

end FreePer

open FreePer in
theorem freeEstimate_critical {n : ℕ} (hn : 2 ≤ n) {Cn : ℝ} (hper : PeriodicEstimate n Cn)
    {φ : Space n → ℝ} {Ω K : Set (Space n)} (hφ : IsHomogeneousPhase φ Ω)
    (hK : IsAngularPatch K Ω) {γ : ℝ} (hγ : 0 < γ) :
    FreeEstimate φ K (2 * n / (n - 1)) γ := by
  intro c c₁ C₁ C₀ hc hc₁
  set p : ℝ := 2 * n / (n - 1) with hp
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp1 : 1 < p := by
    rw [hp, lt_div_iff₀ (by linarith)]
    linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC⟩ := exists_cube_bound hper hφ hK hγ (C₁ := C₁) (C₀ := C₀) hc hc₁ hp hp1
  obtain ⟨C', hC'⟩ := exists_tsum_lintegral_wt_le (n := n) one_pos
  refine ⟨(C * C') ^ (1 / p), fun h hh hh1 m θ f hθ hf => ?_⟩
  set S : Space n → ℝ := squareFunction fun j => ⇑(f j) with hS
  have hSc : Continuous S := continuous_squareFunction fun j => (f j).continuous
  set F : Space n × ℝ → ℂ := fun z => ∑ j, freeWave φ z.2 (f j) z.1 with hF
  have hFc : Continuous F := continuous_freeWave_sum hφ hK hh hc₁ f hf
  set H : ℝ≥0∞ := ENNReal.ofReal (h ^ (-γ)) with hH
  rw [← ENNReal.rpow_le_rpow_iff hp0, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, eLpNorm_rpow_eq hp0 hFc.aestronglyMeasurable,
    eLpNorm_rpow_eq hp0 hSc.aestronglyMeasurable]
  have h1 : (((C * C') ^ (1 / p) : ℝ≥0) : ℝ≥0∞) ^ p = C * C' := by
    rw [← ENNReal.coe_rpow_of_nonneg _ hp0.le, ← NNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne',
      NNReal.rpow_one, ENNReal.coe_mul]
  rw [h1, ← tsum_lintegral_cell_prod one_pos]
  have h2 : ∀ k : Fin n → ℤ, ∫⁻ z, ‖F (z.1 + lat 1 k, z.2)‖ₑ ^ p
      ∂((volume.restrict (cell n 1)).prod (volume.restrict (Icc (-1 : ℝ) 1))) ≤
      C * H ^ p * ∫⁻ y, wt y * ‖S (y + lat 1 k)‖ₑ ^ p := by
    intro k
    have h3 := hC h hh hh1 m θ (fun j => shift (lat 1 k) (f j)) hθ
      fun j => fourierSupportedIn_shift (hf j) _
    simp only [freeWave_shift, squareFunction_shift] at h3
    exact h3
  calc _ ≤ ∑' k : Fin n → ℤ, C * H ^ p * ∫⁻ y, wt y * ‖S (y + lat 1 k)‖ₑ ^ p :=
        ENNReal.tsum_le_tsum h2
    _ = C * H ^ p * ∑' k : Fin n → ℤ, ∫⁻ y, wt y * ‖S (y + lat 1 k)‖ₑ ^ p := ENNReal.tsum_mul_left
    _ ≤ C * H ^ p * (C' * ∫⁻ y, ‖S y‖ₑ ^ p) := by
        gcongr
        exact hC' (fun y => ‖S y‖ₑ ^ p) (hSc.enorm.measurable.pow_const p)
    _ = _ := by ring

end ReverseSquareKnapp
