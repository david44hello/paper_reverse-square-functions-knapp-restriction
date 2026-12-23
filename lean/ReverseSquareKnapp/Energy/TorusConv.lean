-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.TorusConv.Young
public import ReverseSquareKnapp.Energy.TorusConv.Parseval

/-! # Convolutions of periodic functions with integrable kernels -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {n : ℕ}

/-- Young's inequality on the torus, for vector-valued functions. -/
theorem integral_conv_rpow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ}
    (hℓ : 0 < ℓ) {k : Space n → ℂ} (hk : Integrable k) {F : Space n → E} (hF : Measurable F)
    (hFb : ∃ B, ∀ x, ‖F x‖ ≤ B) (hFp : LatticePeriodic O ℓ F) {p : ℝ} (hp : 1 ≤ p) :
    ∫ x in torusCell O ℓ, ‖∫ y, k y • F (x - y)‖ ^ p ≤
      (∫ y, ‖k y‖) ^ p * ∫ x in torusCell O ℓ, ‖F x‖ ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have hK : 0 ≤ ∫ y, ‖k y‖ := integral_nonneg fun _ => norm_nonneg _
  have hI : 0 ≤ ∫ x in torusCell O ℓ, ‖F x‖ ^ p :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  obtain ⟨B, hB⟩ := id hFb
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hK _) hI),
    ENNReal.ofReal_mul (Real.rpow_nonneg hK _),
    ofReal_integral_norm_rpow_torusCell hℓ (stronglyMeasurable_torusConv hk hF)
      ⟨_, norm_torusConv_le hk hB⟩ hp0,
    ofReal_integral_norm_rpow_torusCell hℓ (stronglyMeasurable_of_measurable_torusConv hF) hFb hp0,
    ← ENNReal.ofReal_rpow_of_nonneg hK hp0, ofReal_integral_norm_eq_lintegral_enorm hk]
  exact lintegral_torusConv_rpow_le hℓ hk hF hFp hp

/-- The `L²` bound of a convolution by the supremum of the multiplier on the dual lattice. -/
theorem integral_conv_sq_le {M : ℕ} {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {k : Space n → ℂ} (hk : Integrable k) {B : ℝ}
    (hB : ∀ ξ ∈ torusFrequencies O ℓ, ‖∫ y, k y * cexp (-(I * (⟪y, ξ⟫ : ℝ)))‖ ≤ B)
    {F : Space n → EuclideanSpace ℂ (Fin M)} (hF : Measurable F) (hFb : ∃ B, ∀ x, ‖F x‖ ≤ B)
    (hFp : LatticePeriodic O ℓ F) :
    ∫ x in torusCell O ℓ, ‖∫ y, k y • F (x - y)‖ ^ 2 ≤
      B ^ 2 * ∫ x in torusCell O ℓ, ‖F x‖ ^ 2 := by
  obtain ⟨A, hA⟩ := id hFb
  have := isFiniteMeasure_torusCell O hℓ
  have hFj : ∀ j, Measurable fun x => F x j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℂ) j).continuous.measurable.comp hF
  have hFjb : ∀ j x, ‖F x j‖ ≤ A := fun j x => (PiLp.norm_apply_le (F x) j).trans (hA x)
  have hconv : ∀ x j, (∫ y, k y • F (x - y)) j = ∫ y, k y • F (x - y) j := by
    intro x j
    have h := (EuclideanSpace.proj (𝕜 := ℂ) j : EuclideanSpace ℂ (Fin M) →L[ℂ] ℂ).integral_comp_comm
      (integrable_smul_torusConv hk hF hA x)
    simpa using h.symm
  have hsum : ∀ {G : Space n → Fin M → ℂ} {A' : ℝ}, (∀ j, Measurable fun x => G x j) →
      (∀ j x, ‖G x j‖ ≤ A') → ∫ x in torusCell O ℓ, ∑ j, ‖G x j‖ ^ 2 =
        ∑ j, ∫ x in torusCell O ℓ, ‖G x j‖ ^ 2 := by
    intro G A' hG hGb
    refine integral_finsetSum _ fun j _ => ?_
    refine Integrable.mono' (integrable_const (A' ^ 2))
      ((hG j).norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hGb j x) 2
  simp only [EuclideanSpace.norm_sq_eq, hconv]
  rw [hsum hFj hFjb, hsum (fun j => (stronglyMeasurable_torusConv hk (hFj j)).measurable)
    fun j => norm_torusConv_le hk (hFjb j), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => integral_conv_sq_le_scalar hℓ hk hB (hFj j) ⟨A, hFjb j⟩
    fun x l => by simp only [hFp x l]

end ReverseSquareKnapp
