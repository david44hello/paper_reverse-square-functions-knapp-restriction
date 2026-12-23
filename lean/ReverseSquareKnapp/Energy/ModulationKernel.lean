-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Kernel.Fourier
public import ReverseSquareKnapp.Energy.ModulationKernel.Symbol
public import ReverseSquareKnapp.Energy.ModulationKernel.Weighted

/-! # The kernel of an angular modulation -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-- The kernel of the modulation `e^{i a·v}`, localized to the frequencies of the patch, has `L¹` norm
at most `C ⟨a⟩^{n/2}`. -/
theorem exists_modulation_kernel {d : ℕ} (hd : 1 ≤ d) {κ₁ κ₂ Rv : ℝ} (hκ₁ : 0 < κ₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℝ) (a : Space d), 0 < h → ∃ k : Space (d + 1) → ℂ, Integrable k ∧
      ∫ y, ‖k y‖ ≤ C * (1 + ‖a‖) ^ (((d : ℝ) + 1) / 2) ∧
      (∀ ξ, ‖∫ y, k y * cexp (-(I * (⟪y, ξ⟫ : ℝ)))‖ ≤ 1) ∧
      ∀ ξ, κ₁ ≤ h * height ξ → h * height ξ ≤ κ₂ → ‖slope ξ‖ ≤ Rv →
        ∫ y, k y * cexp (-(I * (⟪y, ξ⟫ : ℝ))) = cexp (I * (⟪a, slope ξ⟫ : ℝ)) := by
  obtain ⟨R, B, hB, hsym⟩ := exists_angular_symbol d (κ₂ := κ₂) (Rv := Rv) hκ₁
  obtain ⟨C, hC, hL1⟩ := exists_integral_norm_fourierInv_le d R
  refine ⟨C * (1 + (1 + B) ^ 2), by positivity, fun h a hh => ?_⟩
  obtain ⟨σ, hsupp, h1, hder, hval⟩ := hsym a
  have hD : 1 ≤ 1 + ‖a‖ := by linarith [norm_nonneg a]
  refine ⟨multKer h σ, integrable_dilKer (by positivity) (SchwartzMap.integrable _), ?_,
    fun ξ => ?_, fun ξ hξ₁ hξ₂ hξ => ?_⟩
  · rw [multKer, integral_norm_dilKer (by positivity)]
    refine hL1 σ (1 + ‖a‖) (1 + B) hD hsupp (fun x => (h1 x).trans (by linarith)) fun x => ?_
    refine (hder x).trans ?_
    gcongr
    linarith
  · rw [integral_multKer_mul_exp hh]
    exact h1 _
  · have e1 : height (h • ξ) = h * height ξ := rfl
    rw [integral_multKer_mul_exp hh, hval (h • ξ) (by rwa [e1]) (by rwa [e1])
      (by rwa [slope_smul_modulationKernel hh.ne']), slope_smul_modulationKernel hh.ne']

end ReverseSquareKnapp
