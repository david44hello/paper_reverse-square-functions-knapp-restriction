-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Bounds
public import ReverseSquareKnapp.Energy.Averaging

/-! # The averaged density as an integral over translations and modulations -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

namespace Setup

variable {d : ℕ}

theorem norm_twist (q : Space (d + 1) × Space d) (a : Space (d + 1) → ℂ) (ξ : Space (d + 1)) :
    ‖twist q a ξ‖ = ‖a ξ‖ := by
  rw [twist, norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem norm_modeB (f : Space d → ℝ) (a : Space (d + 1) → ℂ) (x : Slot (d + 2))
    (ξ : Space (d + 1)) :
    ‖modeB f a x ξ‖ = |gaussWeight f ‖tauOf x‖ (slopeVar x) ξ| * ‖a ξ‖ := by
  rw [modeB, norm_mul, norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

theorem continuous_modeB_twist (f : Space d → ℝ) (a : Space (d + 1) → ℂ) (x : Slot (d + 2))
    (ξ : Space (d + 1)) : Continuous fun q => modeB f (twist q a) x ξ := by
  unfold modeB twist
  fun_prop

/-- The integrand of the averaged density. -/
theorem continuous_modeSum (f : Space d → ℝ) (Λ : Finset (Space (d + 1))) {M : ℕ}
    (c : Fin M → Space (d + 1) → ℂ) (x : Slot (d + 2)) :
    Continuous fun q => ∑ j, ‖∑ ξ ∈ Λ, modeB f (twist q (c j)) x ξ‖ ^ 2 :=
  continuous_finsetSum _ fun j _ =>
    (continuous_finsetSum _ fun ξ _ => continuous_modeB_twist f (c j) x ξ).norm.pow 2

theorem isFiniteMeasure_avgMeasure (hd : 1 ≤ d) {h ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4)
    (h0 : 0 < h) (h1 : h < 1) : IsFiniteMeasure (avgMeasure d h ρ) := by
  obtain ⟨C, hC⟩ := exists_avgMeasure_le hd hρ hρ'
  exact ⟨(hC h h0 h1).1.trans_lt ENNReal.coe_lt_top⟩

theorem integrable_modeSum (hd : 1 ≤ d) {h ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4)
    (h0 : 0 < h) (h1 : h < 1) (f : Space d → ℝ) (Λ : Finset (Space (d + 1))) {M : ℕ}
    (c : Fin M → Space (d + 1) → ℂ) (x : Slot (d + 2)) :
    Integrable (fun q => ∑ j, ‖∑ ξ ∈ Λ, modeB f (twist q (c j)) x ξ‖ ^ 2) (avgMeasure d h ρ) := by
  have := isFiniteMeasure_avgMeasure hd hρ hρ' h0 h1
  refine Integrable.of_bound (continuous_modeSum f Λ c x).aestronglyMeasurable
    (∑ j, (∑ ξ ∈ Λ, |gaussWeight f ‖tauOf x‖ (slopeVar x) ξ| * ‖c j ξ‖) ^ 2)
    (Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr with j _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => ?_)
  rw [norm_modeB, norm_twist]

/-- The atom of the angular measure. -/
theorem atom_le_integral {h ρ : ℝ} [IsFiniteMeasure (avgMeasure d h ρ)]
    (hbc : Measurable (bump (d + 1) h)) (hb0 : ∀ x, 0 ≤ bump (d + 1) h x)
    {F : Space (d + 1) × Space d → ℝ} (hF : Integrable F (avgMeasure d h ρ)) (hF0 : ∀ q, 0 ≤ F q)
    (hFm : Continuous F) :
    ∫ y, bump (d + 1) h y * F (y, 0) ≤ ∫ q, F q ∂(avgMeasure d h ρ) := by
  set μ : Measure (Space (d + 1)) :=
    volume.withDensity fun x => ENNReal.ofReal (bump (d + 1) h x) with hμ
  set ν : Measure (Space d) :=
    volume.withDensity fun a => ENNReal.ofReal (angularDensity d h ρ a) with hν
  have h1 : avgMeasure d h ρ = μ.prod (Measure.dirac 0) + μ.prod ν := by
    rw [avgMeasure, angularMeasure, Measure.prod_add]
  rw [h1] at hF ⊢
  rw [integral_add_measure hF.left_of_add_measure hF.right_of_add_measure]
  have h2 : ∫ q, F q ∂(μ.prod (Measure.dirac 0)) = ∫ y, bump (d + 1) h y * F (y, 0) := by
    rw [Measure.prod_dirac, integral_map (by fun_prop) hFm.aestronglyMeasurable, hμ,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (hb0 y)]
  rw [← h2]
  exact le_add_of_nonneg_right (integral_nonneg hF0)

/-- The translated wave as a trigonometric sum. -/
theorem sum_modeB_translate (f : Space d → ℝ) (Λ : Finset (Space (d + 1)))
    (c : Space (d + 1) → ℂ) (x : Slot (d + 2)) (y : Space (d + 1)) :
    ∑ ξ ∈ Λ, modeB f (twist (y, 0) c) x ξ =
      trigSum Λ (fun ξ => (gaussWeight f ‖tauOf x‖ (slopeVar x) ξ : ℂ) *
        (c ξ * cexp (-(I * (x (0, 0) * chartPhase f ξ : ℝ))))) (posPart (fiberPart x) - y) := by
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [modeB, twist, mul_assoc (c ξ), mul_assoc _ (c ξ * _), mul_assoc (c ξ), ← Complex.exp_add,
    ← Complex.exp_add]
  congr 3
  simp only [inner_zero_left, inner_sub_left]
  push_cast
  ring

theorem trigSum_eq_periodicWave (f : Space d → ℝ) (Λ : Finset (Space (d + 1)))
    (c : Space (d + 1) → ℂ) (T : ℝ) (X : Space (d + 1)) :
    trigSum Λ (fun ξ => c ξ * cexp (-(I * (T * chartPhase f ξ : ℝ)))) X =
      periodicWave (chartPhase f) Λ c T X := by
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

end Setup

end ReverseSquareKnapp
