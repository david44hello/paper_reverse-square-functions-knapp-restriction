-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Chart

/-! # The first moment of the angular measure -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-- The rescaled weight without the scale. -/
noncomputable def radialWeight (d : ℕ) (ρ : ℝ) (b : Space d) : ℝ :=
  ‖b‖ ^ (-((d : ℝ) - ρ)) * (1 + ‖b‖ ^ 2) ^ (-2 : ℝ)

theorem radialWeight_nonneg (d : ℕ) (ρ : ℝ) (b : Space d) : 0 ≤ radialWeight d ρ b := by
  unfold radialWeight
  positivity

theorem integrableOn_radial_angularInput {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) :
    IntegrableOn (fun y : ℝ => y ^ (ρ - 1) * (1 + y ^ 2) ^ (-2 : ℝ)) (Ioi 0) := by
  have hm : Measurable fun y : ℝ => y ^ (ρ - 1) * (1 + y ^ 2) ^ (-2 : ℝ) := by
    fun_prop
  have h1 : IntegrableOn (fun y : ℝ => y ^ (ρ - 1)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have h2 : IntegrableOn (fun y : ℝ => y ^ (ρ - 5)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono' h1 hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy0 : 0 < y := hy.1
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_of_le_one_right (by positivity) ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by norm_num)
  · refine Integrable.mono' h2 hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy1 : 1 < y := hy
    have hy0 : 0 < y := by linarith
    rw [Real.norm_of_nonneg (by positivity)]
    have h3 : (1 + y ^ 2) ^ (-2 : ℝ) ≤ (y ^ 2) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have h4 : (y ^ 2) ^ (-2 : ℝ) = y ^ (-4 : ℝ) := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy0.le]
      norm_num
    calc y ^ (ρ - 1) * (1 + y ^ 2) ^ (-2 : ℝ) ≤ y ^ (ρ - 1) * y ^ (-4 : ℝ) := by
          rw [← h4]
          gcongr
      _ = y ^ (ρ - 5) := by
          rw [← Real.rpow_add hy0]
          congr 1
          ring

theorem integrable_radialWeight {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) :
    Integrable (radialWeight d ρ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h := (integrable_fun_norm_addHaar (volume : Measure (Space d))
    (f := fun y : ℝ => y ^ (-((d : ℝ) - ρ)) * (1 + y ^ 2) ^ (-2 : ℝ))).2 ?_
  · exact h
  rw [finrank_euclideanSpace_fin]
  refine (integrableOn_radial_angularInput hρ hρ').congr_fun ?_ measurableSet_Ioi
  intro y hy
  have hy0 : 0 < y := hy
  simp only [smul_eq_mul]
  rw [← mul_assoc, ← Real.rpow_natCast y (d - 1), ← Real.rpow_add hy0]
  congr 2
  rw [Nat.cast_sub hd]
  push_cast
  ring

theorem angularDensity_nonneg_angularInput (d : ℕ) (h ρ : ℝ) (a : Space d) :
    0 ≤ angularDensity d h ρ a := by
  unfold angularDensity
  positivity

theorem measurable_angularDensity_angularInput (d : ℕ) (h ρ : ℝ) :
    Measurable (angularDensity d h ρ) := by
  unfold angularDensity
  fun_prop

/-- The density times `1 + |a|` is bounded by the rescaled weight. -/
theorem weight_mul_angularDensity_le {d : ℕ} (hd : 1 ≤ d) {ρ h : ℝ} (hρ' : ρ < 1 / 4) (hh : 0 < h)
    {a : Space d} (ha : a ≠ 0) :
    (1 + ‖a‖) * angularDensity d h ρ a ≤
      2 * (h ^ 2) ^ ((d : ℝ) - ρ) * radialWeight d ρ (h ^ 2 • a) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h1 : 1 + ‖a‖ ≤ 2 * (1 + ‖a‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have h2 : 1 ≤ √(1 + ‖a‖ ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
    have h3 : ‖a‖ ≤ √(1 + ‖a‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    linarith
  have h4 : (1 + ‖a‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ‖a‖ ^ 2) ^ (-(((d : ℝ) + 1 - ρ) / 2)) ≤
      ‖a‖ ^ (-((d : ℝ) - ρ)) := by
    rw [← Real.rpow_add (by positivity)]
    have h5 : (1 / 2 : ℝ) + -(((d : ℝ) + 1 - ρ) / 2) = -((d : ℝ) - ρ) / 2 := by ring
    rw [h5]
    calc (1 + ‖a‖ ^ 2) ^ (-((d : ℝ) - ρ) / 2) ≤ (‖a‖ ^ 2) ^ (-((d : ℝ) - ρ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = ‖a‖ ^ (-((d : ℝ) - ρ)) := by
          rw [← Real.rpow_natCast ‖a‖ 2, ← Real.rpow_mul ha0.le]
          congr 1
          push_cast
          ring
  have h6 : (h ^ 2) ^ ((d : ℝ) - ρ) * ‖h ^ 2 • a‖ ^ (-((d : ℝ) - ρ)) = ‖a‖ ^ (-((d : ℝ) - ρ)) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity) ha0.le,
      ← mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul]
  have h7 : 0 ≤ (1 + ‖h ^ 2 • a‖ ^ 2) ^ (-2 : ℝ) := by positivity
  calc (1 + ‖a‖) * angularDensity d h ρ a
      ≤ 2 * (1 + ‖a‖ ^ 2) ^ (1 / 2 : ℝ) * angularDensity d h ρ a :=
        mul_le_mul_of_nonneg_right h1 (angularDensity_nonneg_angularInput _ _ _ _)
    _ = 2 * (((1 + ‖a‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ‖a‖ ^ 2) ^ (-(((d : ℝ) + 1 - ρ) / 2))) *
          (1 + ‖h ^ 2 • a‖ ^ 2) ^ (-2 : ℝ)) := by
        unfold angularDensity
        ring
    _ ≤ 2 * (‖a‖ ^ (-((d : ℝ) - ρ)) * (1 + ‖h ^ 2 • a‖ ^ 2) ^ (-2 : ℝ)) := by gcongr
    _ = _ := by
        rw [← h6]
        unfold radialWeight
        ring

/-- The integral of `1 + |a|` against the angular measure is at most `C h^{-2ρ}`. -/
theorem exists_lintegral_weight_angularMeasure {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 4) : ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h < 1 →
      ∫⁻ a, ENNReal.ofReal (1 + ‖a‖) ∂(angularMeasure d h ρ) ≤
        ENNReal.ofReal (C * h ^ (-(2 * ρ))) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set K := ∫ b, radialWeight d ρ b with hK
  have hK0 : 0 ≤ K := integral_nonneg fun b => radialWeight_nonneg d ρ b
  refine ⟨1 + 2 * K, by positivity, fun h hh hh1 => ?_⟩
  have hm : Measurable fun a : Space d => ENNReal.ofReal (1 + ‖a‖) := by fun_prop
  have hdm : Measurable fun a : Space d => ENNReal.ofReal (angularDensity d h ρ a) :=
    (measurable_angularDensity_angularInput d h ρ).ennreal_ofReal
  have hh2 : (0 : ℝ) < h ^ 2 := by positivity
  have hint : Integrable fun a : Space d =>
      2 * (h ^ 2) ^ ((d : ℝ) - ρ) * radialWeight d ρ (h ^ 2 • a) :=
    ((integrable_radialWeight hd hρ hρ').comp_smul hh2.ne').const_mul _
  have h1 : ∫⁻ a, ENNReal.ofReal (angularDensity d h ρ a) * ENNReal.ofReal (1 + ‖a‖) ≤
      ENNReal.ofReal (2 * K * h ^ (-(2 * ρ))) := by
    calc ∫⁻ a, ENNReal.ofReal (angularDensity d h ρ a) * ENNReal.ofReal (1 + ‖a‖)
        ≤ ∫⁻ a : Space d, ENNReal.ofReal
            (2 * (h ^ 2) ^ ((d : ℝ) - ρ) * radialWeight d ρ (h ^ 2 • a)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : Space d))] with a ha
          rw [← ENNReal.ofReal_mul (angularDensity_nonneg_angularInput _ _ _ _), mul_comm]
          exact ENNReal.ofReal_le_ofReal
            (weight_mul_angularDensity_le hd hρ' hh (by simpa using ha))
      _ = ENNReal.ofReal (2 * (h ^ 2) ^ ((d : ℝ) - ρ) * (((h ^ 2) ^ d)⁻¹ * K)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun a =>
            mul_nonneg (by positivity) (radialWeight_nonneg _ _ _)), integral_const_mul,
            Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hh2.le), finrank_euclideanSpace_fin,
            smul_eq_mul]
      _ = ENNReal.ofReal (2 * K * h ^ (-(2 * ρ))) := by
          congr 1
          have h2 : (h ^ 2) ^ ((d : ℝ) - ρ) = (h ^ 2) ^ d * h ^ (-(2 * ρ)) := by
            rw [sub_eq_add_neg, Real.rpow_add hh2, Real.rpow_natCast, ← Real.rpow_natCast h 2,
              ← Real.rpow_mul hh.le]
            congr 2
            push_cast
            ring
          rw [h2]
          field_simp
  have h3 : 1 ≤ h ^ (-(2 * ρ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh1.le (by linarith)
  rw [angularMeasure, lintegral_add_measure, lintegral_dirac' _ hm,
    lintegral_withDensity_eq_lintegral_mul _ hdm hm]
  simp only [norm_zero, add_zero, Pi.mul_apply]
  refine (add_le_add_right h1 _).trans ?_
  rw [← ENNReal.ofReal_add zero_le_one (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [add_mul, one_mul]
  linarith

end ReverseSquareKnapp
