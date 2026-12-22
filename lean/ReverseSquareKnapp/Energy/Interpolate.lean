-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.TorusConv

/-! # Interpolation between L² and L^∞ for periodic convolutions -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

theorem lintegral_layer_interpolate {p A : ℝ} (hp : 2 < p) (hA : 0 ≤ A) :
    ∫⁻ t in Ioi (0 : ℝ), (if t < A then ENNReal.ofReal (4 * t ^ (p - 3)) else 0) =
      ENNReal.ofReal (4 * (A ^ (p - 2) / (p - 2))) := by
  have h1 : (fun t : ℝ => if t < A then ENNReal.ofReal (4 * t ^ (p - 3)) else 0) =
      (Iio A).indicator fun t => ENNReal.ofReal (4 * t ^ (p - 3)) := by
    ext t
    simp [indicator_apply]
  have h2 : Iio A ∩ Ioi 0 = Ioo 0 A := by
    ext t
    simp [and_comm]
  have h3 : IntervalIntegrable (fun t : ℝ => t ^ (p - 3)) volume 0 A :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [h1, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, h2,
    setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_const_mul, ← intervalIntegral.integral_of_le hA,
      integral_rpow (Or.inl (by linarith))]
    have h4 : p - 3 + 1 = p - 2 := by ring
    rw [h4, Real.zero_rpow (by linarith), sub_zero]
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hA).1 h3).const_mul 4
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have := ht.1
    positivity

theorem integrable_norm_sq_interpolate {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} (hℓ : 0 < ℓ) {F : Space n → E} (hF : StronglyMeasurable F)
    {B : ℝ} (hB : ∀ x, ‖F x‖ ≤ B) :
    Integrable (fun x => ‖F x‖ ^ 2) (volume.restrict (torusCell O ℓ)) := by
  have := isFiniteMeasure_torusCell O hℓ
  refine Integrable.mono' (integrable_const (B ^ 2))
    (hF.norm.measurable.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hB x) 2

/-- The distribution function of a convolution. -/
theorem meas_lt_interpolate {n M : ℕ} {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} {k : Space n → ℂ}
    {D : ℝ} {F : Space n → EuclideanSpace ℂ (Fin M)} (hℓ : 0 < ℓ) (hk : Integrable k) (hD : 0 < D)
    (hkD : ∫ y, ‖k y‖ ≤ D)
    (hmul : ∀ ξ ∈ torusFrequencies O ℓ, ‖∫ y, k y * cexp (-(I * (⟪y, ξ⟫ : ℝ)))‖ ≤ 1)
    (hF : Measurable F) (hFb : ∃ B, ∀ x, ‖F x‖ ≤ B) (hFp : LatticePeriodic O ℓ F) {t : ℝ}
    (ht : 0 < t) :
    (volume.restrict (torusCell O ℓ)) {x | t < ‖∫ y, k y • F (x - y)‖} ≤
      ENNReal.ofReal (4 / t ^ 2) * ∫⁻ x in torusCell O ℓ,
        (if t < 2 * D * ‖F x‖ then ENNReal.ofReal (‖F x‖ ^ 2) else 0) := by
  classical
  obtain ⟨B, hB⟩ := hFb
  set S : Set (Space n) := {x | t < 2 * D * ‖F x‖} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const (hF.norm.const_mul _)
  set G := S.indicator F with hG
  set H := Sᶜ.indicator F with hH
  have hGm : Measurable G := hF.indicator hSm
  have hHm : Measurable H := hF.indicator hSm.compl
  have hGB : ∀ x, ‖G x‖ ≤ B := fun x => (norm_indicator_le_norm_self F x).trans (hB x)
  have hHB : ∀ x, ‖H x‖ ≤ t / (2 * D) := by
    intro x
    by_cases hx : x ∈ S
    · rw [hH, indicator_of_notMem (by simpa using hx), norm_zero]
      positivity
    · rw [hH, indicator_of_mem (by simpa using hx), le_div_iff₀ (by positivity), mul_comm]
      exact not_lt.1 hx
  have hGp : LatticePeriodic O ℓ G := by
    intro x l
    have h1 : x + latticeVec O ℓ l ∈ S ↔ x ∈ S := by
      simp only [hS, mem_ofPred_eq, hFp x l]
    simp only [hG, indicator_apply, h1, hFp x l]
  have hsplit : ∀ x, ∫ y, k y • F (x - y) = (∫ y, k y • G (x - y)) + ∫ y, k y • H (x - y) := by
    intro x
    rw [← integral_add (integrable_smul_torusConv hk hGm hGB x)
      (integrable_smul_torusConv hk hHm hHB x)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    rw [← smul_add, hG, hH, indicator_self_add_compl_apply]
  have hsub : {x | t < ‖∫ y, k y • F (x - y)‖} ⊆
      {x | ENNReal.ofReal ((t / 2) ^ 2) ≤ ENNReal.ofReal (‖∫ y, k y • G (x - y)‖ ^ 2)} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 2)
    have h1 := norm_torusConv_le hk hHB x
    have h2 : (∫ y, ‖k y‖) * (t / (2 * D)) ≤ t / 2 := by
      calc (∫ y, ‖k y‖) * (t / (2 * D)) ≤ D * (t / (2 * D)) := by gcongr
        _ = t / 2 := by field_simp
    have h3 := norm_add_le (∫ y, k y • G (x - y)) (∫ y, k y • H (x - y))
    rw [← hsplit x] at h3
    linarith
  have hTG := stronglyMeasurable_torusConv hk hGm
  have h4 : ∫⁻ x in torusCell O ℓ, ENNReal.ofReal (‖∫ y, k y • G (x - y)‖ ^ 2) ≤
      ∫⁻ x in torusCell O ℓ, (if t < 2 * D * ‖F x‖ then ENNReal.ofReal (‖F x‖ ^ 2) else 0) := by
    have h5 := integral_conv_sq_le hℓ hk hmul hGm ⟨B, hGB⟩ hGp
    rw [one_pow, one_mul] at h5
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_norm_sq_interpolate hℓ hTG (norm_torusConv_le hk hGB))
      (ae_of_all _ fun x => by positivity)]
    refine (ENNReal.ofReal_le_ofReal h5).trans (le_of_eq ?_)
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_interpolate hℓ
      (stronglyMeasurable_of_measurable_torusConv hGm) hGB) (ae_of_all _ fun x => by positivity)]
    refine lintegral_congr fun x => ?_
    by_cases hx : t < 2 * D * ‖F x‖
    · rw [hG, indicator_of_mem (show x ∈ S from hx), ite_eq_left hx]
    · rw [hG, indicator_of_notMem (show x ∉ S from hx), ite_eq_right hx]
      simp
  have h6 := (mul_meas_ge_le_lintegral (μ := volume.restrict (torusCell O ℓ))
    (hTG.norm.measurable.pow_const 2).ennreal_ofReal (ENNReal.ofReal ((t / 2) ^ 2))).trans h4
  have h7 : ENNReal.ofReal (4 / t ^ 2) * ENNReal.ofReal ((t / 2) ^ 2) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    congr 1
    field_simp
    norm_num
  calc _ ≤ _ := measure_mono hsub
    _ = ENNReal.ofReal (4 / t ^ 2) * (ENNReal.ofReal ((t / 2) ^ 2) * _) := by
      rw [← mul_assoc, h7, one_mul]
    _ ≤ _ := by gcongr

/-- Interpolation for lower integrals. -/
theorem lintegral_conv_interpolate {p : ℝ} (hp : 2 < p) {n M : ℕ} {O : Space n ≃ₗᵢ[ℝ] Space n}
    {ℓ : ℝ} {k : Space n → ℂ}
    {D : ℝ} {F : Space n → EuclideanSpace ℂ (Fin M)} (hℓ : 0 < ℓ) (hk : Integrable k) (hD : 0 < D)
    (hkD : ∫ y, ‖k y‖ ≤ D)
    (hmul : ∀ ξ ∈ torusFrequencies O ℓ, ‖∫ y, k y * cexp (-(I * (⟪y, ξ⟫ : ℝ)))‖ ≤ 1)
    (hF : Measurable F) (hFb : ∃ B, ∀ x, ‖F x‖ ≤ B) (hFp : LatticePeriodic O ℓ F) :
    ∫⁻ x in torusCell O ℓ, ENNReal.ofReal (‖∫ y, k y • F (x - y)‖ ^ p) ≤
      ENNReal.ofReal (p * (4 / (p - 2) * 2 ^ (p - 2)) * D ^ (p - 2)) *
        ∫⁻ x in torusCell O ℓ, ENNReal.ofReal (‖F x‖ ^ p) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  set μ := volume.restrict (torusCell O ℓ) with hμ
  have hTF := stronglyMeasurable_torusConv hk hF
  have hm : Measurable (Function.uncurry fun (t : ℝ) (x : Space n) =>
      (if t < 2 * D * ‖F x‖ then ENNReal.ofReal (4 * t ^ (p - 3)) else 0) *
        ENNReal.ofReal (‖F x‖ ^ 2)) := by
    have hF2 : Measurable fun q : ℝ × Space n => ‖F q.2‖ := (hF.comp measurable_snd).norm
    refine Measurable.mul (Measurable.ite ?_ ?_ measurable_const) ?_
    · exact measurableSet_lt measurable_fst (hF2.const_mul _)
    · exact ((measurable_fst.pow_const _).const_mul _).ennreal_ofReal
    · exact (hF2.pow_const 2).ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal (‖∫ y, k y • F (x - y)‖ ^ p) ∂μ
      = ENNReal.ofReal p * ∫⁻ t in Ioi 0, μ {x | t < ‖∫ y, k y • F (x - y)‖} *
          ENNReal.ofReal (t ^ (p - 1)) :=
        lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ fun x => norm_nonneg _)
          hTF.norm.measurable.aemeasurable hp0
    _ ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x,
          (if t < 2 * D * ‖F x‖ then ENNReal.ofReal (4 * t ^ (p - 3)) else 0) *
            ENNReal.ofReal (‖F x‖ ^ 2) ∂μ := by
        gcongr ENNReal.ofReal p * ?_
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        have ht : 0 < t := ht
        refine (mul_le_mul_left (meas_lt_interpolate hℓ hk hD hkD hmul hF hFb hFp ht) _).trans
          (le_of_eq ?_)
        rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        have h1 : 4 / t ^ 2 * t ^ (p - 1) = 4 * t ^ (p - 3) := by
          have h2 : t ^ (p - 1) = t ^ (p - 3) * t ^ 2 := by
            rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]
            congr 1
            push_cast
            ring
          rw [h2]
          field_simp
        rw [h1]
        split_ifs <;> simp
    _ = ENNReal.ofReal p * ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ),
          (if t < 2 * D * ‖F x‖ then ENNReal.ofReal (4 * t ^ (p - 3)) else 0) *
            ENNReal.ofReal (‖F x‖ ^ 2)) ∂μ := by
        rw [lintegral_lintegral_swap hm.aemeasurable]
    _ = ENNReal.ofReal p * ∫⁻ x, ENNReal.ofReal (4 / (p - 2) * 2 ^ (p - 2) * D ^ (p - 2)) *
          ENNReal.ofReal (‖F x‖ ^ p) ∂μ := by
        congr 1
        refine lintegral_congr fun x => ?_
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          lintegral_layer_interpolate hp (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h3 : ‖F x‖ ^ p = ‖F x‖ ^ (p - 2) * ‖F x‖ ^ 2 := by
          rw [← Real.rpow_natCast (‖F x‖) 2, ← Real.rpow_add_of_nonneg (norm_nonneg _) hp2.le
            (by positivity)]
          congr 1
          push_cast
          ring
        rw [h3, Real.mul_rpow (by positivity) (norm_nonneg _), Real.mul_rpow (by positivity) hD.le]
        ring
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul hp0.le]
        congr 2
        ring

/-- Interpolation between `L²` and `L^∞` for a convolution with values in `ℂᴹ`. -/
theorem integral_conv_interpolate {p : ℝ} (hp : 2 < p) : ∃ C : ℝ, 0 < C ∧ ∀ {n M : ℕ}
    {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} {k : Space n → ℂ} {D : ℝ}
    {F : Space n → EuclideanSpace ℂ (Fin M)}, 0 < ℓ → Integrable k → 0 < D → ∫ y, ‖k y‖ ≤ D →
    (∀ ξ ∈ torusFrequencies O ℓ, ‖∫ y, k y * cexp (-(I * (⟪y, ξ⟫ : ℝ)))‖ ≤ 1) →
    Measurable F → (∃ B, ∀ x, ‖F x‖ ≤ B) → LatticePeriodic O ℓ F →
    ∫ x in torusCell O ℓ, ‖∫ y, k y • F (x - y)‖ ^ p ≤
      C * D ^ (p - 2) * ∫ x in torusCell O ℓ, ‖F x‖ ^ p := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  refine ⟨p * (4 / (p - 2) * 2 ^ (p - 2)), by positivity, ?_⟩
  intro n M O ℓ k D F hℓ hk hD hkD hmul hF hFb hFp
  have h1 := lintegral_conv_interpolate hp hℓ hk hD hkD hmul hF hFb hFp
  obtain ⟨B, hB⟩ := id hFb
  have h2 : 0 ≤ ∫ x in torusCell O ℓ, ‖F x‖ ^ p :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  simp only [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm] at h1
  rw [← ofReal_integral_norm_rpow_torusCell hℓ (stronglyMeasurable_torusConv hk hF)
      ⟨_, norm_torusConv_le hk hB⟩ hp0.le,
    ← ofReal_integral_norm_rpow_torusCell hℓ (stronglyMeasurable_of_measurable_torusConv hF) hFb
      hp0.le, ← ENNReal.ofReal_mul (by positivity)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

end ReverseSquareKnapp
