-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Torus

/-! # Periodic convolutions: measurability and Young's inequality -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {n : ℕ}

/-- Jensen's inequality with a weight, for lower integrals. -/
theorem lintegral_weight_rpow_le_torusConv {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {w g : α → ℝ≥0∞}
    (hw : AEMeasurable w ν) (hg : AEMeasurable g ν) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ a, w a * g a ∂ν) ^ q ≤ (∫⁻ a, w a ∂ν) ^ (q - 1) * ∫⁻ a, w a * g a ^ q ∂ν := by
  have hq0 : 0 < q := by linarith
  have h1 : (0 : ℝ) ≤ 1 - 1 / q := by
    rw [sub_nonneg, div_le_one hq0]
    exact hq
  have h2 : (0 : ℝ) ≤ 1 / q := by positivity
  have h3 : ∀ a, w a * g a = w a ^ (1 - 1 / q) * (w a * g a ^ q) ^ (1 / q) := by
    intro a
    rw [ENNReal.mul_rpow_of_nonneg _ _ h2, ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne',
      ENNReal.rpow_one, ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ h1 h2, sub_add_cancel,
      ENNReal.rpow_one]
  have h4 := ENNReal.lintegral_mul_norm_pow_le hw (hw.mul (hg.pow_const q)) h1 h2 (by ring)
  calc (∫⁻ a, w a * g a ∂ν) ^ q = (∫⁻ a, w a ^ (1 - 1 / q) * (w a * g a ^ q) ^ (1 / q) ∂ν) ^ q := by
        simp only [← h3]
    _ ≤ ((∫⁻ a, w a ∂ν) ^ (1 - 1 / q) * (∫⁻ a, w a * g a ^ q ∂ν) ^ (1 / q)) ^ q :=
        ENNReal.rpow_le_rpow h4 hq0.le
    _ = (∫⁻ a, w a ∂ν) ^ (q - 1) * ∫⁻ a, w a * g a ^ q ∂ν := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq0.ne', ENNReal.rpow_one, sub_mul, one_mul,
          one_div_mul_cancel hq0.ne']

theorem setLIntegral_torusCell_add {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {F : Space n → ℝ≥0∞} (hF : LatticePeriodic O ℓ F) (y : Space n) :
    ∫⁻ x in torusCell O ℓ, F (x + y) = ∫⁻ x in torusCell O ℓ, F x := by
  have h1 : torusCell O ℓ = (fun x => x + y) ⁻¹' {x | x + -y ∈ torusCell O ℓ} := by
    ext x
    simp
  have h2 : ∫⁻ x in torusCell O ℓ, F (x + y) = ∫⁻ x in {x | x + -y ∈ torusCell O ℓ}, F x := by
    conv_lhs => rw [h1]
    exact (measurePreserving_add_right volume y).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight y) F _
  have h3 := isAddFundamentalDomain_torusCell O hℓ 0
  simp only [add_zero, ofPred_mem_eq] at h3
  rw [h2]
  refine (isAddFundamentalDomain_torusCell O hℓ (-y)).setLIntegral_eq h3 F ?_
  rintro ⟨_, k, rfl⟩ x
  rw [AddSubgroup.vadd_def, vadd_eq_add, add_comm]
  exact hF x k

section Conv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem latticePeriodic_torusConv {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} (k : Space n → ℂ)
    {F : Space n → E} (hF : LatticePeriodic O ℓ F) :
    LatticePeriodic O ℓ fun x => ∫ y, k y • F (x - y) := by
  intro x l
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [add_sub_right_comm, hF]

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]

theorem stronglyMeasurable_of_measurable_torusConv {F : Space n → E} (hF : Measurable F) :
    StronglyMeasurable F := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  exact hF.stronglyMeasurable

theorem stronglyMeasurable_torusConv {k : Space n → ℂ} (hk : Integrable k) {F : Space n → E}
    (hF : Measurable F) : StronglyMeasurable fun x => ∫ y, k y • F (x - y) := by
  obtain ⟨k', hk', hkk⟩ := hk.1
  have h : (fun x => ∫ y, k y • F (x - y)) = fun x => ∫ y, k' y • F (x - y) := by
    funext x
    refine integral_congr_ae ?_
    filter_upwards [hkk] with y hy
    rw [hy]
  rw [h]
  have hF' := stronglyMeasurable_of_measurable_torusConv hF
  exact StronglyMeasurable.integral_prod_right'
    (f := fun q : Space n × Space n => k' q.2 • F (q.1 - q.2))
    ((hk'.comp_measurable measurable_snd).smul
      (hF'.comp_measurable (measurable_fst.sub measurable_snd)))

theorem integrable_smul_torusConv {k : Space n → ℂ} (hk : Integrable k) {F : Space n → E}
    (hF : Measurable F) {B : ℝ} (hB : ∀ x, ‖F x‖ ≤ B) (x : Space n) :
    Integrable fun y => k y • F (x - y) := by
  refine Integrable.mono' (hk.norm.mul_const B) ?_ (ae_of_all _ fun y => ?_)
  · exact hk.1.smul ((stronglyMeasurable_of_measurable_torusConv hF).comp_measurable
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

omit [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_torusConv_le {k : Space n → ℂ} (hk : Integrable k) {F : Space n → E}
    {B : ℝ} (hB : ∀ x, ‖F x‖ ≤ B) (x : Space n) :
    ‖∫ y, k y • F (x - y)‖ ≤ (∫ y, ‖k y‖) * B := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hk.norm.mul_const B) (ae_of_all _ fun y => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

omit [FiniteDimensional ℂ E] in
/-- Young's inequality for lower integrals. -/
theorem lintegral_torusConv_rpow_le {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ}
    (hℓ : 0 < ℓ) {k : Space n → ℂ} (hk : Integrable k) {F : Space n → E} (hF : Measurable F)
    (hFp : LatticePeriodic O ℓ F) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x in torusCell O ℓ, ‖∫ y, k y • F (x - y)‖ₑ ^ p ≤
      (∫⁻ y, ‖k y‖ₑ) ^ p * ∫⁻ x in torusCell O ℓ, ‖F x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have hFe : Measurable fun x => ‖F x‖ₑ := hF.enorm
  have hkF : AEMeasurable (fun q : Space n × Space n => ‖k q.2‖ₑ * ‖F (q.1 - q.2)‖ₑ ^ p)
      ((volume.restrict (torusCell O ℓ)).prod volume) := by
    refine AEMeasurable.mul ?_ ?_
    · exact hk.1.enorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    · exact ((hFe.comp (measurable_fst.sub measurable_snd)).pow_const p).aemeasurable
  have hK : ∫⁻ y, ‖k y‖ₑ ≠ ⊤ := hk.2.ne
  calc ∫⁻ x in torusCell O ℓ, ‖∫ y, k y • F (x - y)‖ₑ ^ p
      ≤ ∫⁻ x in torusCell O ℓ, (∫⁻ y, ‖k y‖ₑ) ^ (p - 1) * ∫⁻ y, ‖k y‖ₑ * ‖F (x - y)‖ₑ ^ p := by
        refine lintegral_mono fun x => ?_
        refine le_trans (ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm _) hp0.le) ?_
        simp only [enorm_smul]
        exact lintegral_weight_rpow_le_torusConv hk.1.enorm
          (hFe.comp (measurable_const.sub measurable_id)).aemeasurable hp
    _ = (∫⁻ y, ‖k y‖ₑ) ^ (p - 1) * ∫⁻ y, ∫⁻ x in torusCell O ℓ, ‖k y‖ₑ * ‖F (x - y)‖ₑ ^ p := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hK),
          lintegral_lintegral_swap hkF]
    _ = (∫⁻ y, ‖k y‖ₑ) ^ (p - 1) * ∫⁻ y, ‖k y‖ₑ * ∫⁻ x in torusCell O ℓ, ‖F x‖ₑ ^ p := by
        congr 1
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul' _ _ enorm_ne_top]
        congr 1
        have h := setLIntegral_torusCell_add hℓ (O := O)
          (F := fun x => ‖F x‖ₑ ^ p) (fun x l => by simp only [hFp x l]) (-y)
        simpa only [← sub_eq_add_neg] using h
    _ = (∫⁻ y, ‖k y‖ₑ) ^ p * ∫⁻ x in torusCell O ℓ, ‖F x‖ₑ ^ p := by
        rw [lintegral_mul_const'' _ hk.1.enorm, ← mul_assoc]
        congr 1
        nth_rw 2 [← ENNReal.rpow_one (∫⁻ y, ‖k y‖ₑ)]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]

theorem isFiniteMeasure_torusCell (O : Space n ≃ₗᵢ[ℝ] Space n) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsFiniteMeasure (volume.restrict (torusCell O ℓ)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_torusCell O hℓ]; exact ENNReal.ofReal_lt_top⟩

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] in
/-- Integrals of powers of the norm of a bounded measurable function as lower integrals. -/
theorem ofReal_integral_norm_rpow_torusCell {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {F : Space n → E} (hF : StronglyMeasurable F) (hFb : ∃ B, ∀ x, ‖F x‖ ≤ B) {p : ℝ}
    (hp : 0 ≤ p) :
    ENNReal.ofReal (∫ x in torusCell O ℓ, ‖F x‖ ^ p) = ∫⁻ x in torusCell O ℓ, ‖F x‖ₑ ^ p := by
  obtain ⟨B, hB⟩ := hFb
  have := isFiniteMeasure_torusCell O hℓ
  have hm : Measurable fun x => ‖F x‖ ^ p := hF.norm.measurable.pow_const p
  rw [ofReal_integral_eq_lintegral_ofReal]
  · refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]
  · refine Integrable.mono' (integrable_const (B ^ p)) hm.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hB x) hp
  · exact ae_of_all _ fun x => by positivity

end Conv

end ReverseSquareKnapp
