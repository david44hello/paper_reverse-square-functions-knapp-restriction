-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.TorusConv.Young

/-! # Parseval's identity on the cell and the `L²` bound of a scalar convolution -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion Pointwise

variable {n : ℕ}

/-- The integral over the unit cube, rescaled to the cell. -/
theorem integral_unitCube_torusConv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : Space n ≃ₗᵢ[ℝ] Space n) {ℓ : ℝ} (hℓ : 0 < ℓ) (G : Space n → E) :
    ∫ x in {x : Fin n → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)},
      G (O (ℓ • WithLp.toLp 2 x)) = (ℓ ^ n)⁻¹ • ∫ x in torusCell O ℓ, G x := by
  have h1 : {x : Fin n → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)}
      =ᵐ[volume] pi univ fun i : Fin n => Ico (0 : ℝ) 1 := by
    have h2 : {x : Fin n → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)} =
        pi univ fun i : Fin n => Ioc (0 : ℝ) 1 := by
      ext x
      simp
    rw [h2]
    exact (Measure.univ_pi_Ioc_ae_eq_Icc (f := fun _ : Fin n => (0 : ℝ)) (g := fun _ => 1)).trans
      (Measure.univ_pi_Ico_ae_eq_Icc (f := fun _ : Fin n => (0 : ℝ)) (g := fun _ => 1)).symm
  have h3 : (pi univ fun i : Fin n => Ico (0 : ℝ) 1) =
      WithLp.toLp 2 ⁻¹' ((fun x : Space n => ℓ • x) ⁻¹' (FreePer.cell n ℓ)) := by
    ext x
    simp [FreePer.cell, hℓ, mul_nonneg_iff_of_pos_left, mul_lt_iff_lt_one_right]
  have h4 : ℓ • ((fun x : Space n => ℓ • x) ⁻¹' (FreePer.cell n ℓ)) = FreePer.cell n ℓ := by
    rw [Set.preimage_smul₀ hℓ.ne', smul_inv_smul₀ hℓ.ne']
  rw [setIntegral_congr_set h1, h3,
    (PiLp.volume_preserving_toLp (Fin n)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding (fun y => G (O (ℓ • y))) _,
    Measure.setIntegral_comp_smul_of_pos volume (fun y => G (O y)) _ hℓ, h4,
    finrank_euclideanSpace_fin, torusCell_eq_preimage]
  congr 1
  have h5 := O.measurePreserving.setIntegral_preimage_emb
      O.toHomeomorph.measurableEmbedding G (O.symm ⁻¹' FreePer.cell n ℓ)
  rw [← h5]
  congr 2
  ext x
  simp

attribute [local instance] instMeasureSpaceUnitAddCircle

theorem isProbabilityMeasure_circle_torusConv :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The point of the space over a point of the unit torus. -/
noncomputable def torusPoint (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) (θ : UnitAddTorus (Fin n)) :
    Space n :=
  O (ℓ • WithLp.toLp 2 (UnitAddTorus.measurableEquivPiIoc (0 : Fin n → ℝ) θ).1)

theorem measurable_torusPoint (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) :
    Measurable (torusPoint O ℓ) := by
  have h1 : Measurable fun x : Fin n → ℝ => O (ℓ • (WithLp.toLp 2 x : Space n)) :=
    O.continuous.measurable.comp
      ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.const_smul ℓ)
  exact h1.comp (measurable_subtype_coe.comp
    (UnitAddTorus.measurableEquivPiIoc (0 : Fin n → ℝ)).measurable)

theorem torusPoint_coe (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Ioc ((0 : Fin n → ℝ) i) ((0 : Fin n → ℝ) i + 1)) :
    torusPoint O ℓ (fun i => (x i : UnitAddCircle)) = O (ℓ • WithLp.toLp 2 x) := by
  have h := (UnitAddTorus.measurableEquivPiIoc (0 : Fin n → ℝ)).apply_symm_apply ⟨x, hx⟩
  rw [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] at h
  rw [torusPoint, h]

theorem integral_torusPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : Space n ≃ₗᵢ[ℝ] Space n) {ℓ : ℝ} (hℓ : 0 < ℓ) (G : Space n → E) :
    ∫ θ, G (torusPoint O ℓ θ) = (ℓ ^ n)⁻¹ • ∫ x in torusCell O ℓ, G x := by
  rw [UnitAddTorus.integral_preimage _ (0 : Fin n → ℝ), ← integral_unitCube_torusConv O hℓ]
  refine setIntegral_congr_fun ?_ fun x hx => ?_
  · exact MeasurableSet.univ_pi' fun i => measurableSet_Ioc
  · rw [torusPoint_coe O ℓ hx]

/-- The frequency with index `m`. -/
noncomputable def torusFreq (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) (m : Fin n → ℤ) : Space n :=
  O (WithLp.toLp 2 fun i => 2 * Real.pi * m i / ℓ)

theorem torusFreq_mem (O : Space n ≃ₗᵢ[ℝ] Space n) (ℓ : ℝ) (m : Fin n → ℤ) :
    torusFreq O ℓ m ∈ torusFrequencies O ℓ := ⟨m, rfl⟩

theorem mFourier_neg_eq_torusConv (O : Space n ≃ₗᵢ[ℝ] Space n) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (m : Fin n → ℤ) (θ : UnitAddTorus (Fin n)) :
    UnitAddTorus.mFourier (-m) θ =
      cexp (-(I * (⟪torusPoint O ℓ θ, torusFreq O ℓ m⟫ : ℝ))) := by
  obtain ⟨x, hx⟩ := (UnitAddTorus.measurableEquivPiIoc (0 : Fin n → ℝ)).symm.surjective θ
  obtain ⟨x, hx'⟩ := x
  rw [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] at hx
  subst hx
  rw [torusPoint_coe O ℓ hx', torusFreq, O.inner_map_map, real_inner_smul_left, PiLp.inner_apply]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Pi.neg_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hℓ' : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  field_simp

/-- Parseval on the cell for bounded measurable functions. -/
theorem hasSum_sq_coeff_torusConv (O : Space n ≃ₗᵢ[ℝ] Space n) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {f : Space n → ℂ} (hf : Measurable f) (hfb : ∃ B, ∀ x, ‖f x‖ ≤ B) :
    HasSum (fun m : Fin n → ℤ => ‖(ℓ ^ n)⁻¹ • ∫ x in torusCell O ℓ,
        cexp (-(I * (⟪x, torusFreq O ℓ m⟫ : ℝ))) * f x‖ ^ 2)
      ((ℓ ^ n)⁻¹ • ∫ x in torusCell O ℓ, ‖f x‖ ^ 2) := by
  obtain ⟨B, hB⟩ := hfb
  have := isProbabilityMeasure_circle_torusConv
  have h1 : MemLp (fun θ => f (torusPoint O ℓ θ)) 2 (volume : Measure (UnitAddTorus (Fin n))) :=
    MemLp.of_bound (hf.comp (measurable_torusPoint O ℓ)).aestronglyMeasurable B
      (ae_of_all _ fun θ => hB _)
  have h2 := UnitAddTorus.hasSum_sq_mFourierCoeff h1.toLp
  have h3 : ∫ θ, ‖h1.toLp (fun θ => f (torusPoint O ℓ θ)) θ‖ ^ 2 =
      (ℓ ^ n)⁻¹ • ∫ x in torusCell O ℓ, ‖f x‖ ^ 2 := by
    rw [← integral_torusPoint O hℓ fun x => ‖f x‖ ^ 2]
    refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp] with θ hθ
    rw [hθ]
  rw [h3] at h2
  refine h2.congr_fun fun m => ?_
  congr 2
  rw [← integral_torusPoint O hℓ fun x => cexp (-(I * (⟪x, torusFreq O ℓ m⟫ : ℝ))) * f x,
    UnitAddTorus.mFourierCoeff]
  refine integral_congr_ae ?_
  filter_upwards [h1.coeFn_toLp] with θ hθ
  rw [hθ, mFourier_neg_eq_torusConv O hℓ, smul_eq_mul]

/-- The Fourier coefficients of a convolution. -/
theorem coeff_torusConv {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {k : Space n → ℂ} (hk : Integrable k) {f : Space n → ℂ} (hf : Measurable f)
    (hfb : ∃ B, ∀ x, ‖f x‖ ≤ B) (hfp : LatticePeriodic O ℓ f) {ξ : Space n}
    (hξ : ξ ∈ torusFrequencies O ℓ) :
    ∫ x in torusCell O ℓ, cexp (-(I * (⟪x, ξ⟫ : ℝ))) * ∫ y, k y • f (x - y) =
      (∫ y, k y * cexp (-(I * (⟪y, ξ⟫ : ℝ)))) *
        ∫ x in torusCell O ℓ, cexp (-(I * (⟪x, ξ⟫ : ℝ))) * f x := by
  obtain ⟨B, hB⟩ := hfb
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have := isFiniteMeasure_torusCell O hℓ
  have he : ∀ x : Space n, ‖cexp (-(I * (⟪x, ξ⟫ : ℝ)))‖ = 1 := by
    intro x
    rw [show -(I * ((⟪x, ξ⟫ : ℝ) : ℂ)) = ((-⟪x, ξ⟫ : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hec : Continuous fun x : Space n => cexp (-(I * (⟪x, ξ⟫ : ℝ))) := by fun_prop
  have hper : LatticePeriodic O ℓ fun x => cexp (-(I * (⟪x, ξ⟫ : ℝ))) * f x := by
    intro x l
    have h1 := latticePeriodic_character hℓ hξ x l
    simp only at h1
    simp only [Complex.exp_neg, h1, hfp x l]
  have hint : Integrable (Function.uncurry fun x y : Space n =>
      cexp (-(I * (⟪x, ξ⟫ : ℝ))) * (k y • f (x - y)))
      ((volume.restrict (torusCell O ℓ)).prod volume) := by
    refine Integrable.mono' ((hk.norm.comp_snd (volume.restrict (torusCell O ℓ))).mul_const B) ?_
      (ae_of_all _ fun q => ?_)
    · have h1 : AEStronglyMeasurable (fun q : Space n × Space n => k q.2)
          ((volume.restrict (torusCell O ℓ)).prod volume) :=
        hk.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have h2 : AEStronglyMeasurable (fun q : Space n × Space n => f (q.1 - q.2))
          ((volume.restrict (torusCell O ℓ)).prod volume) :=
        (hf.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      exact (hec.measurable.comp measurable_fst).aestronglyMeasurable.mul (h1.smul h2)
    · simp only [Function.uncurry]
      rw [norm_mul, he, one_mul, norm_smul]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  calc ∫ x in torusCell O ℓ, cexp (-(I * (⟪x, ξ⟫ : ℝ))) * ∫ y, k y • f (x - y)
      = ∫ x in torusCell O ℓ, ∫ y, cexp (-(I * (⟪x, ξ⟫ : ℝ))) * (k y • f (x - y)) := by
        simp only [integral_const_mul]
    _ = ∫ y, ∫ x in torusCell O ℓ, cexp (-(I * (⟪x, ξ⟫ : ℝ))) * (k y • f (x - y)) :=
        integral_integral_swap hint
    _ = ∫ y, (k y * cexp (-(I * (⟪y, ξ⟫ : ℝ)))) *
          ∫ x in torusCell O ℓ, cexp (-(I * (⟪x, ξ⟫ : ℝ))) * f x := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only
        rw [← setIntegral_torusCell_add_general hℓ hper (-y), ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [← sub_eq_add_neg, smul_eq_mul, inner_sub_left]
        have h2 : cexp (-(I * (⟪x, ξ⟫ : ℝ))) =
            cexp (-(I * (⟪y, ξ⟫ : ℝ))) * cexp (-(I * ((⟪x, ξ⟫ - ⟪y, ξ⟫ : ℝ) : ℂ))) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [h2]
        ring
    _ = _ := integral_mul_const _ _

/-- The scalar `L²` bound. -/
theorem integral_conv_sq_le_scalar {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {k : Space n → ℂ} (hk : Integrable k) {B : ℝ}
    (hB : ∀ ξ ∈ torusFrequencies O ℓ, ‖∫ y, k y * cexp (-(I * (⟪y, ξ⟫ : ℝ)))‖ ≤ B)
    {f : Space n → ℂ} (hf : Measurable f) (hfb : ∃ B, ∀ x, ‖f x‖ ≤ B)
    (hfp : LatticePeriodic O ℓ f) :
    ∫ x in torusCell O ℓ, ‖∫ y, k y • f (x - y)‖ ^ 2 ≤
      B ^ 2 * ∫ x in torusCell O ℓ, ‖f x‖ ^ 2 := by
  obtain ⟨A, hA⟩ := id hfb
  have h1 := hasSum_sq_coeff_torusConv O hℓ (stronglyMeasurable_torusConv hk hf).measurable
    ⟨_, norm_torusConv_le hk hA⟩
  have h2 := (hasSum_sq_coeff_torusConv O hℓ hf hfb).mul_left (B ^ 2)
  have h3 := hasSum_le (fun m => ?_) h1 h2
  · have h4 : 0 < (ℓ ^ n)⁻¹ := by positivity
    rw [smul_eq_mul, smul_eq_mul, mul_left_comm] at h3
    exact le_of_mul_le_mul_left h3 h4
  · rw [coeff_torusConv hℓ hk hf hfb hfp (torusFreq_mem O ℓ m), ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_smul, norm_smul, norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_right (hB _ (torusFreq_mem O ℓ m)) (by positivity)

end ReverseSquareKnapp
