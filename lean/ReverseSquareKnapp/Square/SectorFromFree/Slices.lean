-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Proofs.Prelude
public import ReverseSquareKnapp.Defs.SquareFunction

/-! # Time slices of space-time functions and the reproducing formula -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap

variable {n : ℕ}

/-! ### Slices -/

theorem hasTemperateGrowth_toLp_left (s : ℝ) :
    (fun x : Space n => WithLp.toLp 2 (x, s)).HasTemperateGrowth := by
  have h : (fun x : Space n => WithLp.toLp 2 (x, s)) = fun x =>
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (Space n) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ (Space n) ℝ)) x + WithLp.toLp 2 (0, s) := by
    funext x
    simp [← WithLp.toLp_add]
  rw [h]
  exact (ContinuousLinearMap.hasTemperateGrowth _).add (Function.HasTemperateGrowth.const _)

theorem hasTemperateGrowth_toLp_right (η : Space n) :
    (fun s : ℝ => WithLp.toLp 2 (η, s)).HasTemperateGrowth := by
  have h : (fun s : ℝ => WithLp.toLp 2 (η, s)) = fun s =>
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (Space n) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ (Space n) ℝ)) s + WithLp.toLp 2 (η, 0) := by
    funext x
    simp [← WithLp.toLp_add]
  rw [h]
  exact (ContinuousLinearMap.hasTemperateGrowth _).add (Function.HasTemperateGrowth.const _)

/-- The time slice `g(·, s)`. -/
noncomputable def sliceX (g : 𝓢(WithLp 2 (Space n × ℝ), ℂ)) (s : ℝ) : 𝓢(Space n, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (K := 1) (hasTemperateGrowth_toLp_left s)
    (AntilipschitzWith.of_le_mul_dist fun x y => by
      rw [NNReal.coe_one, one_mul]
      exact WithLp.dist_fst_le (WithLp.toLp 2 (x, s)) (WithLp.toLp 2 (y, s))) g

/-- The restriction to a line in the last direction. -/
noncomputable def sliceT (g : 𝓢(WithLp 2 (Space n × ℝ), ℂ)) (η : Space n) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (K := 1) (hasTemperateGrowth_toLp_right η)
    (AntilipschitzWith.of_le_mul_dist fun x y => by
      rw [NNReal.coe_one, one_mul]
      exact WithLp.dist_snd_le (WithLp.toLp 2 (η, x)) (WithLp.toLp 2 (η, y))) g

@[simp] theorem sliceX_apply (g : 𝓢(WithLp 2 (Space n × ℝ), ℂ)) (s : ℝ) (x : Space n) :
    sliceX g s x = g (WithLp.toLp 2 (x, s)) := rfl

@[simp] theorem sliceT_apply (g : 𝓢(WithLp 2 (Space n × ℝ), ℂ)) (η : Space n) (s : ℝ) :
    sliceT g η s = g (WithLp.toLp 2 (η, s)) := rfl

theorem continuous_slice (g : 𝓢(WithLp 2 (Space n × ℝ), ℂ)) :
    Continuous fun z : Space n × ℝ => g (WithLp.toLp 2 z) :=
  g.continuous.comp (WithLp.prod_continuous_toLp 2 _ _)

theorem integrable_slice (g : 𝓢(WithLp 2 (Space n × ℝ), ℂ)) :
    Integrable (fun z : Space n × ℝ => g (WithLp.toLp 2 z)) (volume.prod volume) :=
  ((WithLp.volume_preserving_toLp (Space n) ℝ).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Space n × ℝ)).measurableEmbedding).2 g.integrable

/-- Integrals over space-time as iterated integrals. -/
theorem integral_spacetime (F : WithLp 2 (Space n × ℝ) → ℂ) :
    ∫ z, F z = ∫ z : Space n × ℝ, F (WithLp.toLp 2 z) ∂(volume.prod volume) :=
  ((WithLp.volume_preserving_toLp (Space n) ℝ).integral_comp
    (MeasurableEquiv.toLp 2 (Space n × ℝ)).measurableEmbedding F).symm

/-! ### The spatial Fourier transform of a slice -/

theorem integrable_fourier_mul (g : 𝓢(WithLp 2 (Space n × ℝ), ℂ)) (η : Space n) :
    Integrable (fun z : Space n × ℝ => cexp ((-2 * Real.pi * ⟪z.1, η⟫ : ℝ) * I) *
      g (WithLp.toLp 2 z)) (volume.prod volume) := by
  refine (integrable_slice g).bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun z => ?_)
  rw [Complex.norm_exp_ofReal_mul_I]

theorem fourier_sliceX_eq (g : 𝓢(WithLp 2 (Space n × ℝ), ℂ)) (s : ℝ) (η : Space n) :
    𝓕 (sliceX g s : Space n → ℂ) η
      = ∫ x : Space n, cexp ((-2 * Real.pi * ⟪x, η⟫ : ℝ) * I) * g (WithLp.toLp 2 (x, s)) := by
  rw [Real.fourier_eq']
  rfl

theorem continuous_fourier_sliceX (g : 𝓢(WithLp 2 (Space n × ℝ), ℂ)) (η : Space n) :
    Continuous fun s => 𝓕 (sliceX g s : Space n → ℂ) η := by
  simp_rw [fourier_sliceX_eq]
  set N := n + 1 with hN
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ z, (1 + ‖z‖) ^ N * ‖iteratedFDeriv ℝ 0 g z‖ ≤ C :=
    ⟨_, fun z => SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) le_rfl le_rfl
      g z⟩
  have hint : Integrable fun x : Space n => C * (1 + ‖x‖) ^ (-(N : ℝ)) :=
    (integrable_one_add_norm
      (by rw [finrank_euclideanSpace_fin, hN]; push_cast; linarith)).const_mul C
  refine continuous_of_dominated (fun s => ?_) (fun s => Eventually.of_forall fun x => ?_) hint
    (Eventually.of_forall fun x => ?_)
  · exact ((by fun_prop : Continuous fun x : Space n => cexp ((-2 * Real.pi * ⟪x, η⟫ : ℝ) * I)).mul
      ((continuous_slice g).comp (by fun_prop : Continuous fun x : Space n =>
        (x, s)))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Real.rpow_neg (by positivity),
      Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    have h1 := hC (WithLp.toLp 2 (x, s))
    rw [norm_iteratedFDeriv_zero] at h1
    refine le_trans ?_ h1
    gcongr
    exact WithLp.norm_fst_le (Space n) (WithLp.toLp 2 (x, s))
  · exact continuous_const.mul ((continuous_slice g).comp (by fun_prop))

theorem integrable_fourier_sliceX (g : 𝓢(WithLp 2 (Space n × ℝ), ℂ)) (η : Space n) :
    Integrable fun s => 𝓕 (sliceX g s : Space n → ℂ) η := by
  simp_rw [fourier_sliceX_eq]
  exact (integrable_fourier_mul g η).integral_prod_right

/-- The space-time transform is the transform in time of the transform in space. -/
theorem fourier_fourier_sliceX (g : 𝓢(WithLp 2 (Space n × ℝ), ℂ)) (η : Space n) :
    𝓕 (fun s => 𝓕 (sliceX g s : Space n → ℂ) η) = sliceT (𝓕 g) η := by
  funext τ
  rw [sliceT_apply, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_eq',
    integral_spacetime, integral_prod_symm]
  · refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [smul_eq_mul]
    rw [fourier_sliceX_eq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [WithLp.prod_inner_apply]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  · refine (integrable_slice g).bdd_mul (c := 1) (Continuous.aestronglyMeasurable ?_)
      (Eventually.of_forall fun z => ?_)
    · have : Continuous fun z : Space n × ℝ => WithLp.toLp 2 z := WithLp.prod_continuous_toLp 2 _ _
      fun_prop
    · rw [Complex.norm_exp_ofReal_mul_I]

/-- The spatial transform of a slice as an integral over the space-time transform. -/
theorem fourier_sliceX_eq_integral (g : 𝓢(WithLp 2 (Space n × ℝ), ℂ)) (s : ℝ) (η : Space n) :
    𝓕 (sliceX g s : Space n → ℂ) η
      = ∫ τ : ℝ, cexp (I * (s * (2 * Real.pi * τ) : ℝ)) * 𝓕 g (WithLp.toLp 2 (η, τ)) := by
  have h1 := (integrable_fourier_sliceX g η).fourierInv_fourier_eq (v := s)
    (by rw [fourier_fourier_sliceX]; exact (sliceT (𝓕 g) η).integrable)
    (continuous_fourier_sliceX g η).continuousAt
  rw [← h1, fourier_fourier_sliceX, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  simp only [smul_eq_mul, sliceT_apply, RCLike.inner_apply, conj_trivial]
  congr 2
  push_cast
  ring

/-- Slices inherit the spatial support condition. -/
theorem fourierSupportedIn_sliceX {φ : Space n → ℝ} {P : Set (Space n)} {C₀ : ℝ}
    {g : 𝓢(WithLp 2 (Space n × ℝ), ℂ)} (hg : FourierSupportedIn g (sector φ P C₀)) (s : ℝ) :
    FourierSupportedIn (sliceX g s) P := by
  intro ξ hξ
  by_contra hP
  refine hξ ?_
  rw [fourier_sliceX_eq_integral]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun τ => ?_)
  have h0 : 𝓕 g (WithLp.toLp 2 ((2 * Real.pi)⁻¹ • ξ, τ)) = 0 := by
    by_contra hne
    have h2pi : (2 * Real.pi) ≠ 0 := by positivity
    refine hP (hg (WithLp.toLp 2 (ξ, (2 * Real.pi) * τ)) ?_).1
    rw [← SchwartzMap.fourier_coe]
    convert hne using 3
    rw [← WithLp.toLp_smul, Prod.smul_mk, smul_eq_mul, inv_mul_cancel_left₀ h2pi]
  change cexp _ * 𝓕 g (WithLp.toLp 2 ((2 * Real.pi)⁻¹ • ξ, τ)) = 0
  rw [h0, mul_zero]

/-- The transforms of the slices are dominated by an integrable function. -/
theorem norm_fourier_sliceX_le (g : 𝓢(WithLp 2 (Space n × ℝ), ℂ)) (s : ℝ) (η : Space n) :
    ‖𝓕 (sliceX g s : Space n → ℂ) η‖ ≤ ∫ τ, ‖𝓕 g (WithLp.toLp 2 (η, τ))‖ := by
  rw [fourier_sliceX_eq_integral]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  simp only [norm_mul]
  rw [mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The free waves of all slices are uniformly bounded. -/
theorem norm_freeWave_sliceX_le (φ : Space n → ℝ) (g : 𝓢(WithLp 2 (Space n × ℝ), ℂ)) (u s : ℝ)
    (x : Space n) : ‖freeWave φ u (sliceX g s) x‖
      ≤ ∫ η, ∫ τ, ‖𝓕 g (WithLp.toLp 2 (η, τ))‖ := by
  unfold freeWave
  rw [Real.fourierInv_eq']
  refine norm_integral_le_of_norm_le (integrable_slice (𝓕 g)).integral_norm_prod_left
    (Eventually.of_forall fun η => ?_)
  rw [norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp]
  simpa using norm_fourier_sliceX_le g s η

/-! ### The reproducing formula -/

theorem norm_cexp_neg_I_mul (y : ℝ) : ‖cexp (-(I * (y : ℝ)))‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- Reproduction of a function with Fourier support in a sector from the free waves of its time
slices. -/
theorem reproducing_formula {φ : Space n → ℝ} {P : Set (Space n)} {C₀ : ℝ}
    {g : 𝓢(WithLp 2 (Space n × ℝ), ℂ)} (hg : FourierSupportedIn g (sector φ P C₀))
    {q : Space n → ℝ} (hq : Measurable q) (hqφ : ∀ η, (2 * Real.pi) • η ∈ P →
      q η = φ ((2 * Real.pi) • η)) {κ : ℝ → ℂ} (hκ : Integrable κ)
    (hκ1 : ∀ v, |v| ≤ C₀ → ∫ u, κ u * cexp (-(I * (u * v : ℝ))) = 1) (x : Space n) (t : ℝ) :
    ∫ u, κ u * freeWave φ u (sliceX g (t - u)) x = g (WithLp.toLp 2 (x, t)) := by
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  have hsec : ∀ η τ, 𝓕 g (WithLp.toLp 2 (η, τ)) ≠ 0 →
      (2 * Real.pi) • η ∈ P ∧ |2 * Real.pi * τ + φ ((2 * Real.pi) • η)| ≤ C₀ := by
    intro η τ hne
    refine hg (WithLp.toLp 2 ((2 * Real.pi) • η, (2 * Real.pi) * τ)) ?_
    rw [← SchwartzMap.fourier_coe]
    convert hne using 3
    rw [← WithLp.toLp_smul, Prod.smul_mk, smul_eq_mul, inv_mul_cancel_left₀ h2pi, smul_smul,
      inv_mul_cancel₀ h2pi, one_smul]
  have hGint : Integrable (fun z : Space n × ℝ => 𝓕 g (WithLp.toLp 2 z)) (volume.prod volume) :=
    integrable_slice (𝓕 g)
  set G : Space n → ℝ := fun η => ∫ τ, ‖𝓕 g (WithLp.toLp 2 (η, τ))‖ with hG
  have hGi : Integrable G := hGint.integral_norm_prod_left
  have hGb : ∀ s η, ‖𝓕 (sliceX g s : Space n → ℂ) η‖ ≤ G η := norm_fourier_sliceX_le g
  have hmeas : StronglyMeasurable fun p : ℝ × Space n => 𝓕 (sliceX g p.1 : Space n → ℂ) p.2 := by
    simp_rw [fourier_sliceX_eq]
    refine StronglyMeasurable.integral_prod_right' (f := fun p : (ℝ × Space n) × Space n =>
      cexp ((-2 * Real.pi * ⟪p.2, p.1.2⟫ : ℝ) * I) * g (WithLp.toLp 2 (p.2, p.1.1))) ?_
    exact ((by fun_prop : Continuous fun p : (ℝ × Space n) × Space n =>
      cexp ((-2 * Real.pi * ⟪p.2, p.1.2⟫ : ℝ) * I)).mul ((continuous_slice g).comp
        (by fun_prop : Continuous fun p : (ℝ × Space n) × Space n =>
          (p.2, p.1.1)))).stronglyMeasurable
  -- the free wave of a slice with the measurable phase
  have hfw : ∀ u, κ u * freeWave φ u (sliceX g (t - u)) x
      = ∫ η, κ u * (cexp ((2 * Real.pi * ⟪η, x⟫ : ℝ) * I) *
        (cexp (-(I * (u * q η : ℝ))) * 𝓕 (sliceX g (t - u) : Space n → ℂ) η)) := by
    intro u
    rw [integral_const_mul]
    congr 1
    unfold freeWave
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    simp only [smul_eq_mul]
    by_cases h0 : 𝓕 (sliceX g (t - u) : Space n → ℂ) η = 0
    · simp [h0]
    · have : (2 * Real.pi) • η ∈ P := by
        refine fourierSupportedIn_sliceX hg (t - u) _ ?_
        rwa [smul_smul, inv_mul_cancel₀ h2pi, one_smul]
      rw [hqφ η this]
  simp_rw [hfw]
  rw [integral_integral_swap]
  · -- the inner integral
    have hinner : ∀ η, ∫ u, κ u * (cexp ((2 * Real.pi * ⟪η, x⟫ : ℝ) * I) *
        (cexp (-(I * (u * q η : ℝ))) * 𝓕 (sliceX g (t - u) : Space n → ℂ) η))
        = cexp ((2 * Real.pi * ⟪η, x⟫ : ℝ) * I) * 𝓕 (sliceX g t : Space n → ℂ) η := by
      intro η
      have h1 : ∀ u, κ u * (cexp ((2 * Real.pi * ⟪η, x⟫ : ℝ) * I) *
          (cexp (-(I * (u * q η : ℝ))) * 𝓕 (sliceX g (t - u) : Space n → ℂ) η))
          = cexp ((2 * Real.pi * ⟪η, x⟫ : ℝ) * I) * ∫ τ : ℝ, κ u * (cexp (-(I * (u * q η : ℝ))) *
            (cexp (I * ((t - u) * (2 * Real.pi * τ) : ℝ)) * 𝓕 g (WithLp.toLp 2 (η, τ)))) := by
        intro u
        rw [fourier_sliceX_eq_integral, integral_const_mul, integral_const_mul]
        ring
      simp_rw [h1]
      rw [integral_const_mul]
      congr 1
      rw [integral_integral_swap]
      · rw [fourier_sliceX_eq_integral]
        refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
        by_cases h0 : 𝓕 g (WithLp.toLp 2 (η, τ)) = 0
        · simp [h0]
        · obtain ⟨hP, hv⟩ := hsec η τ h0
          have h2 : ∀ u, κ u * (cexp (-(I * (u * q η : ℝ))) *
              (cexp (I * ((t - u) * (2 * Real.pi * τ) : ℝ)) * 𝓕 g (WithLp.toLp 2 (η, τ))))
              = (κ u * cexp (-(I * (u * (2 * Real.pi * τ + φ ((2 * Real.pi) • η)) : ℝ)))) *
                (cexp (I * (t * (2 * Real.pi * τ) : ℝ)) * 𝓕 g (WithLp.toLp 2 (η, τ))) := by
            intro u
            rw [hqφ η hP]
            have h3 : cexp (-(I * (u * φ ((2 * Real.pi) • η) : ℝ))) *
                cexp (I * ((t - u) * (2 * Real.pi * τ) : ℝ))
                = cexp (-(I * (u * (2 * Real.pi * τ + φ ((2 * Real.pi) • η)) : ℝ))) *
                  cexp (I * (t * (2 * Real.pi * τ) : ℝ)) := by
              rw [← Complex.exp_add, ← Complex.exp_add]
              congr 1
              push_cast
              ring
            linear_combination (κ u * 𝓕 g (WithLp.toLp 2 (η, τ))) * h3
          simp_rw [h2]
          rw [integral_mul_const, hκ1 _ hv, one_mul]
      · have h4 := hκ.mul_prod (SchwartzMap.integrable (μ := volume) (sliceT (𝓕 g) η))
        refine (h4.bdd_mul (c := 1) (f := fun p : ℝ × ℝ => cexp (-(I * (p.1 * q η : ℝ))) *
          cexp (I * ((t - p.1) * (2 * Real.pi * p.2) : ℝ)))
          (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun p => ?_)).congr
          (Eventually.of_forall fun p => ?_)
        · rw [norm_mul, norm_cexp_neg_I_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]
        · simp only [Function.uncurry, sliceT_apply]
          ring
    simp_rw [hinner]
    have h7 : Integrable (𝓕 (sliceX g t : Space n → ℂ)) volume := by
      rw [← SchwartzMap.fourier_coe]
      exact SchwartzMap.integrable (μ := volume) (𝓕 (sliceX g t) : 𝓢(Space n, ℂ))
    have h5 := (sliceX g t).continuous.fourierInv_fourier_eq
      (SchwartzMap.integrable (μ := volume) (sliceX g t)) h7
    have h6 := congrFun h5 x
    rw [Real.fourierInv_eq'] at h6
    simpa only [smul_eq_mul, sliceX_apply] using h6
  · have h4 := hκ.norm.mul_prod hGi
    refine h4.mono' ?_ (Eventually.of_forall fun p => ?_)
    · refine (hκ.aestronglyMeasurable.comp_fst).mul (AEStronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (by fun_prop)) (AEStronglyMeasurable.mul ?_ ?_))
      · exact (by fun_prop : Measurable fun p : ℝ × Space n =>
          cexp (-(I * (p.1 * q p.2 : ℝ)))).aestronglyMeasurable
      · exact (hmeas.comp_measurable (g := fun p : ℝ × Space n => (t - p.1, p.2))
          (by fun_prop)).aestronglyMeasurable
    · simp only [Function.uncurry, norm_mul, norm_cexp_neg_I_mul, Complex.norm_exp_ofReal_mul_I,
        one_mul]
      exact mul_le_mul_of_nonneg_left (hGb _ _) (norm_nonneg _)

/-- The free waves of the slices are jointly measurable. -/
theorem measurable_freeWave_sliceX {φ : Space n → ℝ} {P : Set (Space n)} {C₀ : ℝ}
    {g : 𝓢(WithLp 2 (Space n × ℝ), ℂ)} (hg : FourierSupportedIn g (sector φ P C₀))
    {q : Space n → ℝ} (hq : Measurable q) (hqφ : ∀ η, (2 * Real.pi) • η ∈ P →
      q η = φ ((2 * Real.pi) • η)) :
    Measurable fun p : Space n × ℝ × ℝ => freeWave φ p.2.1 (sliceX g p.2.2) p.1 := by
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  have hmeas : StronglyMeasurable fun p : ℝ × Space n => 𝓕 (sliceX g p.1 : Space n → ℂ) p.2 := by
    simp_rw [fourier_sliceX_eq]
    refine StronglyMeasurable.integral_prod_right' (f := fun p : (ℝ × Space n) × Space n =>
      cexp ((-2 * Real.pi * ⟪p.2, p.1.2⟫ : ℝ) * I) * g (WithLp.toLp 2 (p.2, p.1.1))) ?_
    exact ((by fun_prop : Continuous fun p : (ℝ × Space n) × Space n =>
      cexp ((-2 * Real.pi * ⟪p.2, p.1.2⟫ : ℝ) * I)).mul ((continuous_slice g).comp
        (by fun_prop : Continuous fun p : (ℝ × Space n) × Space n =>
          (p.2, p.1.1)))).stronglyMeasurable
  have hfw : (fun p : Space n × ℝ × ℝ => freeWave φ p.2.1 (sliceX g p.2.2) p.1)
      = fun p => ∫ η, cexp ((2 * Real.pi * ⟪η, p.1⟫ : ℝ) * I) *
        (cexp (-(I * (p.2.1 * q η : ℝ))) * 𝓕 (sliceX g p.2.2 : Space n → ℂ) η) := by
    funext p
    unfold freeWave
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    simp only [smul_eq_mul]
    by_cases h0 : 𝓕 (sliceX g p.2.2 : Space n → ℂ) η = 0
    · simp [h0]
    · have : (2 * Real.pi) • η ∈ P := by
        refine fourierSupportedIn_sliceX hg p.2.2 _ ?_
        rwa [smul_smul, inv_mul_cancel₀ h2pi, one_smul]
      rw [hqφ η this]
  rw [hfw]
  refine (StronglyMeasurable.integral_prod_right' (f := fun p : (Space n × ℝ × ℝ) × Space n =>
    cexp ((2 * Real.pi * ⟪p.2, p.1.1⟫ : ℝ) * I) * (cexp (-(I * (p.1.2.1 * q p.2 : ℝ))) *
      𝓕 (sliceX g p.1.2.2 : Space n → ℂ) p.2)) ?_).measurable
  refine StronglyMeasurable.mul (Continuous.stronglyMeasurable (by fun_prop))
    (StronglyMeasurable.mul ?_ ?_)
  · exact (by fun_prop : Measurable fun p : (Space n × ℝ × ℝ) × Space n =>
      cexp (-(I * (p.1.2.1 * q p.2 : ℝ)))).stronglyMeasurable
  · exact hmeas.comp_measurable (g := fun p : (Space n × ℝ × ℝ) × Space n => (p.1.2.2, p.2))
      (by fun_prop)

theorem integrable_mul_freeWave_sliceX {φ : Space n → ℝ} {P : Set (Space n)} {C₀ : ℝ}
    {g : 𝓢(WithLp 2 (Space n × ℝ), ℂ)} (hg : FourierSupportedIn g (sector φ P C₀))
    {q : Space n → ℝ} (hq : Measurable q) (hqφ : ∀ η, (2 * Real.pi) • η ∈ P →
      q η = φ ((2 * Real.pi) • η)) {κ : ℝ → ℂ} (hκ : Integrable κ) (x : Space n) (t : ℝ) :
    Integrable fun u => κ u * freeWave φ u (sliceX g (t - u)) x :=
  hκ.mul_bdd ((measurable_freeWave_sliceX hg hq hqφ).comp
    (by fun_prop : Measurable fun u : ℝ => (x, u, t - u))).aestronglyMeasurable
    (Eventually.of_forall fun u => norm_freeWave_sliceX_le φ g u (t - u) x)

/-- Lower integrals over space-time. -/
theorem lintegral_spacetime (F : WithLp 2 (Space n × ℝ) → ℝ≥0∞) :
    ∫⁻ z, F z = ∫⁻ z : Space n × ℝ, F (WithLp.toLp 2 z) ∂(volume.prod volume) :=
  ((WithLp.volume_preserving_toLp (Space n) ℝ).lintegral_comp_emb
    (MeasurableEquiv.toLp 2 (Space n × ℝ)).measurableEmbedding F).symm

end ReverseSquareKnapp
