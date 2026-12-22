-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.Intermediate.Kernel

/-!
# Kernels of dilated symbols

The kernel of `m ∘ A`, for one Schwartz function `m` and a linear map `A` whose inverse transpose
maps a plate to a set comparable to the unit ball, is dominated by dilates of that plate, uniformly
in `A`.
-/

@[expose] public section

namespace ReverseSquareKnapp.Intermediate

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap

lemma det_adjoint_real {n : ℕ} (A : Space n →ₗ[ℝ] Space n) :
    LinearMap.det (LinearMap.adjoint A) = LinearMap.det A := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis A,
    LinearMap.toMatrix_adjoint b b, Matrix.det_conjTranspose, star_trivial]

lemma det_mul_det_of_inner {n : ℕ} {A B : Space n →ₗ[ℝ] Space n}
    (hAB : ∀ ξ X, ⟪A ξ, B X⟫ = ⟪ξ, X⟫) : LinearMap.det A * LinearMap.det B = 1 := by
  have h : LinearMap.adjoint A ∘ₗ B = LinearMap.id := by
    ext1 X
    refine ext_inner_left ℝ fun ξ => ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, hAB, LinearMap.id_apply]
  have := congrArg LinearMap.det h
  rwa [LinearMap.det_comp, det_adjoint_real, LinearMap.det_id] at this

lemma lintegral_comp_linearMap {n : ℕ} {B : Space n →ₗ[ℝ] Space n} (hB : LinearMap.det B ≠ 0)
    {F : Space n → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (B x) = ENNReal.ofReal |(LinearMap.det B)⁻¹| * ∫⁻ x, F x := by
  rw [← lintegral_map hF (LinearMap.continuous_of_finiteDimensional B).measurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ hB, lintegral_smul_measure, smul_eq_mul]

lemma integral_comp_linearMap_space {n : ℕ} {A : Space n →ₗ[ℝ] Space n}
    (hA : LinearMap.det A ≠ 0) (F : Space n → ℂ) :
    ∫ x, F (A x) = |(LinearMap.det A)⁻¹| • ∫ x, F x := by
  have h := integral_map_equiv (μ := (volume : Measure (Space n)))
    (A.equivOfDetNeZero hA).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv F
  change ∫ y, F y ∂(Measure.map A volume) = ∫ x, F (A x) at h
  rw [← h, Measure.map_linearMap_addHaar_eq_smul_addHaar _ hA, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- The Schwartz function `m ∘ A`. -/
noncomputable def compLinear {n : ℕ} (m : 𝓢(Space n, ℂ)) {A : Space n →ₗ[ℝ] Space n}
    (hA : LinearMap.det A ≠ 0) : 𝓢(Space n, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (A.equivOfDetNeZero hA).toContinuousLinearEquiv m

lemma compLinear_apply {n : ℕ} (m : 𝓢(Space n, ℂ)) {A : Space n →ₗ[ℝ] Space n}
    (hA : LinearMap.det A ≠ 0) (ζ : Space n) : compLinear m hA ζ = m (A ζ) := rfl

lemma fourierInv_compLinear {n : ℕ} (m : 𝓢(Space n, ℂ)) {A B : Space n →ₗ[ℝ] Space n}
    (hA : LinearMap.det A ≠ 0) (hAB : ∀ ξ X, ⟪A ξ, B X⟫ = ⟪ξ, X⟫) (y : Space n) :
    𝓕⁻ (compLinear m hA) y = |(LinearMap.det A)⁻¹| • 𝓕⁻ m (B y) := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq,
    Real.fourierInv_eq, ← integral_comp_linearMap_space hA]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [hAB, compLinear_apply]

/-- Dyadic decay of a Schwartz function. -/
lemma exists_dyadic_decay {n : ℕ} (κ : 𝓢(Space n, ℂ)) (N : ℕ) :
    ∃ C : ℝ≥0, ∀ y, ∃ i : ℕ, ‖y‖ ≤ 2 ^ i ∧ ‖κ y‖ₑ ≤ C * (2⁻¹ ^ i) ^ N := by
  obtain ⟨C₀, hC₀, h₀⟩ := κ.decay 0 0
  obtain ⟨C₁, hC₁, h₁⟩ := κ.decay N 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h₀ h₁
  set C : ℝ := C₀ + 2 ^ N * C₁ with hC
  have hCpos : 0 < C := by positivity
  refine ⟨C.toNNReal, fun y => ?_⟩
  suffices ∃ i : ℕ, ‖y‖ ≤ 2 ^ i ∧ ‖κ y‖ ≤ C * (2⁻¹ ^ i) ^ N by
    obtain ⟨i, hi, hi'⟩ := this
    refine ⟨i, hi, ?_⟩
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal hi').trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hCpos.le, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    rfl
  have hex : ∃ i : ℕ, ‖y‖ ≤ 2 ^ i := by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt ‖y‖ (one_lt_two (α := ℝ))
    exact ⟨i, hi.le⟩
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]
    simp only [pow_zero, one_pow, mul_one]
    exact (h₀ y).trans (by rw [hC]; exact le_add_of_nonneg_right (by positivity))
  · obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hlt : (2 : ℝ) ^ i < ‖y‖ := not_le.1 (Nat.find_min hex (by omega))
    have hy : 0 < ‖y‖ := lt_trans (by positivity) hlt
    rw [hi]
    have h2 : (2 ^ i) ^ N * ‖κ y‖ ≤ C₁ :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlt.le N)
        (norm_nonneg _)).trans (h₁ y)
    have h3 : ‖κ y‖ ≤ C₁ * (2⁻¹ ^ i) ^ N := by
      rw [inv_pow, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact h2
    calc ‖κ y‖ ≤ C₁ * (2⁻¹ ^ i) ^ N := h3
      _ = 2 ^ N * C₁ * (2⁻¹ ^ (i + 1)) ^ N := by
          have : (2 : ℝ) ^ N * 2⁻¹ ^ N = 1 := by rw [← mul_pow]; norm_num
          rw [pow_succ (2⁻¹ : ℝ), mul_pow]
          linear_combination (-(C₁ * (2⁻¹ ^ i) ^ N)) * this
      _ ≤ _ := by
          gcongr
          rw [hC]; linarith

theorem exists_plateDominated {n : ℕ} (m : 𝓢(Space n, ℂ)) :
    ∃ C : ℝ≥0, ∀ (A B : Space n →ₗ[ℝ] Space n) (hA : LinearMap.det A ≠ 0),
      (∀ ξ X, ⟪A ξ, B X⟫ = ⟪ξ, X⟫) → ∀ (θ : Space n) (s δ : ℝ), 0 < s →
      (∀ X, ‖B X‖ ≤ 1 → s⁻¹ • X ∈ plate θ δ) → (∀ X, s⁻¹ • X ∈ plate θ δ → ‖B X‖ ≤ 2) →
      PlateDominated (𝓕⁻ (compLinear m hA)) θ s δ C := by
  set κ : 𝓢(Space n, ℂ) := 𝓕⁻ m with hκ
  obtain ⟨C₀, hC₀⟩ := exists_dyadic_decay κ (n + 1)
  have hκ1 : ∫⁻ y, ‖κ y‖ₑ ≠ ⊤ := κ.integrable.2.ne
  set V : ℝ≥0 := (volume (Metric.ball (0 : Space n) 1)).toNNReal with hV
  have hVe : (V : ℝ≥0∞) = volume (Metric.ball (0 : Space n) 1) :=
    ENNReal.coe_toNNReal measure_ball_lt_top.ne
  refine ⟨(∫⁻ y, ‖κ y‖ₑ).toNNReal + C₀ * 2 ^ n * V, fun A B hA hAB θ s δ hs h1 h2 => ?_⟩
  have hdet := det_mul_det_of_inner hAB
  have hB : LinearMap.det B ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  set D : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det A)⁻¹| with hD
  set D' : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det B)⁻¹| with hD'
  have hDD : D * D' = 1 := by
    rw [hD, hD', ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, ← mul_inv, hdet]
    simp
  have hk : ∀ y, ‖𝓕⁻ (compLinear m hA) y‖ₑ = D * ‖κ (B y)‖ₑ := fun y => by
    rw [fourierInv_compLinear m hA hAB, enorm_smul, Real.enorm_eq_ofReal_abs, abs_abs]
  constructor
  · simp only [hk]
    have hmeas : Measurable fun y => ‖κ y‖ₑ := κ.continuous.measurable.enorm
    have hmB : Measurable fun y => ‖κ (B y)‖ₑ :=
      hmeas.comp (LinearMap.continuous_of_finiteDimensional B).measurable
    rw [lintegral_const_mul _ hmB, lintegral_comp_linearMap hB hmeas, ← mul_assoc, hDD, one_mul]
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal hκ1]
    exact le_self_add
  · intro y
    obtain ⟨i, hi, hi'⟩ := hC₀ (B y)
    refine le_trans ?_ (ENNReal.le_tsum i)
    have h2i : (0 : ℝ) < 2 ^ i := by positivity
    have hsm : ∀ X : Space n, ((2 : ℝ) ^ i * s)⁻¹ • X = s⁻¹ • (((2 : ℝ) ^ i)⁻¹ • X) := fun X => by
      rw [smul_smul, mul_inv, mul_comm]
    have hBsm : ∀ X : Space n, ‖B (((2 : ℝ) ^ i)⁻¹ • X)‖ = ((2 : ℝ) ^ i)⁻¹ * ‖B X‖ := fun X => by
      rw [map_smul, norm_smul, norm_inv, Real.norm_of_nonneg h2i.le]
    have hy : y ∈ dilatedPlate θ δ (2 ^ i * s) := by
      change ((2 : ℝ) ^ i * s)⁻¹ • y ∈ plate θ δ
      rw [hsm]
      refine h1 _ ?_
      rw [hBsm, inv_mul_le_iff₀ h2i, mul_one]
      exact hi
    have hvol : volume (dilatedPlate θ δ (2 ^ i * s)) ≤ D' * (2 ^ n * (2 ^ i) ^ n * V) := by
      have hsub : dilatedPlate θ δ (2 ^ i * s) ⊆ B ⁻¹' (Metric.closedBall 0 (2 * 2 ^ i)) := by
        intro X hX
        have hX : ((2 : ℝ) ^ i * s)⁻¹ • X ∈ plate θ δ := hX
        rw [hsm] at hX
        have := h2 _ hX
        rw [hBsm, inv_mul_le_iff₀ h2i] at this
        simpa [mul_comm] using this
      refine (measure_mono hsub).trans (le_of_eq ?_)
      rw [Measure.addHaar_preimage_linearMap _ hB, ← hD',
        Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace_fin, ← hVe,
        mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_ofNat]
    have hv0 : volume (dilatedPlate θ δ (2 ^ i * s)) ≠ 0 := by
      have hsub : B ⁻¹' (Metric.ball 0 (2 ^ i)) ⊆ dilatedPlate θ δ (2 ^ i * s) := by
        intro X hX
        change ((2 : ℝ) ^ i * s)⁻¹ • X ∈ plate θ δ
        rw [hsm]
        refine h1 _ ?_
        rw [hBsm, inv_mul_le_iff₀ h2i, mul_one]
        exact (mem_ball_zero_iff.1 hX).le
      have hopen : IsOpen (B ⁻¹' (Metric.ball 0 (2 ^ i))) :=
        Metric.isOpen_ball.preimage (LinearMap.continuous_of_finiteDimensional B)
      refine ne_of_gt (lt_of_lt_of_le (hopen.measure_pos volume ⟨0, ?_⟩) (measure_mono hsub))
      simp
    have hvt : volume (dilatedPlate θ δ (2 ^ i * s)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by finiteness)) hvol
    have hDle : D ≤ 2 ^ n * (2 ^ i) ^ n * V * (volume (dilatedPlate θ δ (2 ^ i * s)))⁻¹ := by
      calc D = D * volume (dilatedPlate θ δ (2 ^ i * s)) *
            (volume (dilatedPlate θ δ (2 ^ i * s)))⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hv0 hvt, mul_one]
        _ ≤ D * (D' * (2 ^ n * (2 ^ i) ^ n * V)) *
            (volume (dilatedPlate θ δ (2 ^ i * s)))⁻¹ := by gcongr
        _ = _ := by rw [← mul_assoc D, hDD, one_mul]
    rw [hk, indicator_of_mem hy, Pi.one_apply, mul_one]
    calc D * ‖κ (B y)‖ₑ ≤ (2 ^ n * (2 ^ i) ^ n * V *
          (volume (dilatedPlate θ δ (2 ^ i * s)))⁻¹) * (C₀ * (2⁻¹ ^ i) ^ (n + 1)) := by gcongr
      _ = (C₀ * 2 ^ n * V) * ((2 ^ i * 2⁻¹ ^ i) ^ n * 2⁻¹ ^ i) *
          (volume (dilatedPlate θ δ (2 ^ i * s)))⁻¹ := by ring
      _ ≤ _ := by
          rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_pow,
            one_mul]
          gcongr
          push_cast
          exact le_add_self

end ReverseSquareKnapp.Intermediate
