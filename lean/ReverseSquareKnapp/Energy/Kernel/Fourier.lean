-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Kernel.Bump

/-! # Kernels of multipliers `σ(hξ)`: dilation and decay -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion SchwartzMap

variable {n : ℕ}

theorem norm_cexp_neg_kernel (r : ℝ) : ‖cexp (-(I * (r : ℝ)))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

theorem integrable_mul_cexp_neg {k : Space n → ℂ} (hk : Integrable k) (ξ : Space n) :
    Integrable fun y => k y * cexp (-(I * (⟪y, ξ⟫ : ℝ))) := by
  have h1 : Continuous fun y : Space n => cexp (-(I * (⟪y, ξ⟫ : ℝ))) := by fun_prop
  refine hk.norm.mono' (hk.aestronglyMeasurable.mul h1.aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul, norm_cexp_neg_kernel, mul_one]

/-- The dilated kernel `sⁿ K(s x)`. -/
noncomputable def dilKer (s : ℝ) (K : Space n → ℂ) (x : Space n) : ℂ :=
  ((s ^ n : ℝ) : ℂ) * K (s • x)

theorem norm_dilKer {s : ℝ} (hs : 0 < s) (K : Space n → ℂ) (x : Space n) :
    ‖dilKer s K x‖ = s ^ n * ‖K (s • x)‖ := by
  rw [dilKer, norm_mul, Complex.norm_of_nonneg (by positivity)]

theorem continuous_dilKer (s : ℝ) {K : Space n → ℂ} (hK : Continuous K) :
    Continuous (dilKer s K) := by
  unfold dilKer
  fun_prop

theorem integrable_dilKer {s : ℝ} (hs : 0 < s) {K : Space n → ℂ} (hK : Integrable K) :
    Integrable (dilKer s K) :=
  (hK.comp_smul hs.ne').const_mul _

theorem integral_norm_dilKer {s : ℝ} (hs : 0 < s) (K : Space n → ℂ) :
    ∫ x, ‖dilKer s K x‖ = ∫ x, ‖K x‖ := by
  simp only [norm_dilKer hs]
  rw [integral_const_mul, Measure.integral_comp_smul volume (fun x => ‖K x‖),
    finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (by positivity)]
  field_simp

theorem integral_dilKer_mul_exp {s : ℝ} (hs : 0 < s) (K : Space n → ℂ) (ξ : Space n) :
    ∫ x, dilKer s K x * cexp (-(I * (⟪x, ξ⟫ : ℝ))) = 𝓕 K ((2 * Real.pi * s)⁻¹ • ξ) := by
  have h1 : ∀ x : Space n, dilKer s K x * cexp (-(I * (⟪x, ξ⟫ : ℝ))) =
      ((s ^ n : ℝ) : ℂ) * (fun u => K u * cexp (-(I * (⟪u, s⁻¹ • ξ⟫ : ℝ)))) (s • x) := fun x => by
    simp only [dilKer]
    rw [real_inner_smul_left, real_inner_smul_right, mul_inv_cancel_left₀ hs.ne', mul_assoc]
  simp only [h1]
  rw [integral_const_mul, Measure.integral_comp_smul volume
    (fun u => K u * cexp (-(I * (⟪u, s⁻¹ • ξ⟫ : ℝ)))), finrank_euclideanSpace_fin,
    abs_of_pos (by positivity), Real.fourier_eq', Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  rw [real_inner_smul_right, real_inner_smul_right]
  have := Real.pi_pos.ne'
  have e : -2 * Real.pi * ((2 * Real.pi * s)⁻¹ * ⟪v, ξ⟫) = -(s⁻¹ * ⟪v, ξ⟫) := by
    field_simp
  rw [e]
  push_cast
  ring

/-- The kernel of the multiplier `σ(hξ)`. -/
noncomputable def multKer (h : ℝ) (σ : 𝓢(Space n, ℂ)) : Space n → ℂ :=
  dilKer (2 * Real.pi * h)⁻¹ (𝓕⁻ σ : 𝓢(Space n, ℂ))

theorem integral_multKer_mul_exp {h : ℝ} (hh : 0 < h) (σ : 𝓢(Space n, ℂ)) (ξ : Space n) :
    ∫ x, multKer h σ x * cexp (-(I * (⟪x, ξ⟫ : ℝ))) = σ (h • ξ) := by
  rw [multKer, integral_dilKer_mul_exp (by positivity), ← SchwartzMap.fourier_coe,
    FourierTransform.fourier_fourierInv_eq]
  congr 2
  have := Real.pi_pos.ne'
  field_simp

/-- Decay of the inverse transform of a smooth function supported in a ball. -/
theorem norm_fourierInv_mul_pow_le {R₁ B : ℝ} {m : ℕ} (σ : 𝓢(Space n, ℂ))
    (hσ : ∀ x, σ x ≠ 0 → ‖x‖ ≤ R₁)
    (hB : ∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j σ x‖ ≤ B) (w : Space n) :
    ‖w‖ ^ m * ‖(𝓕⁻ σ : 𝓢(Space n, ℂ)) w‖ ≤
      2 ^ m * ((m + 1) * (volume.real (Metric.closedBall (0 : Space n) R₁) * B)) := by
  have hsupp : tsupport σ ⊆ Metric.closedBall 0 R₁ :=
    closure_minimal (fun x hx => by simpa using hσ x hx) Metric.isClosed_closedBall
  have h1 := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := ⊤) (N := ⊤) (f := (σ : Space n → ℂ))
    (by exact_mod_cast σ.smooth ⊤) (fun k l _ _ => σ.integrable_pow_mul_iteratedFDeriv volume k l)
    (k := 0) (n := m) le_top le_top (-w)
  rw [norm_neg, norm_iteratedFDeriv_zero] at h1
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  refine h1.trans ?_
  have h2 : ∀ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (m + 1),
      ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 σ v‖ ≤
        volume.real (Metric.closedBall (0 : Space n) R₁) * B := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    have e0 : p.1 = 0 := by omega
    simp only [e0, pow_zero, one_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0 : Space n) R₁)
      fun x hx => by
        rw [norm_eq_zero]
        exact image_eq_zero_of_notMem_tsupport fun hx' =>
          hx (hsupp (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) p.2 hx'))]
    have h3 : ∀ x ∈ Metric.closedBall (0 : Space n) R₁, ‖‖iteratedFDeriv ℝ p.2 σ x‖‖ ≤ B :=
      fun x _ => by rw [norm_norm]; exact hB _ (by omega) x
    refine (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const
      (isCompact_closedBall _ _).measure_lt_top h3).trans_eq (mul_comm _ _))
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h2) (by positivity)).trans_eq ?_
  simp

theorem exists_kernel_decay (n : ℕ) (R₁ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (σ : 𝓢(Space n, ℂ)) (B : ℝ),
    (∀ x, σ x ≠ 0 → ‖x‖ ≤ R₁) → (∀ j ≤ 2 * n + 4, ∀ x, ‖iteratedFDeriv ℝ j σ x‖ ≤ B) →
    ∀ w, ‖(𝓕⁻ σ : 𝓢(Space n, ℂ)) w‖ ≤ C * B * japInv (n + 2) w := by
  set V := volume.real (Metric.closedBall (0 : Space n) R₁) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  refine ⟨2 ^ (n + 2) * (V + 2 ^ (2 * n + 4) * ((2 * n + 4 + 1) * V)) + 1, by positivity,
    fun σ B hσ hB w => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by omega) 0)
  have h0 := norm_fourierInv_mul_pow_le (m := 0) σ hσ (fun j hj => hB j (by omega)) w
  have h1 := norm_fourierInv_mul_pow_le (m := 2 * n + 4) σ hσ hB w
  rw [← hV] at h0 h1
  push_cast at h0 h1
  simp only [pow_zero, one_mul, zero_add] at h0
  set k := ‖(𝓕⁻ σ : 𝓢(Space n, ℂ)) w‖
  have h2 : (1 + ‖w‖ ^ 2) ^ (n + 2) ≤ 2 ^ (n + 2) * (1 + ‖w‖ ^ (2 * n + 4)) := by
    have h3 := add_pow_le (zero_le_one) (sq_nonneg ‖w‖) (n + 2)
    rw [one_pow, ← pow_mul] at h3
    have e : 2 * (n + 2) = 2 * n + 4 := by ring
    rw [e] at h3
    refine h3.trans ?_
    gcongr
    · norm_num
    · omega
  rw [japInv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc k * (1 + ‖w‖ ^ 2) ^ (n + 2) ≤ k * (2 ^ (n + 2) * (1 + ‖w‖ ^ (2 * n + 4))) := by gcongr
    _ = 2 ^ (n + 2) * (k + ‖w‖ ^ (2 * n + 4) * k) := by ring
    _ ≤ 2 ^ (n + 2) * (V * B + 2 ^ (2 * n + 4) * ((2 * n + 4 + 1) * (V * B))) := by gcongr
    _ ≤ _ := by linarith

theorem exists_multKer_bound (n : ℕ) (R₁ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (σ : 𝓢(Space n, ℂ)) (B h : ℝ), 0 < h →
    (∀ x, σ x ≠ 0 → ‖x‖ ≤ R₁) → (∀ j ≤ 2 * n + 4, ∀ x, ‖iteratedFDeriv ℝ j σ x‖ ≤ B) →
    ∀ x, ‖multKer h σ x‖ ≤ C * B * bump n h x := by
  obtain ⟨C, hC, hdec⟩ := exists_kernel_decay n R₁
  have hc := bumpConst_pos n
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  refine ⟨C * ((2 * Real.pi) ^ 2) ^ (n + 2) * (bumpConst n)⁻¹, by positivity,
    fun σ B h hh hσ hB x => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by omega) 0)
  rw [multKer, norm_dilKer (by positivity), bump_eq_japInv]
  have h1 : japInv (n + 2) ((2 * Real.pi * h)⁻¹ • x) ≤
      ((2 * Real.pi) ^ 2) ^ (n + 2) * japInv (n + 2) (h⁻¹ • x) := by
    refine japInv_le_of_le (by positivity) ?_
    have e : ∀ u : ℝ, (2 * Real.pi) ^ 2 * (1 + ((2 * Real.pi)⁻¹ * u) ^ 2) =
        (2 * Real.pi) ^ 2 + u ^ 2 := fun u => by
      have := Real.pi_pos.ne'
      field_simp
    rw [mul_inv, mul_smul, norm_smul (2 * Real.pi)⁻¹, Real.norm_of_nonneg (by positivity), e]
    gcongr
    exact one_le_pow₀ hpi
  have h2 : (2 * Real.pi * h)⁻¹ ^ n ≤ h⁻¹ ^ n := by
    gcongr
    exact le_mul_of_one_le_left hh.le hpi
  have p := japInv_pos (n + 2) (h⁻¹ • x)
  calc _ ≤ h⁻¹ ^ n * (C * B * japInv (n + 2) ((2 * Real.pi * h)⁻¹ • x)) := by
        gcongr
        exact hdec σ B hσ hB _
    _ ≤ h⁻¹ ^ n * (C * B * (((2 * Real.pi) ^ 2) ^ (n + 2) * japInv (n + 2) (h⁻¹ • x))) := by
        gcongr
    _ = _ := by field_simp

end ReverseSquareKnapp
