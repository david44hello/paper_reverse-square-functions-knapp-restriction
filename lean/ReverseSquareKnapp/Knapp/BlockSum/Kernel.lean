-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Basic

/-! # Kernels of smooth frequency projections to cubes -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory FourierTransform
  SchwartzMap

/-- A smooth function equal to one on the cube `|ξ| ≤ 1` and supported in `|ξ| ≤ 4`. -/
theorem exists_cube_bump (d : ℕ) :
    ∃ m : Space d → ℂ, ContDiff ℝ ∞ m ∧ HasCompactSupport m ∧
      (∀ ξ, (∀ l, |ξ l| ≤ 1) → m ξ = 1) ∧ (∀ ξ, m ξ ≠ 0 → ∀ l, |ξ l| ≤ 4) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 4, by norm_num, by norm_num⟩
  have hsupp : ∀ ξ : Space d, (∏ l, (χ (ξ l) : ℂ)) ≠ 0 → ∀ l, |ξ l| ≤ 4 := by
    intro ξ hξ l
    by_contra hl
    apply hξ
    refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
    have : χ (ξ l) = 0 := χ.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero]; exact (not_le.1 hl).le)
    simp [this]
  refine ⟨fun ξ => ∏ l, (χ (ξ l) : ℂ), ?_, ?_, ?_, hsupp⟩
  · apply contDiff_prod
    intro l _
    have h1 : ContDiff ℝ ∞ fun ξ : Space d => ξ l := by fun_prop
    exact Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp h1)
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Space d) (√d * 4)) ?_
    intro ξ hξ
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    have h := hsupp ξ hξ
    calc √(∑ l, ‖ξ l‖ ^ 2) ≤ √(∑ _l : Fin d, (4 : ℝ) ^ 2) := by
          gcongr with l
          exact h l
      _ = √d * 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  · intro ξ hξ
    refine Finset.prod_eq_one fun l _ => ?_
    have : χ (ξ l) = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]; exact hξ l)
    simp [this]

/-- The kernel at unit scale. -/
theorem exists_unit_kernel (d : ℕ) :
    ∃ k : Space d → ℂ, Continuous k ∧ Integrable k ∧
      (∀ η : Space d, (∀ l, |η l| ≤ 1) → ∫ y, cexp (-(I * (⟪y, η⟫ : ℝ))) * k y = 1) ∧
      (∀ η : Space d, ∫ y, cexp (-(I * (⟪y, η⟫ : ℝ))) * k y ≠ 0 → ∀ l, |η l| ≤ 4) := by
  obtain ⟨m, hm, hmc, h1, h0⟩ := exists_cube_bump d
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  set m' : Space d → ℂ := fun ζ => m ((2 * Real.pi) • ζ) with hm'
  have hm's : ContDiff ℝ ∞ m' := hm.comp (contDiff_const_smul _)
  have hm'c : HasCompactSupport m' := hmc.comp_smul h2pi
  set G : 𝓢(Space d, ℂ) := hm'c.toSchwartzMap hm's with hG
  have hGm : ∀ ζ, G ζ = m' ζ := fun ζ => rfl
  have key : ∀ η : Space d, ∫ y, cexp (-(I * (⟪y, η⟫ : ℝ))) * (𝓕⁻ G) y = m η := by
    intro η
    have h : 𝓕 (𝓕⁻ G) ((2 * Real.pi)⁻¹ • η) = m η := by
      rw [FourierTransform.fourier_fourierInv_eq, hGm, hm']
      simp only
      rw [smul_smul, mul_inv_cancel₀ h2pi, one_smul]
    rw [← h, SchwartzMap.fourier_coe, Real.fourier_eq']
    congr 1
    ext y
    rw [smul_eq_mul, real_inner_smul_right]
    congr 2
    have : (-2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪y, η⟫) : ℝ) = -⟪y, η⟫ := by
      field_simp
    rw [this]
    push_cast
    ring
  refine ⟨((𝓕⁻ G : 𝓢(Space d, ℂ)) : Space d → ℂ), (𝓕⁻ G : 𝓢(Space d, ℂ)).continuous,
    (𝓕⁻ G : 𝓢(Space d, ℂ)).integrable, ?_, ?_⟩
  · intro η hη
    rw [key, h1 η hη]
  · intro η hη
    rw [key] at hη
    exact h0 η hη

/-- Kernels of smooth frequency projections to cubes of side `2 r` about arbitrary centers, with a
common bound in `L¹`. -/
theorem exists_kernels (d : ℕ) :
    ∃ M : ℝ≥0, ∀ (r : ℝ) (c : Space d), 0 < r → ∃ k : Space d → ℂ, Continuous k ∧ Integrable k ∧
      ∫⁻ y, ‖k y‖ₑ ≤ M ∧
      (∀ η : Space d, (∀ l, |η l - c l| ≤ r) → ∫ y, cexp (-(I * (⟪y, η⟫ : ℝ))) * k y = 1) ∧
      (∀ ζ : Space d, 𝓕 k ζ ≠ 0 → ∀ l, |2 * Real.pi * ζ l - c l| ≤ 4 * r) := by
  obtain ⟨k, hkc, hki, h1, h0⟩ := exists_unit_kernel d
  refine ⟨(∫⁻ y, ‖k y‖ₑ).toNNReal, fun r c hr => ?_⟩
  have hfin : ∫⁻ y, ‖k y‖ₑ ≠ ⊤ := hki.2.ne
  have hrd : (0 : ℝ) < r ^ d := by positivity
  set kr : Space d → ℂ := fun y => (r ^ d : ℝ) * (cexp (I * (⟪y, c⟫ : ℝ)) * k (r • y)) with hkr
  have hkrc : Continuous kr := by
    have : Continuous fun y : Space d => (⟪y, c⟫ : ℝ) := by fun_prop
    fun_prop
  have hexp : ∀ x : ℝ, ‖cexp (I * x)‖ = 1 := fun x => by
    rw [mul_comm]
    exact norm_exp_ofReal_mul_I x
  have hkrn : ∀ y, ‖kr y‖ = r ^ d * ‖k (r • y)‖ := by
    intro y
    simp only [hkr]
    rw [norm_mul, norm_mul, hexp, one_mul, Complex.norm_real, Real.norm_of_nonneg hrd.le]
  have hkri : Integrable kr := by
    have h : Integrable fun y => r ^ d * ‖k (r • y)‖ :=
      ((integrable_comp_smul_iff volume k hr.ne').2 hki).norm.const_mul _
    exact h.mono' hkrc.aestronglyMeasurable (Eventually.of_forall fun y => (hkrn y).le)
  have hF : ∀ η : Space d, ∫ y, cexp (-(I * (⟪y, η⟫ : ℝ))) * kr y =
      ∫ y, cexp (-(I * (⟪y, r⁻¹ • (η - c)⟫ : ℝ))) * k y := by
    intro η
    have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space d))
      (fun y => cexp (-(I * (⟪y, r⁻¹ • (η - c)⟫ : ℝ))) * k y) r (hR := hr.le)
    rw [finrank_euclideanSpace_fin] at h
    have h' : ∫ y, cexp (-(I * (⟪y, r⁻¹ • (η - c)⟫ : ℝ))) * k y =
        (r ^ d : ℝ) • ∫ y, cexp (-(I * (⟪r • y, r⁻¹ • (η - c)⟫ : ℝ))) * k (r • y) := by
      rw [h, smul_smul, mul_inv_cancel₀ hrd.ne', one_smul]
    rw [h', ← integral_smul]
    congr 1
    ext y
    have hin : (⟪r • y, r⁻¹ • (η - c)⟫ : ℝ) = ⟪y, η⟫ - ⟪y, c⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne',
        one_mul, inner_sub_right]
    rw [hin, real_smul]
    simp only [hkr]
    have : cexp (-(I * ((⟪y, η⟫ - ⟪y, c⟫ : ℝ) : ℂ))) =
        cexp (-(I * (⟪y, η⟫ : ℝ))) * cexp (I * (⟪y, c⟫ : ℝ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [this]
    ring
  have hcoord : ∀ (η : Space d) l, (r⁻¹ • (η - c)) l = r⁻¹ * (η l - c l) := fun η l => rfl
  refine ⟨kr, hkrc, hkri, ?_, ?_, ?_⟩
  · rw [ENNReal.coe_toNNReal hfin, ← ofReal_integral_norm_eq_lintegral_enorm hkri,
      ← ofReal_integral_norm_eq_lintegral_enorm hki]
    apply ENNReal.ofReal_le_ofReal
    have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space d))
      (fun y => ‖k y‖) r (hR := hr.le)
    rw [finrank_euclideanSpace_fin] at h
    simp_rw [hkrn]
    rw [integral_const_mul, h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hrd.ne', one_mul]
  · intro η hη
    rw [hF]
    apply h1
    intro l
    rw [hcoord, abs_mul, abs_of_pos (inv_pos.2 hr), inv_mul_le_iff₀ hr, mul_one]
    exact hη l
  · intro ζ hζ l
    have h2 : 𝓕 kr ζ = ∫ y, cexp (-(I * (⟪y, (2 * Real.pi) • ζ⟫ : ℝ))) * kr y := by
      rw [Real.fourier_eq']
      congr 1
      ext y
      rw [smul_eq_mul, real_inner_smul_right]
      congr 2
      push_cast
      ring
    rw [h2, hF] at hζ
    have h3 := h0 _ hζ l
    rw [hcoord, abs_mul, abs_of_pos (inv_pos.2 hr), inv_mul_le_iff₀ hr] at h3
    calc |2 * Real.pi * ζ l - c l| = |((2 * Real.pi) • ζ) l - c l| := rfl
      _ ≤ r * 4 := h3
      _ = 4 * r := by ring

end ReverseSquareKnapp
