-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Kernel.Fourier

/-! # Kernels of smooth compactly supported multipliers -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {n : ℕ}

/-- The kernel of the multiplier `σ(hξ)`: it is bounded by `C B J_h` if the derivatives of `σ` up to
order `2n + 4` are at most `B`. -/
theorem exists_kernel (n : ℕ) (R₁ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (σ : Space n → ℂ) (B h : ℝ),
    ContDiff ℝ ∞ σ → (∀ x, σ x ≠ 0 → ‖x‖ ≤ R₁) → 0 < h →
    (∀ j ≤ 2 * n + 4, ∀ x, ‖iteratedFDeriv ℝ j σ x‖ ≤ B) →
    ∃ k : Space n → ℂ, Continuous k ∧ (∀ x, ‖k x‖ ≤ C * B * bump n h x) ∧
      ∀ ξ, ∫ x, k x * cexp (-(I * (⟪x, ξ⟫ : ℝ))) = σ (h • ξ) := by
  obtain ⟨C, hC, hbd⟩ := exists_multKer_bound n R₁
  refine ⟨C, hC, fun σ B h hσ hsupp hh hB => ?_⟩
  have hc : HasCompactSupport σ := HasCompactSupport.intro (isCompact_closedBall 0 R₁) fun x hx =>
    by_contra fun h0 => hx (by simpa using hsupp x h0)
  exact ⟨multKer h (hc.toSchwartzMap hσ), continuous_dilKer _ (SchwartzMap.continuous _),
    hbd (hc.toSchwartzMap hσ) B h hh hsupp hB, integral_multKer_mul_exp hh (hc.toSchwartzMap hσ)⟩

/-- A multiplier acts on trigonometric polynomials by convolution with its kernel. -/
theorem trigSum_eq_conv {k : Space n → ℂ} (hk : Integrable k) (Λ : Finset (Space n))
    (a : Space n → ℂ) (x : Space n) :
    trigSum Λ (fun ξ => (∫ y, k y * cexp (-(I * (⟪y, ξ⟫ : ℝ)))) * a ξ) x =
      ∫ y, k y * trigSum Λ a (x - y) := by
  have h1 : ∀ y, k y * trigSum Λ a (x - y) = ∑ ξ ∈ Λ,
      (k y * cexp (-(I * (⟪y, ξ⟫ : ℝ)))) * (a ξ * cexp (I * (⟪x, ξ⟫ : ℝ))) := fun y => by
    rw [trigSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [inner_sub_left, Complex.ofReal_sub, mul_sub, sub_eq_neg_add, Complex.exp_add]
    ring
  simp only [h1]
  rw [integral_finsetSum _ fun ξ _ => (integrable_mul_cexp_neg hk ξ).mul_const _, trigSum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [integral_mul_const, mul_assoc]

/-- The kernel `J_h` is a smooth probability density with controlled translations, convolutions and
derivatives. -/
theorem exists_bump_bounds (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ h : ℝ, 0 < h →
    ContDiff ℝ ∞ (bump n h) ∧ (∀ x, 0 < bump n h x) ∧ Integrable (bump n h) ∧
    ∫ x, bump n h x = 1 ∧ (∀ x, bump n h (-x) = bump n h x) ∧
    (∀ x y, ‖y‖ ≤ h → bump n h (x + y) ≤ C * bump n h x) ∧
    (∀ x, ∫ y, bump n h y * bump n h (x - y) ≤ C * bump n h x) ∧
    (∀ s, h ≤ s → ∀ x, bump n h x ≤ (s / h) ^ n * bump n s x) ∧
    (∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j (bump n h) x‖ ≤ C * h⁻¹ ^ j * bump n h x) ∧
    ∀ R, h ≤ R → ∀ x, ‖x‖ ≤ R → C⁻¹ * h ^ (n + 4) * R⁻¹ ^ (2 * n + 4) ≤ bump n h x := by
  have hc := bumpConst_pos n
  set A : ℝ := 1 + 2 * (n + 2 : ℕ) + 4 * (n + 2 : ℕ) * ((n + 2 : ℕ) + 1) with hA
  have hA0 : 0 < A := by positivity
  set L : ℝ := bumpConst n * (2 ^ (n + 2))⁻¹ with hL
  have hL0 : 0 < L := by positivity
  have h3 : (0 : ℝ) < 3 ^ (n + 2) := by positivity
  have h4 : (0 : ℝ) < 2 * 4 ^ (n + 2) := by positivity
  have hLi : 0 < L⁻¹ := by positivity
  refine ⟨1 + 3 ^ (n + 2) + 2 * 4 ^ (n + 2) + A + L⁻¹, by linarith, fun h hh => ?_⟩
  refine ⟨contDiff_bump n h, bump_pos hh, integrable_bump hh, integral_bump hh, bump_neg h,
    fun x y hy => (bump_add_le hh x hy).trans ?_, fun x => (integral_bump_mul_le hh x).trans ?_,
    fun s hs x => bump_le_bump hh hs x,
    fun j hj x => (norm_iteratedFDeriv_bump_le hh hj x).trans ?_,
    fun R hR x hx => le_trans ?_ (bump_lower hh hR hx)⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (bump_pos hh x).le
  · exact mul_le_mul_of_nonneg_right (by linarith) (bump_pos hh x).le
  · rw [← hA]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (bump_pos hh x).le
  · have hR0 : 0 < R := hh.trans_le hR
    rw [← hL]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (by positivity)
    exact inv_le_of_inv_le₀ hL0 (by linarith)

end ReverseSquareKnapp
