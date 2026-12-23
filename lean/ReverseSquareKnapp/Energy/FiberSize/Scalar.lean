-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Proofs.Prelude

/-! # A smooth convex truncation of half the square, and two integrals -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- The truncated identity: zero on `[-ε, ∞)`, and `t` for `t ≤ -2ε`. -/
noncomputable def truncId (ε t : ℝ) : ℝ := t * Real.smoothTransition (-t / ε - 1)

/-- The primitive of the truncated identity. -/
noncomputable def truncSq (ε t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, truncId ε s

variable {ε t : ℝ}

lemma contDiff_truncId (ε : ℝ) : ContDiff ℝ ∞ (truncId ε) := by
  unfold truncId
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma truncId_eq_zero (hε : 0 < ε) (ht : -ε ≤ t) : truncId ε t = 0 := by
  rw [truncId, Real.smoothTransition.zero_of_nonpos, mul_zero]
  have : -t / ε ≤ 1 := (div_le_one hε).2 (by linarith)
  linarith

lemma truncId_eq_self (hε : 0 < ε) (ht : t ≤ -(2 * ε)) : truncId ε t = t := by
  rw [truncId, Real.smoothTransition.one_of_one_le, mul_one]
  have : 2 ≤ -t / ε := (le_div_iff₀ hε).2 (by linarith)
  linarith

lemma truncId_nonpos (hε : 0 < ε) (t : ℝ) : truncId ε t ≤ 0 := by
  rcases le_or_gt (-ε) t with h | h
  · exact (truncId_eq_zero hε h).le
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.smoothTransition.nonneg _)

lemma abs_truncId_le (ε t : ℝ) : |truncId ε t| ≤ |t| := by
  rw [truncId, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)

lemma monotone_truncId (hε : 0 < ε) : Monotone (truncId ε) := by
  intro s t hst
  rcases le_or_gt (-ε) t with h | h
  · rw [truncId_eq_zero hε h]
    exact truncId_nonpos hε s
  · have h1 : Real.smoothTransition (-t / ε - 1) ≤ Real.smoothTransition (-s / ε - 1) :=
      Real.smoothTransition.monotone (by gcongr)
    calc truncId ε s ≤ t * Real.smoothTransition (-s / ε - 1) :=
          mul_le_mul_of_nonneg_right hst (Real.smoothTransition.nonneg _)
      _ ≤ truncId ε t := mul_le_mul_of_nonpos_left h1 (by linarith)

lemma deriv_truncId_nonneg (hε : 0 < ε) (t : ℝ) : 0 ≤ deriv (truncId ε) t :=
  (monotone_truncId hε).deriv_nonneg

lemma tendsto_truncId (ht : t ≤ 0) : Tendsto (fun ε => truncId ε t) (𝓝[>] 0) (𝓝 t) := by
  rcases ht.eq_or_lt with rfl | h
  · simp [truncId]
  · refine tendsto_const_nhds.congr' ?_
    have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < -t / 2 :=
      (eventually_lt_nhds (by linarith)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, self_mem_nhdsWithin] with ε hε1 hε0
    exact (truncId_eq_self hε0 (by linarith)).symm

lemma deriv_truncSq (ε : ℝ) : deriv (truncSq ε) = truncId ε := by
  funext t
  exact (contDiff_truncId ε).continuous.deriv_integral _ 0 t

lemma contDiff_truncSq (ε : ℝ) : ContDiff ℝ ∞ (truncSq ε) := by
  rw [contDiff_infty_iff_deriv, deriv_truncSq]
  exact ⟨fun t => ((contDiff_truncId ε).continuous.integral_hasStrictDerivAt 0
    t).hasDerivAt.differentiableAt, contDiff_truncId ε⟩

lemma truncSq_eq_zero (hε : 0 < ε) (ht : -ε ≤ t) : truncSq ε t = 0 := by
  rw [truncSq]
  refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs => truncId_eq_zero hε ?_)
  rcases le_total 0 t with h | h
  · rw [uIoc_of_le h] at hs
    linarith [hs.1]
  · rw [uIoc_of_ge h] at hs
    linarith [hs.1]

/-- The integral of the determinant along a segment from a rank-one background. -/
lemma integral_segment_scalar (m : ℕ) (a b : ℝ) :
    ∫ θ in (0 : ℝ)..1, (θ ^ (m + 1) * a + (1 - θ) * θ ^ m * b) =
      a / (m + 2) + b / ((m + 1) * (m + 2)) := by
  have h1 : ∀ θ : ℝ, θ ^ (m + 1) * a + (1 - θ) * θ ^ m * b =
      θ ^ (m + 1) * (a - b) + θ ^ m * b := fun θ => by ring
  simp only [h1]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, integral_pow, integral_pow]
  have h2 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (m : ℝ) + 2 ≠ 0 := by positivity
  have h4 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
  push_cast
  simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, sub_zero]
  field_simp
  ring

end ReverseSquareKnapp
