-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Kernel

/-! # Multipliers with a kernel bounded by the probability kernel -/

@[expose] public section

namespace ReverseSquareKnapp.GaussKer

open MeasureTheory Set Filter Topology Complex
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ}

theorem continuous_trigSum (Λ : Finset (Space n)) (a : Space n → ℂ) :
    Continuous (trigSum Λ a) := by
  unfold trigSum
  fun_prop

theorem norm_trigSum_le (Λ : Finset (Space n)) (a : Space n → ℂ) (x : Space n) :
    ‖trigSum Λ a x‖ ≤ ∑ ξ ∈ Λ, ‖a ξ‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => ?_)
  rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The facts on `J_h` that are used here. -/
theorem bump_facts (n : ℕ) {h : ℝ} (hh : 0 < h) :
    Continuous (bump n h) ∧ (∀ x, 0 < bump n h x) ∧ Integrable (bump n h) ∧
      ∫ x, bump n h x = 1 := by
  obtain ⟨C, _, hC⟩ := exists_bump_bounds n
  obtain ⟨h1, h2, h3, h4, _⟩ := hC h hh
  exact ⟨h1.continuous, h2, h3, h4⟩

theorem integrable_bump_mul {h : ℝ} (hh : 0 < h) {g : Space n → ℝ} (hg : Continuous g) {A : ℝ}
    (hA : ∀ x, |g x| ≤ A) : Integrable fun y => bump n h y * g y := by
  obtain ⟨_, _, h3, _⟩ := bump_facts n hh
  exact h3.mul_bdd (c := A) hg.aestronglyMeasurable (Eventually.of_forall hA)

/-- Jensen's inequality for the square. -/
theorem sq_integral_bump_le {h : ℝ} (hh : 0 < h) {g : Space n → ℝ} (hg : Continuous g) {A : ℝ}
    (hA : ∀ x, |g x| ≤ A) :
    (∫ y, bump n h y * g y) ^ 2 ≤ ∫ y, bump n h y * g y ^ 2 := by
  obtain ⟨_, h2, h3, h4⟩ := bump_facts n hh
  set m := ∫ y, bump n h y * g y with hm
  have i1 := integrable_bump_mul hh hg hA
  have i2 : Integrable fun y => bump n h y * g y ^ 2 :=
    integrable_bump_mul hh (hg.pow 2) (A := A ^ 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hA x) 2
  have h5 : 0 ≤ ∫ y, bump n h y * (g y - m) ^ 2 :=
    integral_nonneg fun y => mul_nonneg (h2 y).le (sq_nonneg _)
  have h6 : ∫ y, bump n h y * (g y - m) ^ 2 =
      (∫ y, bump n h y * g y ^ 2) - 2 * m * m + m ^ 2 := by
    have : (fun y => bump n h y * (g y - m) ^ 2) = fun y =>
        (bump n h y * g y ^ 2 - 2 * m * (bump n h y * g y)) + m ^ 2 * bump n h y := by
      ext y; ring
    have i3 : Integrable fun y => bump n h y * g y ^ 2 - 2 * m * (bump n h y * g y) :=
      i2.sub (i1.const_mul _)
    rw [this, integral_add i3 (h3.const_mul _), integral_sub i2 (i1.const_mul _),
      integral_const_mul, integral_const_mul, h4, ← hm]
    ring
  rw [h6] at h5
  linarith [sq m]

theorem bound_nonneg {k : Space n → ℂ} {B h : ℝ} (hh : 0 < h)
    (hb : ∀ x, ‖k x‖ ≤ B * bump n h x) : 0 ≤ B := by
  obtain ⟨_, h2, _⟩ := bump_facts n hh
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb 0)) (h2 0)

theorem integrable_kernel {k : Space n → ℂ} {B h : ℝ} (hh : 0 < h) (hk : Continuous k)
    (hb : ∀ x, ‖k x‖ ≤ B * bump n h x) : Integrable k := by
  obtain ⟨_, _, h3, _⟩ := bump_facts n hh
  exact (h3.const_mul B).mono' hk.aestronglyMeasurable (Eventually.of_forall hb)

/-- The vector-valued bound: a multiplier with kernel at most `B J_h` acts on square functions. -/
theorem sqrt_sum_multiplier_le {k : Space n → ℂ} {B h : ℝ} (hh : 0 < h) (hk : Continuous k)
    (hb : ∀ x, ‖k x‖ ≤ B * bump n h x) (Λ : Finset (Space n)) {M : ℕ}
    (c : Fin M → Space n → ℂ) (X : Space n) :
    √(∑ j, ‖trigSum Λ (fun ξ => (∫ y, k y * cexp (-(I * (⟪y, ξ⟫ : ℝ)))) * c j ξ) X‖ ^ 2) ≤
      B * ∫ y, bump n h y * √(∑ j, ‖trigSum Λ (c j) (X - y)‖ ^ 2) := by
  have hki := integrable_kernel hh hk hb
  set G : Space n → EuclideanSpace ℂ (Fin M) := fun y =>
    WithLp.toLp 2 fun j => k y * trigSum Λ (c j) (X - y) with hG
  have hGc : Continuous G := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    exact hk.mul ((continuous_trigSum Λ (c j)).comp (continuous_const.sub continuous_id))
  have hGn : ∀ y, ‖G y‖ = ‖k y‖ * √(∑ j, ‖trigSum Λ (c j) (X - y)‖ ^ 2) := fun y => by
    rw [EuclideanSpace.norm_eq]
    simp only [hG, norm_mul, mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hsc : Continuous fun y => √(∑ j, ‖trigSum Λ (c j) (X - y)‖ ^ 2) := by
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ => ?_)
    exact (((continuous_trigSum Λ (c j)).comp (continuous_const.sub continuous_id)).norm).pow 2
  have hsb : ∀ y, |√(∑ j, ‖trigSum Λ (c j) (X - y)‖ ^ 2)| ≤
      √(∑ j, (∑ ξ ∈ Λ, ‖c j ξ‖) ^ 2) := fun y => by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_trigSum_le _ _ _) 2
  have hint := (integrable_bump_mul hh hsc hsb).const_mul B
  have hle : ∀ y, ‖G y‖ ≤ B * (bump n h y * √(∑ j, ‖trigSum Λ (c j) (X - y)‖ ^ 2)) := fun y => by
    rw [hGn, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb y) (Real.sqrt_nonneg _)
  have hGi : Integrable G := hint.mono' hGc.aestronglyMeasurable (Eventually.of_forall hle)
  have hcomp : ∀ j, (∫ y, G y) j =
      trigSum Λ (fun ξ => (∫ y, k y * cexp (-(I * (⟪y, ξ⟫ : ℝ)))) * c j ξ) X := fun j => by
    rw [trigSum_eq_conv hki]
    exact ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin M) →L[ℂ] ℂ).integral_comp_comm hGi).symm
  calc √(∑ j, ‖trigSum Λ (fun ξ => (∫ y, k y * cexp (-(I * (⟪y, ξ⟫ : ℝ)))) * c j ξ) X‖ ^ 2)
      = ‖∫ y, G y‖ := by
        rw [EuclideanSpace.norm_eq]
        simp only [hcomp]
    _ ≤ ∫ y, ‖G y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, B * (bump n h y * √(∑ j, ‖trigSum Λ (c j) (X - y)‖ ^ 2)) :=
        integral_mono hGi.norm hint hle
    _ = _ := integral_const_mul _ _

/-- The scalar bound for squares. -/
theorem sq_multiplier_le {k : Space n → ℂ} {B h : ℝ} (hh : 0 < h) (hk : Continuous k)
    (hb : ∀ x, ‖k x‖ ≤ B * bump n h x) (Λ : Finset (Space n)) (a : Space n → ℂ) (X : Space n) :
    ‖trigSum Λ (fun ξ => (∫ y, k y * cexp (-(I * (⟪y, ξ⟫ : ℝ)))) * a ξ) X‖ ^ 2 ≤
      B ^ 2 * ∫ y, bump n h y * ‖trigSum Λ a (X - y)‖ ^ 2 := by
  have h1 := sqrt_sum_multiplier_le hh hk hb Λ (fun _ : Fin 1 => a) X
  simp only [Finset.univ_unique, Finset.sum_singleton, Real.sqrt_sq (norm_nonneg _)] at h1
  have h2 := sq_integral_bump_le hh (g := fun y => ‖trigSum Λ a (X - y)‖)
    ((continuous_trigSum Λ a).comp (continuous_const.sub continuous_id)).norm
    (A := ∑ ξ ∈ Λ, ‖a ξ‖) fun y => by
      rw [abs_of_nonneg (norm_nonneg _)]; exact norm_trigSum_le _ _ _
  calc _ ≤ (B * ∫ y, bump n h y * ‖trigSum Λ a (X - y)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = B ^ 2 * (∫ y, bump n h y * ‖trigSum Λ a (X - y)‖) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

end ReverseSquareKnapp.GaussKer
