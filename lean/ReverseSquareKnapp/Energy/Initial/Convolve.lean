-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Proofs.Prelude

/-! # Smoothness and derivative bounds of convolutions with slowly varying kernels, and of powers -/
@[expose] public section

namespace ReverseSquareKnapp.InitialStep

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem integrable_conv {J : E → ℝ} {φ : E → F} {C' : ℝ} {μ : Measure E}
    (hJ : ∀ X, Integrable (fun y => J (X - y)) μ) (hφ : Continuous φ)
    (hb0 : ∀ x, ‖φ x‖ ≤ C' * J x) (X : E) : Integrable (fun y => φ (X - y)) μ := by
  have h1 : Continuous fun y => φ (X - y) := by fun_prop
  exact ((hJ X).const_mul C').mono' h1.aestronglyMeasurable (Eventually.of_forall fun y => hb0 _)

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem slow_bound {J : E → ℝ} {G : Type*} [NormedAddCommGroup G] {φ : E → G} {r C C' : ℝ}
    (hC' : 0 ≤ C') (hslow : ∀ x y, ‖y‖ ≤ r → J (x + y) ≤ C * J x) (hb0 : ∀ x, ‖φ x‖ ≤ C' * J x)
    {X X' : E} (hX : X' ∈ Metric.ball X r) (y : E) : ‖φ (X' - y)‖ ≤ C' * (C * J (X - y)) := by
  have h1 : X' - y = (X - y) + (X' - X) := by abel
  refine (hb0 _).trans (mul_le_mul_of_nonneg_left ?_ hC')
  rw [h1]
  exact hslow _ _ (mem_ball_iff_norm.1 hX).le

theorem hasFDerivAt_conv {J : E → ℝ} {φ : E → F} {r C C' : ℝ} {μ : Measure E} (hr : 0 < r)
    (hC' : 0 ≤ C') (hJ : ∀ X, Integrable (fun y => J (X - y)) μ)
    (hslow : ∀ x y, ‖y‖ ≤ r → J (x + y) ≤ C * J x) (hφ : ContDiff ℝ 1 φ)
    (hb0 : ∀ x, ‖φ x‖ ≤ C' * J x) (hb1 : ∀ x, ‖fderiv ℝ φ x‖ ≤ C' * J x) (X : E) :
    HasFDerivAt (fun X => ∫ y, φ (X - y) ∂μ) (∫ y, fderiv ℝ φ (X - y) ∂μ) X := by
  have h1 : ∀ X, Continuous fun y => φ (X - y) := fun X => by
    have := hφ.continuous
    fun_prop
  have h2 : Continuous fun y => fderiv ℝ φ (X - y) := by
    have := hφ.continuous_fderiv one_ne_zero
    fun_prop
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds X hr)
    (bound := fun y => C' * (C * J (X - y))) (Eventually.of_forall fun X => (h1 X).aestronglyMeasurable)
    (integrable_conv hJ hφ.continuous hb0 X) h2.aestronglyMeasurable
    (Eventually.of_forall fun y X' hX' => slow_bound hC' hslow hb1 hX' y)
    (((hJ X).const_mul C).const_mul C') (Eventually.of_forall fun y X' _ => ?_)
  have h3 : HasFDerivAt φ (fderiv ℝ φ (X' - y)) (X' - y) :=
    (hφ.differentiable one_ne_zero _).hasFDerivAt
  exact (hasFDerivAt_comp_sub y).2 h3

omit [NormedSpace ℝ E] in
theorem continuous_conv {J : E → ℝ} {φ : E → F} {r C C' : ℝ} {μ : Measure E} (hr : 0 < r)
    (hC' : 0 ≤ C') (hJ : ∀ X, Integrable (fun y => J (X - y)) μ)
    (hslow : ∀ x y, ‖y‖ ≤ r → J (x + y) ≤ C * J x) (hφ : Continuous φ)
    (hb0 : ∀ x, ‖φ x‖ ≤ C' * J x) : Continuous (fun X => ∫ y, φ (X - y) ∂μ) := by
  refine continuous_iff_continuousAt.2 fun X => ?_
  have h1 : ∀ X, Continuous fun y => φ (X - y) := fun X => by fun_prop
  refine continuousAt_of_dominated (bound := fun y => C' * (C * J (X - y)))
    (Eventually.of_forall fun X => (h1 X).aestronglyMeasurable) ?_
    (((hJ X).const_mul C).const_mul C') (Eventually.of_forall fun y => ?_)
  · filter_upwards [Metric.ball_mem_nhds X hr] with X' hX'
    exact Eventually.of_forall fun y => slow_bound hC' hslow hb0 hX' y
  · have : Continuous fun X => φ (X - y) := by fun_prop
    exact this.continuousAt

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem norm_conv_le {J : E → ℝ} {φ : E → F} {C' : ℝ} {μ : Measure E}
    (hJ : ∀ X, Integrable (fun y => J (X - y)) μ) (hb0 : ∀ x, ‖φ x‖ ≤ C' * J x) (X : E) :
    ‖∫ y, φ (X - y) ∂μ‖ ≤ C' * ∫ y, J (X - y) ∂μ := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le ((hJ X).const_mul C') (Eventually.of_forall fun y => hb0 _)

/-- The convolution with a slowly varying kernel is of class `C²`, with the relative derivative bounds
of the kernel. -/
theorem conv_bounds {J : E → ℝ} {r C a₁ a₂ : ℝ} {μ : Measure E} (hr : 0 < r) (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) (hJ : ∀ X, Integrable (fun y => J (X - y)) μ) (hJ0 : ∀ x, 0 < J x)
    (hslow : ∀ x y, ‖y‖ ≤ r → J (x + y) ≤ C * J x) (hJs : ContDiff ℝ 2 J)
    (h1 : ∀ x, ‖fderiv ℝ J x‖ ≤ a₁ * J x) (h2 : ∀ x, ‖fderiv ℝ (fderiv ℝ J) x‖ ≤ a₂ * J x) :
    ContDiff ℝ 2 (fun X => ∫ y, J (X - y) ∂μ) ∧
      (∀ X, ‖fderiv ℝ (fun X => ∫ y, J (X - y) ∂μ) X‖ ≤ a₁ * ∫ y, J (X - y) ∂μ) ∧
      ∀ X, ‖fderiv ℝ (fderiv ℝ (fun X => ∫ y, J (X - y) ∂μ)) X‖ ≤ a₂ * ∫ y, J (X - y) ∂μ := by
  set A := 1 + a₁ + a₂ with hA
  have hA0 : 0 ≤ A := by positivity
  have k0 : ∀ x, ‖J x‖ ≤ A * J x := fun x => by
    rw [Real.norm_of_nonneg (hJ0 x).le]
    nlinarith [hJ0 x, mul_nonneg ha₁ (hJ0 x).le, mul_nonneg ha₂ (hJ0 x).le]
  have k1 : ∀ x, ‖fderiv ℝ J x‖ ≤ A * J x := fun x => by
    nlinarith [h1 x, hJ0 x, mul_nonneg ha₁ (hJ0 x).le, mul_nonneg ha₂ (hJ0 x).le]
  have k2 : ∀ x, ‖fderiv ℝ (fderiv ℝ J) x‖ ≤ A * J x := fun x => by
    nlinarith [h2 x, hJ0 x, mul_nonneg ha₁ (hJ0 x).le, mul_nonneg ha₂ (hJ0 x).le]
  have hJ1 : ContDiff ℝ 1 (fderiv ℝ J) := hJs.fderiv_right (by norm_num)
  have d1 := fun X => hasFDerivAt_conv hr hA0 hJ hslow (hJs.of_le (by norm_num)) k0 k1 X
  have d2 := fun X => hasFDerivAt_conv hr hA0 hJ hslow hJ1 k1 k2 X
  have e1 : fderiv ℝ (fun X => ∫ y, J (X - y) ∂μ) = fun X => ∫ y, fderiv ℝ J (X - y) ∂μ :=
    funext fun X => (d1 X).fderiv
  have e2 : fderiv ℝ (fun X => ∫ y, fderiv ℝ J (X - y) ∂μ) =
      fun X => ∫ y, fderiv ℝ (fderiv ℝ J) (X - y) ∂μ := funext fun X => (d2 X).fderiv
  refine ⟨?_, fun X => ?_, fun X => ?_⟩
  · have h3 : ContDiff ℝ 1 (fun X => ∫ y, fderiv ℝ J (X - y) ∂μ) := by
      rw [contDiff_one_iff_fderiv, e2]
      exact ⟨fun X => (d2 X).differentiableAt,
        continuous_conv hr hA0 hJ hslow (hJ1.continuous_fderiv one_ne_zero) k2⟩
    have h4 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
    rw [h4, contDiff_succ_iff_fderiv]
    refine ⟨fun X => (d1 X).differentiableAt, by simp, ?_⟩
    rw [e1]
    exact h3
  · rw [e1]
    exact norm_conv_le hJ h1 X
  · rw [e1, e2]
    exact norm_conv_le hJ h2 X

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem norm_smul_add_le [NormedSpace ℝ E] {t : ℝ} (ht : 0 ≤ t) (u v : E) :
    ‖t • u + v‖ ≤ t * ‖u‖ + ‖v‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg ht]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Powers with exponent in `[0, 1]` keep the relative derivative bounds. -/
theorem rpow_bounds {g : E → ℝ} {a θ : ℝ} (hg : ContDiff ℝ 2 g) (hpos : ∀ x, 0 < g x) (ha : 0 ≤ a)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (h1 : ∀ x, ‖fderiv ℝ g x‖ ≤ a * g x)
    (h2 : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ a ^ 2 * g x) :
    ContDiff ℝ 2 (fun x => g x ^ θ) ∧ (∀ x, ‖fderiv ℝ (fun x => g x ^ θ) x‖ ≤ a * g x ^ θ) ∧
      ∀ x, ‖fderiv ℝ (fderiv ℝ (fun x => g x ^ θ)) x‖ ≤ 2 * a ^ 2 * g x ^ θ := by
  have hd : ∀ x, HasFDerivAt g (fderiv ℝ g x) x := fun x =>
    (hg.differentiable two_ne_zero x).hasFDerivAt
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hd2 : ∀ x, HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x := fun x =>
    (hg1.differentiable one_ne_zero x).hasFDerivAt
  have e1 : fderiv ℝ (fun x => g x ^ θ) = fun x => (θ * g x ^ (θ - 1)) • fderiv ℝ g x :=
    funext fun x => ((hd x).rpow_const (Or.inl (hpos x).ne')).fderiv
  have p1 : ∀ x, g x ^ (θ - 1) * g x = g x ^ θ := fun x => by
    rw [← Real.rpow_add_one (hpos x).ne']
    congr 1
    ring
  have p2 : ∀ x, g x ^ (θ - 1 - 1) * g x = g x ^ (θ - 1) := fun x => by
    rw [← Real.rpow_add_one (hpos x).ne']
    congr 1
    ring
  have q1 : ∀ x, 0 < g x ^ (θ - 1) := fun x => Real.rpow_pos_of_pos (hpos x) _
  have q2 : ∀ x, 0 < g x ^ (θ - 1 - 1) := fun x => Real.rpow_pos_of_pos (hpos x) _
  have q0 : ∀ x, 0 < g x ^ θ := fun x => Real.rpow_pos_of_pos (hpos x) _
  refine ⟨hg.rpow_const_of_ne fun x => (hpos x).ne', fun x => ?_, fun x => ?_⟩
  · rw [e1, norm_smul, Real.norm_of_nonneg (mul_nonneg hθ (q1 x).le)]
    calc θ * g x ^ (θ - 1) * ‖fderiv ℝ g x‖ ≤ 1 * g x ^ (θ - 1) * (a * g x) := by
          gcongr
          · exact mul_nonneg zero_le_one (q1 x).le
          · exact (q1 x).le
          · exact h1 x
      _ = a * g x ^ θ := by rw [← p1 x]; ring
  · have e2 := (((hd x).rpow_const (p := θ - 1) (Or.inl (hpos x).ne')).const_mul θ).smul (hd2 x)
    have e3 : fderiv ℝ (fun x => (θ * g x ^ (θ - 1)) • fderiv ℝ g x) x =
        (θ * g x ^ (θ - 1)) • fderiv ℝ (fderiv ℝ g) x +
          (θ • ((θ - 1) * g x ^ (θ - 1 - 1)) • fderiv ℝ g x).smulRight (fderiv ℝ g x) := e2.fderiv
    rw [e1, e3]
    refine (norm_smul_add_le (E := E →L[ℝ] E →L[ℝ] ℝ) (mul_nonneg hθ (q1 x).le) _ _).trans ?_
    have b1 : θ * g x ^ (θ - 1) * ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ a ^ 2 * g x ^ θ := by
      calc θ * g x ^ (θ - 1) * ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ 1 * g x ^ (θ - 1) * (a ^ 2 * g x) := by
            gcongr
            · exact mul_nonneg zero_le_one (q1 x).le
            · exact (q1 x).le
            · exact h2 x
        _ = a ^ 2 * g x ^ θ := by rw [← p1 x]; ring
    have b2 : ‖(θ • ((θ - 1) * g x ^ (θ - 1 - 1)) • fderiv ℝ g x).smulRight (fderiv ℝ g x)‖ ≤
        a ^ 2 * g x ^ θ := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_smul, norm_mul,
        Real.norm_of_nonneg hθ, Real.norm_of_nonneg (q2 x).le]
      have h3 : ‖θ - 1‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      calc θ * (‖θ - 1‖ * g x ^ (θ - 1 - 1) * ‖fderiv ℝ g x‖) * ‖fderiv ℝ g x‖
          ≤ 1 * (1 * g x ^ (θ - 1 - 1) * (a * g x)) * (a * g x) := by
            have := (q2 x).le
            have := (hpos x).le
            gcongr
            · exact h1 x
            · exact h1 x
        _ = a ^ 2 * (g x ^ (θ - 1 - 1) * g x * g x) := by ring
        _ = a ^ 2 * g x ^ θ := by rw [p2, p1]
    linarith

end ReverseSquareKnapp.InitialStep
