-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.SurfaceFromSector.Graph

/-!
# The homogeneous phase of the cone over a convex graph
-/

@[expose] public section

namespace ReverseSquareKnapp.SurfaceSection

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

variable {n : ℕ}

/-- The point `ξ / ⟪ξ, ν⟫ - ν` of the hyperplane `ν^⊥`. -/
noncomputable def slope (ν ξ : Space n) : Space n := ⟪ξ, ν⟫⁻¹ • ξ - ν

/-- The homogeneous extension of degree one of `g`. -/
noncomputable def conePhase (ν : Space n) (g : Space n → ℝ) (ξ : Space n) : ℝ :=
  ⟪ξ, ν⟫ * g (slope ν ξ)

/-- The open cone over `W`. -/
def coneDomain (ν : Space n) (W : Set (Space n)) : Set (Space n) :=
  {ξ | 0 < ⟪ξ, ν⟫ ∧ slope ν ξ ∈ W}

theorem slope_smul (ν : Space n) {r : ℝ} (hr : 0 < r) (ξ : Space n) :
    slope ν (r • ξ) = slope ν ξ := by
  rw [slope, slope, real_inner_smul_left, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hr.ne', mul_one]

theorem contDiffAt_slope (ν : Space n) {ξ : Space n} (hξ : 0 < ⟪ξ, ν⟫) :
    ContDiffAt ℝ ∞ (slope ν) ξ := by
  have h1 : ContDiffAt ℝ ∞ (fun ξ : Space n => ⟪ξ, ν⟫) ξ :=
    contDiffAt_id.inner ℝ contDiffAt_const
  exact ((h1.inv hξ.ne').smul contDiffAt_id).sub contDiffAt_const

theorem isOpen_coneDomain (ν : Space n) {W : Set (Space n)} (hW : IsOpen W) :
    IsOpen (coneDomain ν W) := by
  rw [isOpen_iff_mem_nhds]
  intro ξ hξ
  have h1 : ContinuousAt (fun ξ : Space n => ⟪ξ, ν⟫) ξ := by fun_prop
  exact (h1.eventually (lt_mem_nhds hξ.1)).and
    ((contDiffAt_slope ν hξ.1).continuousAt.eventually (hW.mem_nhds hξ.2))

theorem hasDerivAt_slope_line (ν ξ v : Space n) {τ : ℝ} (hτ : ⟪ξ + τ • v, ν⟫ ≠ 0) :
    HasDerivAt (fun τ : ℝ => slope ν (ξ + τ • v))
      (⟪ξ + τ • v, ν⟫⁻¹ • (v - ⟪v, ν⟫ • (slope ν (ξ + τ • v) + ν))) τ := by
  have h1 : HasDerivAt (fun τ : ℝ => ⟪ξ + τ • v, ν⟫) ⟪v, ν⟫ τ := by
    simpa using (hasDerivAt_line ξ v τ).inner ℝ (hasDerivAt_const τ ν)
  have h2 := ((h1.inv hτ).smul (hasDerivAt_line ξ v τ)).sub_const ν
  refine h2.congr_deriv ?_
  simp only [slope, sub_add_cancel, smul_sub, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

theorem hessian_conePhase {ν : Space n} {g : Space n → ℝ} {ξ : Space n} (hξ : 0 < ⟪ξ, ν⟫)
    (hg : ContDiffAt ℝ 2 g (slope ν ξ)) (v : Space n) :
    iteratedFDeriv ℝ 2 (conePhase ν g) ξ ![v, v] = ⟪ξ, ν⟫⁻¹ *
      iteratedFDeriv ℝ 2 g (slope ν ξ)
        ![v - ⟪v, ν⟫ • (slope ν ξ + ν), v - ⟪v, ν⟫ • (slope ν ξ + ν)] := by
  have hsl := (contDiffAt_slope ν hξ).of_le two_le_infty
  have hi : ContDiffAt ℝ 2 (fun ξ : Space n => ⟪ξ, ν⟫) ξ :=
    contDiffAt_id.inner ℝ contDiffAt_const
  have hφ : ContDiffAt ℝ 2 (conePhase ν g) ξ := hi.mul (hg.comp ξ hsl)
  have hs : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => ⟪ξ + τ • v, ν⟫) ⟪v, ν⟫ τ := fun τ => by
    simpa using (hasDerivAt_line ξ v τ).inner ℝ (hasDerivAt_const τ ν)
  have hpos : ∀ᶠ y in 𝓝 ξ, 0 < ⟪y, ν⟫ := hi.continuousAt.eventually (lt_mem_nhds hξ)
  have hgd : ∀ᶠ y in 𝓝 ξ, DifferentiableAt ℝ g (slope ν y) := by
    refine hsl.continuousAt.eventually ?_
    filter_upwards [hg.eventually (by simp)] with y hy using hy.differentiableAt (by simp)
  refine hessian_eq_of_line (k := fun τ => ⟪v, ν⟫ * g (slope ν (ξ + τ • v)) +
    fderiv ℝ g (slope ν (ξ + τ • v)) (v - ⟪v, ν⟫ • (slope ν (ξ + τ • v) + ν))) hφ ?_ ?_
  · filter_upwards [(tendsto_line ξ v).eventually (hpos.and hgd)] with τ hτ
    have h1 := hτ.2.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_slope_line ν ξ v hτ.1.ne')
    refine ((hs τ).mul h1).congr_deriv ?_
    rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hτ.1.ne', one_mul]
    rfl
  · have e0 : ξ + (0 : ℝ) • v = ξ := by rw [zero_smul, add_zero]
    have d1 := hasDerivAt_slope_line ν ξ v (τ := 0) (by rw [e0]; exact hξ.ne')
    rw [e0] at d1
    set w := v - ⟪v, ν⟫ • (slope ν ξ + ν) with hw
    have a1 : HasFDerivAt g (fderiv ℝ g (slope ν ξ)) (slope ν (ξ + (0 : ℝ) • v)) := by
      rw [e0]; exact (hg.differentiableAt (by simp)).hasFDerivAt
    have a2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (slope ν ξ))
        (slope ν (ξ + (0 : ℝ) • v)) := by
      rw [e0]
      exact ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    have b1 : HasDerivAt (fun τ : ℝ => g (slope ν (ξ + τ • v)))
        (fderiv ℝ g (slope ν ξ) (⟪ξ, ν⟫⁻¹ • w)) 0 := a1.comp_hasDerivAt (0 : ℝ) d1
    have b2 : HasDerivAt (fun τ : ℝ => fderiv ℝ g (slope ν (ξ + τ • v)))
        (fderiv ℝ (fderiv ℝ g) (slope ν ξ) (⟪ξ, ν⟫⁻¹ • w)) 0 := a2.comp_hasDerivAt (0 : ℝ) d1
    have b3 : HasDerivAt (fun τ : ℝ => v - ⟪v, ν⟫ • (slope ν (ξ + τ • v) + ν))
        (0 - ⟪v, ν⟫ • (⟪ξ, ν⟫⁻¹ • w)) 0 :=
      (hasDerivAt_const (0 : ℝ) v).sub ((d1.add_const ν).const_smul ⟪v, ν⟫)
    have b4 := (b1.const_mul ⟪v, ν⟫).add (b2.clm_apply b3)
    refine b4.congr_deriv ?_
    rw [e0, ← hw, iteratedFDeriv_two_apply]
    simp only [zero_sub, map_neg, map_smul, smul_eq_mul, smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring

/-- The cone over a graph that is strictly convex along `ν^⊥` has an admissible phase. -/
theorem isHomogeneousPhase_conePhase {ν : Space n} (hν : ‖ν‖ = 1) {g : Space n → ℝ}
    {W : Set (Space n)} (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W)
    (hpos : ∀ y ∈ W, ∀ w : Space n, ⟪w, ν⟫ = 0 → w ≠ 0 → 0 < iteratedFDeriv ℝ 2 g y ![w, w]) :
    IsHomogeneousPhase (conePhase ν g) (coneDomain ν W) where
  isOpen := isOpen_coneDomain ν hW
  zero_notMem h := by simpa using h.1
  cone r hr ξ hξ := by
    refine ⟨?_, ?_⟩
    · rw [real_inner_smul_left]; exact mul_pos hr hξ.1
    · rw [slope_smul ν hr]; exact hξ.2
  smooth ξ hξ := by
    have h1 : ContDiffAt ℝ ∞ (fun ξ : Space n => ⟪ξ, ν⟫) ξ :=
      contDiffAt_id.inner ℝ contDiffAt_const
    exact (h1.mul ((hg.contDiffAt (hW.mem_nhds hξ.2)).comp ξ
      (contDiffAt_slope ν hξ.1))).contDiffWithinAt
  homogeneous r hr ξ hξ := by
    rw [conePhase, conePhase, slope_smul ν hr, real_inner_smul_left, mul_assoc]
  hessian ξ hξ v hξv hv := by
    rw [hessian_conePhase hξ.1 ((hg.contDiffAt (hW.mem_nhds hξ.2)).of_le two_le_infty)]
    have e : slope ν ξ + ν = ⟪ξ, ν⟫⁻¹ • ξ := sub_add_cancel _ _
    rw [e]
    refine mul_pos (inv_pos.2 hξ.1) (hpos _ hξ.2 _ ?_ ?_)
    · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, inv_mul_cancel₀ hξ.1.ne',
        mul_one, sub_self]
    · intro h0
      have h1 := sub_eq_zero.1 h0
      have hξ0 : ξ ≠ 0 := by rintro rfl; simpa using hξ.1
      have h2 : ⟪v, ν⟫ * (⟪ξ, ν⟫⁻¹ * ‖ξ‖ ^ 2) = 0 := by
        rw [h1, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hξv
        exact hξv
      have h3 : ⟪ξ, ν⟫⁻¹ * ‖ξ‖ ^ 2 ≠ 0 :=
        mul_ne_zero (inv_ne_zero hξ.1.ne') (pow_ne_zero _ (norm_ne_zero_iff.2 hξ0))
      rw [(mul_eq_zero.1 h2).resolve_right h3, zero_smul] at h1
      exact hv h1

end ReverseSquareKnapp.SurfaceSection
