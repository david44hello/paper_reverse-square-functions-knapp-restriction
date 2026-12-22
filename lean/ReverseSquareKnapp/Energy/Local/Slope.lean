-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Chart
public import ReverseSquareKnapp.Square.FreeFromPeriodic.Geometry

/-! # Slopes of directions close to the last axis -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

/-- The last unit vector. -/
noncomputable def lastVec (d : ℕ) : Space (d + 1) := EuclideanSpace.single (Fin.last d) 1

/-- The first `d` coordinates. -/
def initPart (u : Space (d + 1)) : Space d := WithLp.toLp 2 fun j => u j.castSucc

theorem ofSlope_last_local (κ : ℝ) (v : Space d) : ofSlope κ v (Fin.last d) = κ := by
  simp [ofSlope]

theorem ofSlope_castSucc_local (κ : ℝ) (v : Space d) (j : Fin d) :
    ofSlope κ v j.castSucc = κ * v j := by
  simp [ofSlope]

theorem height_smul_local (r : ℝ) (ζ : Space (d + 1)) : height (r • ζ) = r * height ζ := by
  simp [height]

theorem slope_smul_local {r : ℝ} (hr : r ≠ 0) (ζ : Space (d + 1)) : slope (r • ζ) = slope ζ := by
  ext j
  simp only [slope, PiLp.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ hr

theorem height_smul_ofSlope_local {ζ : Space (d + 1)} (hζ : height ζ ≠ 0) :
    height ζ • ofSlope 1 (slope ζ) = ζ := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [PiLp.smul_apply, ofSlope_last_local, smul_eq_mul, mul_one, height]
  · rw [PiLp.smul_apply, ofSlope_castSucc_local, one_mul, smul_eq_mul]
    exact mul_div_cancel₀ _ hζ

theorem norm_sq_eq_init_height (u : Space (d + 1)) :
    ‖u‖ ^ 2 = ‖initPart u‖ ^ 2 + height u ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [initPart, height]

theorem norm_initPart_le (u : Space (d + 1)) : ‖initPart u‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg u)
  rw [norm_sq_eq_init_height]
  nlinarith [sq_nonneg (height u)]

theorem abs_height_le (u : Space (d + 1)) : |height u| ≤ ‖u‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg u)
  rw [norm_sq_eq_init_height]
  nlinarith [sq_nonneg ‖initPart u‖]

theorem initPart_sub (u w : Space (d + 1)) : initPart (u - w) = initPart u - initPart w := by
  ext j
  simp [initPart]

theorem height_sub_local (u w : Space (d + 1)) : height (u - w) = height u - height w := by
  simp [height]

@[simp] theorem height_lastVec : height (lastVec d) = 1 := by
  simp [height, lastVec]

@[simp] theorem initPart_lastVec : initPart (lastVec d) = 0 := by
  ext j
  simp [initPart, lastVec]

@[simp] theorem slope_lastVec : slope (lastVec d) = 0 := by
  ext j
  simp [slope, lastVec]

theorem slope_eq_smul_init (u : Space (d + 1)) : slope u = (height u)⁻¹ • initPart u := by
  ext j
  simp [slope, initPart, height, div_eq_inv_mul]

theorem half_le_height {u : Space (d + 1)} (hu : ‖u - lastVec d‖ ≤ 1 / 2) : 1 / 2 ≤ height u := by
  have h := (abs_height_le (u - lastVec d)).trans hu
  rw [height_sub_local, height_lastVec] at h
  linarith [(abs_le.1 h).1]

/-- The slope is Lipschitz near the last axis. -/
theorem norm_slope_sub_le {u w : Space (d + 1)} (hu : ‖u - lastVec d‖ ≤ 1 / 2)
    (hw : ‖w - lastVec d‖ ≤ 1 / 2) : ‖slope u - slope w‖ ≤ 4 * ‖u - w‖ := by
  have h1 := half_le_height hu
  have h2 := half_le_height hw
  have h3 : ‖initPart w‖ ≤ 1 / 2 := by
    have := (norm_initPart_le (w - lastVec d)).trans hw
    rwa [initPart_sub, initPart_lastVec, sub_zero] at this
  have h4 : ‖initPart u - initPart w‖ ≤ ‖u - w‖ := by
    rw [← initPart_sub]
    exact norm_initPart_le _
  have h5 : |height u - height w| ≤ ‖u - w‖ := by
    rw [← height_sub_local]
    exact abs_height_le _
  have hu0 : 0 < height u := by linarith
  have hw0 : 0 < height w := by linarith
  have h6 : (height u)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hu0 two_pos]
    linarith
  have h7 : (height w)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hw0 two_pos]
    linarith
  have h8 : slope u - slope w = (height u)⁻¹ • (initPart u - initPart w) +
      (-((height u)⁻¹ * (height w)⁻¹ * (height u - height w))) • initPart w := by
    rw [slope_eq_smul_init, slope_eq_smul_init, smul_sub, sub_add, ← sub_smul]
    congr 2
    field_simp
    ring
  rw [h8]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_neg, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu0), abs_of_pos (inv_pos.2 hw0)]
  calc (height u)⁻¹ * ‖initPart u - initPart w‖ +
        (height u)⁻¹ * (height w)⁻¹ * |height u - height w| * ‖initPart w‖
      ≤ 2 * ‖u - w‖ + 2 * 2 * ‖u - w‖ * (1 / 2) := by gcongr
    _ = 4 * ‖u - w‖ := by ring

theorem norm_slope_le {u : Space (d + 1)} (hu : ‖u - lastVec d‖ ≤ 1 / 2) :
    ‖slope u‖ ≤ 4 * ‖u - lastVec d‖ := by
  have h := norm_slope_sub_le hu (w := lastVec d) (by simp)
  rwa [slope_lastVec, sub_zero] at h

theorem norm_ofSlope_sub (v w : Space d) : ‖ofSlope 1 v - ofSlope 1 w‖ = ‖v - w‖ := by
  have h1 : initPart (ofSlope 1 v - ofSlope 1 w) = v - w := by
    ext j
    simp [initPart, ofSlope_castSucc_local]
  have h2 : height (ofSlope 1 v - ofSlope 1 w) = 0 := by
    rw [height_sub_local, height, height, ofSlope_last_local, ofSlope_last_local, sub_self]
  have h3 := norm_sq_eq_init_height (ofSlope 1 v - ofSlope 1 w)
  rw [h1, h2, zero_pow two_ne_zero, add_zero] at h3
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3

theorem one_le_norm_ofSlope (v : Space d) : 1 ≤ ‖ofSlope 1 v‖ := by
  have h := abs_height_le (ofSlope 1 v)
  rwa [height, ofSlope_last_local, abs_one] at h

theorem normalize_ofSlope_slope {u : Space (d + 1)} (hu : ‖u‖ = 1) (h0 : 0 < height u) :
    ‖ofSlope 1 (slope u)‖⁻¹ • ofSlope 1 (slope u) = u := by
  have h1 := height_smul_ofSlope_local h0.ne'
  have h2 : height u * ‖ofSlope 1 (slope u)‖ = 1 := by
    have h := congrArg norm h1
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos h0, hu] at h
  rw [← eq_inv_of_mul_eq_one_left h2, h1]

/-- Unit vectors in the upper half space are separated at most twice as much as their slopes. -/
theorem norm_sub_le_slope {u w : Space (d + 1)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hu0 : 0 < height u) (hw0 : 0 < height w) : ‖u - w‖ ≤ 2 * ‖slope u - slope w‖ := by
  have h1 := one_le_norm_ofSlope (slope u)
  have h2 := one_le_norm_ofSlope (slope w)
  have h3 := FreePer.norm_normalize_sub_le (x := ofSlope 1 (slope u)) (y := ofSlope 1 (slope w))
    (norm_pos_iff.1 (by linarith)) (norm_pos_iff.1 (by linarith))
  rw [normalize_ofSlope_slope hu hu0, normalize_ofSlope_slope hw hw0, norm_ofSlope_sub] at h3
  refine h3.trans (mul_le_of_le_one_right (by positivity) ?_)
  exact inv_le_one_of_one_le₀ h2

/-- There is a rotation that maps the last axis to a given unit vector. -/
theorem exists_rotation_lastVec {θ : Space (d + 1)} (hθ : ‖θ‖ = 1) :
    ∃ R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1), R (lastVec d) = θ := by
  refine ⟨(ℝ ∙ (lastVec d - θ))ᗮ.reflection, Submodule.reflection_sub ?_⟩
  rw [hθ, lastVec]
  simp

end ReverseSquareKnapp
