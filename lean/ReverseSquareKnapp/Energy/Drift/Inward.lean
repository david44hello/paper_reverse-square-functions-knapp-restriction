-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Drift.Calculus

/-! # The test function for the inward bound

With `u = s²`, `v = R²`, `2a = α` and `2c = l` the function is
`u^a (v^{-c} - 2 · 9^{-c} + 9^{-2c} v^c) - (9b²/4)^a v^{-c}`. In terms of `t = 1 - (R/3)^l` and
`m = (3b/2s)^α` it is `s^α R^{-l} (t² - m)`. -/

@[expose] public section

namespace ReverseSquareKnapp

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

/-- The inward test function. -/
noncomputable def inTest (a c b : ℝ) (z : Space 3) : ℝ :=
  (z 1 ^ 2 + z 2 ^ 2) ^ a * ((z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) ^ (-c) - 2 * 9 ^ (-c) +
      (9 ^ (-c)) ^ 2 * (z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) ^ c) -
    (9 * b ^ 2 / 4) ^ a * (z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) ^ (-c)

/-- The quantity `(R/3)^l`. -/
noncomputable def inRatio (c : ℝ) (z : Space 3) : ℝ :=
  9 ^ (-c) * (z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) ^ c

theorem inRatio_mul {c : ℝ} {z : Space 3} (hz : 0 < z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) :
    inRatio c z * (z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) ^ (-c) = 9 ^ (-c) := by
  rw [inRatio, mul_assoc, ← Real.rpow_add hz, add_neg_cancel, Real.rpow_zero, mul_one]

theorem inTest_eq {a c b m : ℝ} {z : Space 3} (hu : 0 < z 1 ^ 2 + z 2 ^ 2)
    (hm : m * (z 1 ^ 2 + z 2 ^ 2) ^ a = (9 * b ^ 2 / 4) ^ a) :
    inTest a c b z = (z 1 ^ 2 + z 2 ^ 2) ^ a * (z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) ^ (-c) *
      ((1 - inRatio c z) ^ 2 - m) := by
  have hv : 0 < z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2) := by positivity
  have h := inRatio_mul (c := c) hv
  have hq : inRatio c z = 9 ^ (-c) * (z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) ^ c := rfl
  rw [inTest, ← hm]
  linear_combination ((z 1 ^ 2 + z 2 ^ 2) ^ a * (2 - inRatio c z)) * h -
    ((z 1 ^ 2 + z 2 ^ 2) ^ a * 9 ^ (-c)) * hq

theorem inner_smul_combination (G H : Space 3) (x y e w : ℝ) :
    ⟪x • G, y • H + 0 + e • w • H⟫ = x * (y + e * w) * ⟪G, H⟫ := by
  rw [inner_add_right, inner_add_right, inner_zero_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
  ring

theorem hasGradLap_inTest {a c b m W : ℝ} {z : Space 3} (hu : 0 < z 1 ^ 2 + z 2 ^ 2)
    (hm : m * (z 1 ^ 2 + z 2 ^ 2) ^ a = (9 * b ^ 2 / 4) ^ a)
    (hW : W * (z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) = (z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) ^ (-c)) :
    HasGradLap (inTest a c b) z
      ((c * (z 1 ^ 2 + z 2 ^ 2) ^ a * W * (inRatio c z ^ 2 - 1 + m)) • ((2 : ℝ) • z) +
        (a * (z 1 ^ 2 + z 2 ^ 2) ^ (a - 1) *
          ((z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) ^ (-c) * (1 - inRatio c z) ^ 2)) •
        ((2 : ℝ) • (z 1 • EuclideanSpace.single 1 1 + z 2 • EuclideanSpace.single 2 1)))
      ((z 1 ^ 2 + z 2 ^ 2) ^ a * W * (2 * c * (2 * c - 1) * (1 - m) +
          2 * c * (2 * c + 1) * inRatio c z ^ 2 + 8 * a * c * (inRatio c z ^ 2 - 1)) +
        4 * a ^ 2 * (z 1 ^ 2 + z 2 ^ 2) ^ (a - 1) *
          ((z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) ^ (-c) * (1 - inRatio c z) ^ 2)) := by
  have hv : 0 < z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2) := by positivity
  have h1 := ((HasGradLap.normRpow hv (-c)).add
    (HasGradLap.const (-(2 * 9 ^ (-c))) z)).add
      ((HasGradLap.normRpow hv c).const_mul ((9 ^ (-c)) ^ 2))
  have h2 := ((HasGradLap.axisRpow hu a).mul h1).add
    ((HasGradLap.normRpow hv (-c)).const_mul (-(9 * b ^ 2 / 4) ^ a))
  have hD := inRatio_mul (c := c) hv
  have hq : inRatio c z = 9 ^ (-c) * (z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) ^ c := rfl
  have e1 : (z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) ^ (-c - 1) = W :=
    mul_right_cancel₀ hv.ne' ((rpow_sub_one_mul_base hv _).trans hW.symm)
  have e2 : (9 ^ (-c)) ^ 2 * (z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) ^ (c - 1) = inRatio c z ^ 2 * W := by
    refine mul_right_cancel₀ hv.ne' ?_
    rw [mul_assoc, rpow_sub_one_mul_base hv, mul_assoc, hW]
    linear_combination -(9 ^ (-c)) * hq - inRatio c z * hD
  have e3 : (z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) ^ (-c) - 2 * 9 ^ (-c) +
      (9 ^ (-c)) ^ 2 * (z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) ^ c =
      (z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) ^ (-c) * (1 - inRatio c z) ^ 2 := by
    linear_combination (2 - inRatio c z) * hD - (9 ^ (-c)) * hq
  have e4 := rpow_sub_one_mul_base hu a
  refine (h2.congr_grad ?_ ?_).congr (Eventually.of_forall fun x => ?_)
  · rw [e1, ← hm]
    have e5 : ∀ w : Space 3, ((9 : ℝ) ^ (-c)) ^ 2 •
        (c * (z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) ^ (c - 1)) • w = (c * (inRatio c z ^ 2 * W)) • w := by
      intro w; rw [← e2, smul_smul]; congr 1; ring
    rw [e5, ← e3]
    module
  · rw [inner_smul_combination, inner_axisGrad_normGrad, e1, ← hm]
    linear_combination ((z 1 ^ 2 + z 2 ^ 2) ^ a * (2 * c * (2 * c + 1)) +
      8 * a * c * ((z 1 ^ 2 + z 2 ^ 2) ^ (a - 1) * (z 1 ^ 2 + z 2 ^ 2))) * e2 +
      (4 * a ^ 2 * (z 1 ^ 2 + z 2 ^ 2) ^ (a - 1)) * e3 +
      (8 * a * c * W * (inRatio c z ^ 2 - 1)) * e4
  · simp only [inTest]; ring

/-! ### Real inequalities -/

/-- The drift terms of the inward test function. Here `r = s / R`. -/
theorem inTest_drift_le {a c m q A X P W p s R : ℝ} {U V : Space 3} (hs : 0 < s) (hR : 0 < R)
    (hp : p = s⁻¹) (hU : ‖U‖ = 2 * s) (hV : ‖V‖ = R) (ha : 0 ≤ a) (hc : 0 ≤ c) (hX : 0 ≤ X)
    (hP : 0 ≤ P) (hA : A = X * s ^ 2) (hW : W * R ^ 2 = P) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hm0 : 0 ≤ m) (hm : m ≤ (1 - q) ^ 2) :
    p * ‖(c * A * W * (q ^ 2 - 1 + m)) • ((2 : ℝ) • V) + (a * X * (P * (1 - q) ^ 2)) • U‖ +
        p ^ 2 * (A * P * ((1 - q) ^ 2 - m)) ≤
      X * P * ((1 + 2 * a) * (1 - q) ^ 2 + 4 * c * (s / R) * (1 - q)) := by
  have hp0 : 0 < p := by rw [hp]; positivity
  have hps : p * s = 1 := by rw [hp]; field_simp
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hWe : W = P / R ^ 2 := by rw [← hW]; field_simp
  have hW0 : 0 ≤ W := by rw [hWe]; positivity
  have h1 : ‖(c * A * W * (q ^ 2 - 1 + m)) • ((2 : ℝ) • V) + (a * X * (P * (1 - q) ^ 2)) • U‖ ≤
      c * A * W * (2 * (1 - q)) * (2 * R) + a * X * (P * (1 - q) ^ 2) * (2 * s) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_smul, hV, Real.norm_eq_abs, Real.norm_eq_abs, abs_two, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ c * A * W)]
      have h2 : |q ^ 2 - 1 + m| ≤ 2 * (1 - q) := by
        rw [abs_le]; constructor <;> nlinarith
      gcongr
    · rw [norm_smul, hU, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h2 : p * (c * A * W * (2 * (1 - q)) * (2 * R) + a * X * (P * (1 - q) ^ 2) * (2 * s)) =
      X * P * (2 * a * (1 - q) ^ 2 + 4 * c * (s / R) * (1 - q)) := by
    rw [hA, hWe, hp]; field_simp; ring
  have h3 : p ^ 2 * (A * P * ((1 - q) ^ 2 - m)) = X * P * ((1 - q) ^ 2 - m) := by
    rw [hA]; linear_combination (X * P * ((1 - q) ^ 2 - m)) * (p * s + 1) * hps
  have h4 := mul_le_mul_of_nonneg_left h1 hp0.le
  have h5 : 0 ≤ X * P * m := by positivity
  linarith

/-- The lower bound where `m ≤ 1/2`. -/
theorem in_real_near {a c ζ m q r N : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 32) (hc : c = 1 / 2 + 8 * a)
    (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ a ^ 2 / 4) (hq1 : q ≤ 1) (hr : 0 ≤ r) (hm : m ≤ 1 / 2)
    (hN : N ≤ (1 + 2 * a) * (1 - q) ^ 2 + 4 * c * r * (1 - q)) :
    a ^ 2 * (1 - q) ^ 2 ≤ r ^ 2 * (2 * c * (2 * c - 1) * (1 - m) + 2 * c * (2 * c + 1) * q ^ 2 +
      8 * a * c * (q ^ 2 - 1)) + 4 * a ^ 2 * (1 - q) ^ 2 - ζ * N := by
  have hc0 : 1 / 2 ≤ c := by linarith
  have hc1 : c ≤ 3 / 4 := by linarith
  have h1 : N ≤ 3 * ((1 - q) ^ 2 + r ^ 2) := by
    have h2 : 4 * c * r * (1 - q) ≤ 3 * (r * (1 - q)) := by
      have : 0 ≤ r * (1 - q) := mul_nonneg hr (by linarith)
      nlinarith
    nlinarith [sq_nonneg (r - (1 - q)), sq_nonneg (1 - q)]
  have h3 : ζ * N ≤ a ^ 2 / 4 * (3 * ((1 - q) ^ 2 + r ^ 2)) :=
    (mul_le_mul_of_nonneg_left h1 hζ0).trans (by gcongr)
  have h4 : 4 * a * r ^ 2 ≤ r ^ 2 * (2 * c * (2 * c - 1) * (1 - m) +
      2 * c * (2 * c + 1) * q ^ 2 + 8 * a * c * (q ^ 2 - 1)) := by
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
    have h5 : 2 * c * (2 * c - 1) * (1 - m) = 32 * a * c * (1 - m) := by rw [hc]; ring
    have h6 : 16 * a * c ≤ 32 * a * c * (1 - m) := by
      have : 0 ≤ a * c := by positivity
      nlinarith
    have h7 : 0 ≤ 2 * c * (2 * c + 1) * q ^ 2 := by positivity
    have h8 : 0 ≤ 8 * a * c * q ^ 2 := by positivity
    nlinarith
  have h9 : a ^ 2 * r ^ 2 ≤ a * r ^ 2 := by gcongr; nlinarith
  have h10 : 0 ≤ a ^ 2 * (1 - q) ^ 2 := by positivity
  have h11 : 0 ≤ a * r ^ 2 := by positivity
  linarith

theorem in_real_common {a c m q r : ℝ} (ha : 0 < a) (hc : c = 1 / 2 + 8 * a) (ha1 : a ≤ 1 / 32)
    (hm : m ≤ 1) : -(6 * a * r ^ 2) ≤ r ^ 2 * (2 * c * (2 * c - 1) * (1 - m) +
      2 * c * (2 * c + 1) * q ^ 2 + 8 * a * c * (q ^ 2 - 1)) := by
  have hc0 : 1 / 2 ≤ c := by linarith
  have hc1 : c ≤ 3 / 4 := by linarith
  rw [show -(6 * a * r ^ 2) = r ^ 2 * -(6 * a) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
  have h5 : 2 * c * (2 * c - 1) * (1 - m) = 32 * (a * c) * (1 - m) := by rw [hc]; ring
  have h6 : 0 ≤ 32 * (a * c) * (1 - m) := mul_nonneg (by positivity) (by linarith)
  have h7 : 0 ≤ 2 * c * (2 * c + 1) * q ^ 2 := by positivity
  have h8 : 0 ≤ 8 * a * c * q ^ 2 := by positivity
  nlinarith

theorem in_real_drift {a c ζ q r N : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 32) (hc : c = 1 / 2 + 8 * a)
    (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ a ^ 2 / 4) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hN : N ≤ (1 + 2 * a) * (1 - q) ^ 2 + 4 * c * r * (1 - q)) :
    ζ * N ≤ a ^ 2 * (1 + r) := by
  have h1 : (1 - q) ^ 2 ≤ 1 := by nlinarith
  have h2 : r * (1 - q) ≤ r := by nlinarith
  have h3 : N ≤ 4 * (1 + r) := by nlinarith
  calc ζ * N ≤ ζ * (4 * (1 + r)) := by gcongr
    _ ≤ a ^ 2 / 4 * (4 * (1 + r)) := by gcongr
    _ = _ := by ring

/-- The lower bound where `(1 - q)² > 1/2` and `r` is small. -/
theorem in_real_far {a c ζ m q r N : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 32) (hc : c = 1 / 2 + 8 * a)
    (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ a ^ 2 / 4) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr : 0 ≤ r)
    (hr1 : r ≤ a / 2) (hm : m ≤ 1) (ht : 1 / 2 ≤ (1 - q) ^ 2)
    (hN : N ≤ (1 + 2 * a) * (1 - q) ^ 2 + 4 * c * r * (1 - q)) :
    0 ≤ r ^ 2 * (2 * c * (2 * c - 1) * (1 - m) + 2 * c * (2 * c + 1) * q ^ 2 +
      8 * a * c * (q ^ 2 - 1)) + 4 * a ^ 2 * (1 - q) ^ 2 - ζ * N := by
  have h1 := in_real_common (r := r) (q := q) ha hc ha1 hm
  have h2 := in_real_drift ha ha1 hc hζ0 hζ hq0 hq1 hr (by linarith) hN
  have h3 : a ^ 2 * (1 / 2) ≤ a ^ 2 * (1 - q) ^ 2 := by gcongr
  have h4 : 6 * a * r ^ 2 ≤ 6 * a * (a / 2) ^ 2 := by gcongr
  have h5 : a ^ 2 * (1 + r) ≤ a ^ 2 * (1 + 1 / 64) := by gcongr; linarith
  have h6 : a ^ 2 * a ≤ a ^ 2 * (1 / 32) := by gcongr
  nlinarith [sq_nonneg a]

/-- The lower bound everywhere on the positive set. -/
theorem in_real_bad {a c ζ m q r N : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 32) (hc : c = 1 / 2 + 8 * a)
    (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ a ^ 2 / 4) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr : 0 ≤ r)
    (hr1 : r ≤ 1) (hm : m ≤ 1)
    (hN : N ≤ (1 + 2 * a) * (1 - q) ^ 2 + 4 * c * r * (1 - q)) :
    -1 ≤ r ^ 2 * (2 * c * (2 * c - 1) * (1 - m) + 2 * c * (2 * c + 1) * q ^ 2 +
      8 * a * c * (q ^ 2 - 1)) + 4 * a ^ 2 * (1 - q) ^ 2 - ζ * N := by
  have h1 := in_real_common (r := r) (q := q) ha hc ha1 hm
  have h2 := in_real_drift ha ha1 hc hζ0 hζ hq0 hq1 hr hr1 hN
  have h3 : 0 ≤ a ^ 2 * (1 - q) ^ 2 := by positivity
  have h4 : 6 * a * r ^ 2 ≤ 6 * (1 / 32) * 1 ^ 2 := by gcongr
  have h5 : a ^ 2 * (1 + r) ≤ (1 / 32) ^ 2 * (1 + 1) := by gcongr
  linarith

/-! ### The inward test function -/

theorem inRatio_eq {c : ℝ} (z : Space 3) : inRatio c z = (‖z‖ ^ 2 / 9) ^ c := by
  rw [inRatio, norm_sq_three, Real.div_rpow (by positivity) (by norm_num),
    Real.rpow_neg (by norm_num)]
  ring

theorem inRatio_nonneg (c : ℝ) (z : Space 3) : 0 ≤ inRatio c z := by
  rw [inRatio_eq]; positivity

theorem inRatio_lt_one {c : ℝ} (hc : 0 < c) {z : Space 3} (hz : ‖z‖ < 3) : inRatio c z < 1 := by
  rw [inRatio_eq]
  refine Real.rpow_lt_one (by positivity) ?_ hc
  nlinarith [norm_nonneg z]

/-- Facts on the positive set of the inward test function. -/
theorem inTest_pos {a c b : ℝ} {z : Space 3} (ha : 0 < a) (hc : 0 < c) (hb : 0 < b)
    (hbz : b < √(z 1 ^ 2 + z 2 ^ 2)) (hz : ‖z‖ < 3) (hpos : 0 < inTest a c b z) :
    (9 * b ^ 2 / 4) ^ a < (1 - inRatio c z) ^ 2 * (z 1 ^ 2 + z 2 ^ 2) ^ a ∧
      3 * b / 2 < √(z 1 ^ 2 + z 2 ^ 2) := by
  have hu : 0 < z 1 ^ 2 + z 2 ^ 2 := Real.sqrt_pos.1 (hb.trans hbz)
  have hv : 0 < z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2) := by positivity
  have hua : 0 < (z 1 ^ 2 + z 2 ^ 2) ^ a := by positivity
  have hm : (9 * b ^ 2 / 4) ^ a / (z 1 ^ 2 + z 2 ^ 2) ^ a * (z 1 ^ 2 + z 2 ^ 2) ^ a =
      (9 * b ^ 2 / 4) ^ a := by field_simp
  rw [inTest_eq hu hm] at hpos
  have h1 : (9 * b ^ 2 / 4) ^ a / (z 1 ^ 2 + z 2 ^ 2) ^ a < (1 - inRatio c z) ^ 2 :=
    sub_pos.1 (pos_of_mul_pos_right hpos (by positivity))
  rw [div_lt_iff₀ hua] at h1
  refine ⟨h1, Real.lt_sqrt_of_sq_lt ?_⟩
  have h2 : (1 - inRatio c z) ^ 2 ≤ 1 := by
    nlinarith [inRatio_nonneg c z, inRatio_lt_one hc hz]
  have h3 : (9 * b ^ 2 / 4) ^ a < (z 1 ^ 2 + z 2 ^ 2) ^ a := by nlinarith
  have h4 := (Real.rpow_lt_rpow_iff (by positivity) hu.le ha).1 h3
  linarith

/-- If `(3b/2s)^α > 1/2` then `s ≤ (a/2) R` for `R ≥ C b`. -/
theorem in_ratio_small {a b u R : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (h : u ^ a < 2 * (9 * b ^ 2 / 4) ^ a) (hR : 3 * 2 ^ (1 / a) / a * b ≤ R) :
    √u ≤ a / 2 * R := by
  have hK : (1 : ℝ) ≤ 2 ^ (1 / a) := Real.one_le_rpow (by norm_num) (by positivity)
  set K : ℝ := 2 ^ (1 / a) with hKdef
  have h1 : u ≤ K * (9 * b ^ 2 / 4) := by
    rw [← Real.rpow_le_rpow_iff hu.le (by positivity) ha, Real.mul_rpow (by positivity)
      (by positivity), hKdef, ← Real.rpow_mul (by norm_num), one_div_mul_cancel ha.ne',
      Real.rpow_one]
    exact h.le
  have h2 : a / 2 * (3 * K / a * b) = 3 / 2 * K * b := by field_simp
  have h3 : 3 / 2 * K * b ≤ a / 2 * R := by rw [← h2]; gcongr
  refine le_trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) h3
  have h4 : K * b ^ 2 ≤ K ^ 2 * b ^ 2 := by gcongr; nlinarith
  nlinarith

/-- The density of the weak inequality for the inward test function. -/
theorem inTest_lower {a c b ζ : ℝ} {z : Space 3} (ha : 0 < a) (ha1 : a ≤ 1 / 32)
    (hc : c = 1 / 2 + 8 * a) (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ a ^ 2 / 4) (hb : 0 < b)
    (hbz : b < √(z 1 ^ 2 + z 2 ^ 2)) (hz : ‖z‖ < 3) (hpos : 0 < inTest a c b z) :
    ∃ G L, HasGradLap (inTest a c b) z G L ∧
      (2 * (9 * b ^ 2 / 4) ^ a ≤ (z 1 ^ 2 + z 2 ^ 2) ^ a →
        (z 1 ^ 2 + z 2 ^ 2) ^ (a - 1) * (‖z‖ ^ 2) ^ (-c) * (a ^ 2 * (1 - inRatio c z) ^ 2) ≤
          L - ζ * ((√(z 1 ^ 2 + z 2 ^ 2))⁻¹ * ‖G‖ +
            (√(z 1 ^ 2 + z 2 ^ 2))⁻¹ ^ 2 * inTest a c b z)) ∧
      (3 * 2 ^ (1 / a) / a * b ≤ ‖z‖ →
        0 ≤ L - ζ * ((√(z 1 ^ 2 + z 2 ^ 2))⁻¹ * ‖G‖ +
          (√(z 1 ^ 2 + z 2 ^ 2))⁻¹ ^ 2 * inTest a c b z)) ∧
      -((z 1 ^ 2 + z 2 ^ 2) ^ (a - 1) * (‖z‖ ^ 2) ^ (-c)) ≤
        L - ζ * ((√(z 1 ^ 2 + z 2 ^ 2))⁻¹ * ‖G‖ +
          (√(z 1 ^ 2 + z 2 ^ 2))⁻¹ ^ 2 * inTest a c b z) := by
  have hc0 : 0 < c := by linarith
  have hu : 0 < z 1 ^ 2 + z 2 ^ 2 := Real.sqrt_pos.1 (hb.trans hbz)
  have hv : 0 < z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2) := by positivity
  have hR2 := norm_sq_three z
  have hR : 0 < ‖z‖ := by
    refine lt_of_le_of_ne (norm_nonneg z) fun h => ?_
    rw [← h] at hR2; norm_num at hR2; linarith
  obtain ⟨hM, -⟩ := inTest_pos ha hc0 hb hbz hz hpos
  set u := z 1 ^ 2 + z 2 ^ 2 with hudef
  set A := u ^ a with hA
  have hA0 : 0 < A := by positivity
  set M := (9 * b ^ 2 / 4) ^ a with hMdef
  have hM0 : 0 < M := by positivity
  set P := (z 0 ^ 2 + u) ^ (-c) with hP
  have hP0 : 0 < P := by positivity
  set q := inRatio c z with hq
  have hq0 : 0 ≤ q := inRatio_nonneg c z
  have hq1 : q ≤ 1 := (inRatio_lt_one hc0 hz).le
  have hm : M / A * A = M := by field_simp
  set m := M / A with hmdef
  have hm0 : 0 ≤ m := by positivity
  have hmt : m ≤ (1 - q) ^ 2 := by rw [hmdef, div_le_iff₀ hA0]; exact hM.le
  have hm1 : m ≤ 1 := hmt.trans (by nlinarith)
  have hW : P / (z 0 ^ 2 + u) * (z 0 ^ 2 + u) = P := by field_simp
  have hW' : P / (z 0 ^ 2 + u) * ‖z‖ ^ 2 = P := by rw [hR2, hW]
  have hs : 0 < √u := Real.sqrt_pos.2 hu
  have hs2 : √u ^ 2 = u := Real.sq_sqrt hu.le
  have hX0 : 0 < u ^ (a - 1) := by positivity
  have hAX : A = u ^ (a - 1) * √u ^ 2 := by rw [hs2, rpow_sub_one_mul_base hu]
  have hN := inTest_drift_le (m := m) (q := q) (a := a) (c := c) (V := z)
    (U := (2 : ℝ) • (z 1 • EuclideanSpace.single 1 1 + z 2 • EuclideanSpace.single 2 1))
    hs hR rfl (norm_axisGrad z) rfl ha.le hc0.le hX0.le hP0.le hAX hW' hq0 hq1 hm0 hmt
  refine ⟨_, _, hasGradLap_inTest hu hm hW, ?_⟩
  rw [inTest_eq hu hm, hR2]
  set r := √u / ‖z‖ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one hR]
    refine Real.sqrt_le_iff.2 ⟨hR.le, ?_⟩
    rw [hR2]; nlinarith [sq_nonneg (z 0)]
  set X := u ^ (a - 1) with hX
  set N := (√u)⁻¹ * ‖(c * A * (P / (z 0 ^ 2 + u)) * (q ^ 2 - 1 + m)) • ((2 : ℝ) • z) +
    (a * X * (P * (1 - q) ^ 2)) •
      ((2 : ℝ) • (z 1 • EuclideanSpace.single 1 1 + z 2 • EuclideanSpace.single 2 1))‖ +
    (√u)⁻¹ ^ 2 * (A * P * ((1 - q) ^ 2 - m)) with hNdef
  have hXP : 0 < X * P := by positivity
  have hN2 : N / (X * P) ≤ (1 + 2 * a) * (1 - q) ^ 2 + 4 * c * r * (1 - q) := by
    rw [div_le_iff₀ hXP, mul_comm]; exact hN
  have hQ : A * (P / (z 0 ^ 2 + u)) * (2 * c * (2 * c - 1) * (1 - m) +
        2 * c * (2 * c + 1) * q ^ 2 + 8 * a * c * (q ^ 2 - 1)) +
      4 * a ^ 2 * X * (P * (1 - q) ^ 2) - ζ * N =
      X * P * (r ^ 2 * (2 * c * (2 * c - 1) * (1 - m) + 2 * c * (2 * c + 1) * q ^ 2 +
        8 * a * c * (q ^ 2 - 1)) + 4 * a ^ 2 * (1 - q) ^ 2 - ζ * (N / (X * P))) := by
    have h1 : A * (P / (z 0 ^ 2 + u)) = X * P * r ^ 2 := by
      rw [hr, div_pow, hR2, hAX]; ring
    have h2 : X * P * (N / (X * P)) = N := by field_simp
    rw [h1]
    linear_combination ζ * h2
  rw [hQ]
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_left (in_real_near ha ha1 hc hζ0 hζ hq1 hr0 ?_ hN2) hXP.le
    rw [hmdef, div_le_iff₀ hA0]; linarith
  · refine mul_nonneg hXP.le ?_
    by_cases hm2 : m ≤ 1 / 2
    · exact le_trans (by positivity) (in_real_near ha ha1 hc hζ0 hζ hq1 hr0 hm2 hN2)
    · have hm3 : 1 / 2 < m := not_le.1 hm2
      refine in_real_far ha ha1 hc hζ0 hζ hq0 hq1 hr0 ?_ hm1 (by linarith) hN2
      rw [hr, div_le_iff₀ hR]
      refine in_ratio_small ha hb hu ?_ h
      rw [hmdef, lt_div_iff₀ hA0] at hm3
      linarith
  · have h1 := mul_le_mul_of_nonneg_left
      (in_real_bad ha ha1 hc hζ0 hζ hq0 hq1 hr0 hr1 hm1 hN2) hXP.le
    linarith

/-- The open set on which the inward test function is used. -/
def inRegion (b : ℝ) : Set (Space 3) := {z | b < √(z 1 ^ 2 + z 2 ^ 2) ∧ ‖z‖ < 3}

theorem isOpen_inRegion (b : ℝ) : IsOpen (inRegion b) :=
  (isOpen_lt continuous_const continuous_axis).inter (isOpen_lt continuous_norm continuous_const)

theorem axis_le_norm (z : Space 3) : √(z 1 ^ 2 + z 2 ^ 2) ≤ ‖z‖ := by
  refine Real.sqrt_le_iff.2 ⟨norm_nonneg z, ?_⟩
  rw [norm_sq_three]; nlinarith [sq_nonneg (z 0)]

theorem contDiffAt_inTest {a c b : ℝ} {z : Space 3} (hz : 0 < z 1 ^ 2 + z 2 ^ 2) :
    ContDiffAt ℝ ∞ (inTest a c b) z := by
  have hv : z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2) ≠ 0 := by positivity
  have h1 : ContDiffAt ℝ ∞ (fun x : Space 3 => (x 1 ^ 2 + x 2 ^ 2) ^ a) z :=
    ContDiffAt.rpow_const_of_ne (by fun_prop) hz.ne'
  have h2 : ∀ e : ℝ, ContDiffAt ℝ ∞
      (fun x : Space 3 => (x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2)) ^ e) z := fun e =>
    ContDiffAt.rpow_const_of_ne (by fun_prop) hv
  exact (h1.mul (((h2 (-c)).sub contDiffAt_const).add (contDiffAt_const.mul (h2 c)))).sub
    (contDiffAt_const.mul (h2 (-c)))

theorem isCompact_inTest {a c b ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hb : 0 < b) (hε : 0 < ε) :
    IsCompact {z | z ∈ inRegion b ∧ ε ≤ inTest a c b z} := by
  refine isCompact_superlevel (isCompact_shell (3 * b / 2) 3) ?_ ?_ ?_
  · intro z hz
    exact (contDiffAt_inTest (Real.sqrt_pos.1 (lt_of_lt_of_le (by positivity) hz.1))
      ).continuousAt.continuousWithinAt
  · intro z hz hεz
    exact ⟨(inTest_pos ha hc hb hz.1 hz.2 (hε.trans_le hεz)).2.le, hz.2.le⟩
  · intro z hz hεz
    refine ⟨by linarith [hz.1], lt_of_le_of_ne hz.2 fun h => ?_⟩
    have hu : 0 < z 1 ^ 2 + z 2 ^ 2 := Real.sqrt_pos.1 (lt_of_lt_of_le (by positivity) hz.1)
    have hua : 0 < (z 1 ^ 2 + z 2 ^ 2) ^ a := by positivity
    have hq : inRatio c z = 1 := by rw [inRatio_eq, h]; norm_num
    have h1 : inTest a c b z = (z 1 ^ 2 + z 2 ^ 2) ^ a *
        (z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) ^ (-c) *
          ((1 - inRatio c z) ^ 2 - (9 * b ^ 2 / 4) ^ a / (z 1 ^ 2 + z 2 ^ 2) ^ a) :=
      inTest_eq hu (by field_simp)
    have h2 : 0 ≤ (z 1 ^ 2 + z 2 ^ 2) ^ a * (z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) ^ (-c) *
        ((9 * b ^ 2 / 4) ^ a / (z 1 ^ 2 + z 2 ^ 2) ^ a) := by positivity
    rw [h1, hq] at hεz
    linarith

theorem rpow_neg_ge {v c : ℝ} (hv : 0 < v) (hv9 : v ≤ 9) (hc : 0 ≤ c) :
    (9 : ℝ) ^ (-c) ≤ v ^ (-c) :=
  Real.rpow_le_rpow_of_nonpos hv hv9 (by linarith)

/-- On the band the inward test function is bounded below. -/
theorem inTest_band {a c b σ : ℝ} {z : Space 3} (ha : 0 < a) (ha1 : a ≤ 1 / 32)
    (hc : c = 1 / 2 + 8 * a) (hσ : σ = a / 2)
    (hb : (9 * b ^ 2 / 4) ^ a ≤ (σ ^ 2) ^ a / 20) (hT : |z 0| ≤ 2)
    (h1 : σ ≤ √(z 1 ^ 2 + z 2 ^ 2)) (h2 : √(z 1 ^ 2 + z 2 ^ 2) ≤ 2 * σ) :
    ‖z‖ < 3 ∧ 1 / 10 ≤ (1 - inRatio c z) ^ 2 ∧
      2 * (9 * b ^ 2 / 4) ^ a ≤ (z 1 ^ 2 + z 2 ^ 2) ^ a ∧
      (σ ^ 2) ^ a * 9 ^ (-c) / 20 ≤ inTest a c b z := by
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hu : 0 < z 1 ^ 2 + z 2 ^ 2 := Real.sqrt_pos.1 (hσ0.trans_le h1)
  have hs2 := Real.sq_sqrt hu.le
  have hu1 : σ ^ 2 ≤ z 1 ^ 2 + z 2 ^ 2 := by rw [← hs2]; gcongr
  have hu2 : z 1 ^ 2 + z 2 ^ 2 ≤ (2 * σ) ^ 2 := by rw [← hs2]; gcongr
  have hz0 : z 0 ^ 2 ≤ 2 ^ 2 := by rw [← sq_abs]; gcongr
  have hσ1 : (2 * σ) ^ 2 ≤ (1 / 32) ^ 2 := by rw [hσ]; gcongr; linarith
  have hv : ‖z‖ ^ 2 ≤ 9 * 0.67 ^ 2 := by rw [norm_sq_three]; norm_num at hσ1 hz0 ⊢; linarith
  have hz3 : ‖z‖ < 3 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) (hv.trans_lt (by norm_num))
  have hq : inRatio c z ≤ 0.67 := by
    rw [inRatio_eq]
    calc (‖z‖ ^ 2 / 9) ^ c ≤ (0.67 ^ 2 : ℝ) ^ c := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
          rw [div_le_iff₀ (by norm_num)]; linarith
      _ ≤ (0.67 ^ 2 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      _ = 0.67 := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]
  have ht : 1 / 10 ≤ (1 - inRatio c z) ^ 2 := by
    have : (0.33 : ℝ) ≤ 1 - inRatio c z := by linarith
    calc (1 / 10 : ℝ) ≤ 0.33 ^ 2 := by norm_num
      _ ≤ _ := by gcongr
  have hua : (σ ^ 2) ^ a ≤ (z 1 ^ 2 + z 2 ^ 2) ^ a := by gcongr
  have hσa : 0 < (σ ^ 2) ^ a := by positivity
  have hua0 : 0 < (z 1 ^ 2 + z 2 ^ 2) ^ a := by positivity
  refine ⟨hz3, ht, by linarith, ?_⟩
  have hP : (9 : ℝ) ^ (-c) ≤ (z 0 ^ 2 + (z 1 ^ 2 + z 2 ^ 2)) ^ (-c) := by
    refine rpow_neg_ge (by positivity) ?_ (by linarith)
    rw [← norm_sq_three]; exact hv.trans (by norm_num)
  have hm : (9 * b ^ 2 / 4) ^ a / (z 1 ^ 2 + z 2 ^ 2) ^ a * (z 1 ^ 2 + z 2 ^ 2) ^ a =
      (9 * b ^ 2 / 4) ^ a := by field_simp
  rw [inTest_eq hu hm]
  have hm2 : (9 * b ^ 2 / 4) ^ a / (z 1 ^ 2 + z 2 ^ 2) ^ a ≤ 1 / 20 := by
    rw [div_le_iff₀ hua0]; linarith
  calc (σ ^ 2) ^ a * 9 ^ (-c) / 20 = (σ ^ 2) ^ a * 9 ^ (-c) * (1 / 20) := by ring
    _ ≤ _ := by gcongr; linarith

end ReverseSquareKnapp
