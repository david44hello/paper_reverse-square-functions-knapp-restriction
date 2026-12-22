-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Drift.Calculus

/-! # The test function for the outward bound

With `u = s²` the function is `(u^a - (9b²/4)^a - (4σ²)^{a-k} u^k) cos²(πT/4)`, where `2a = α` and
`k` is large. The last radial term replaces a cutoff: it is negligible for `s ≤ σ`, and the function
is negative for `s > 2σ`. -/

@[expose] public section

namespace ReverseSquareKnapp

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

/-- The radial factor of the outward test function, as a function of `u = s²`. -/
noncomputable def outRadial (a k σ b u : ℝ) : ℝ :=
  u ^ a - (9 * b ^ 2 / 4) ^ a - (4 * σ ^ 2) ^ (a - k) * u ^ k

/-- The outward test function. -/
noncomputable def outTest (a k σ b : ℝ) (z : Space 3) : ℝ :=
  outRadial a k σ b (z 1 ^ 2 + z 2 ^ 2) * Real.cos (Real.pi * z 0 / 4) ^ 2

/-! ### Derivatives -/

theorem hasDerivAt_quarter (T : ℝ) :
    HasDerivAt (fun t : ℝ => Real.pi * t / 4) (Real.pi / 4) T := by
  simpa using ((hasDerivAt_id T).const_mul Real.pi).div_const (4 : ℝ)

theorem timeWeight_hasDerivAt (T : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t / 4) ^ 2)
      (-(Real.pi / 2) * (Real.cos (Real.pi * T / 4) * Real.sin (Real.pi * T / 4))) T := by
  refine ((hasDerivAt_quarter T).cos.pow 2).congr_deriv ?_
  norm_num; ring

theorem timeWeight_hasDerivAt_two (T : ℝ) :
    HasDerivAt
      (fun t : ℝ => -(Real.pi / 2) * (Real.cos (Real.pi * t / 4) * Real.sin (Real.pi * t / 4)))
      (Real.pi ^ 2 / 8 * (1 - 2 * Real.cos (Real.pi * T / 4) ^ 2)) T := by
  refine (((hasDerivAt_quarter T).cos.mul (hasDerivAt_quarter T).sin).const_mul _).congr_deriv ?_
  linear_combination (Real.pi ^ 2 / 8) * Real.sin_sq_add_cos_sq (Real.pi * T / 4)

theorem hasGradLap_timeWeight (z : Space 3) :
    HasGradLap (fun x => Real.cos (Real.pi * x 0 / 4) ^ 2) z
      ((-(Real.pi / 2) * (Real.cos (Real.pi * z 0 / 4) * Real.sin (Real.pi * z 0 / 4))) •
        EuclideanSpace.single 0 1)
      (Real.pi ^ 2 / 8 * (1 - 2 * Real.cos (Real.pi * z 0 / 4) ^ 2)) := by
  refine ((HasGradLap.coord 0 z).comp (φ := fun t => Real.cos (Real.pi * t / 4) ^ 2)
    (ContDiff.contDiffAt (by fun_prop)) (Eventually.of_forall timeWeight_hasDerivAt)
    (timeWeight_hasDerivAt_two (z 0))).congr_grad rfl ?_
  simp

theorem hasGradLap_outRadial {a k σ b : ℝ} {z : Space 3} (hz : 0 < z 1 ^ 2 + z 2 ^ 2) :
    HasGradLap (fun x => outRadial a k σ b (x 1 ^ 2 + x 2 ^ 2)) z
      ((a * (z 1 ^ 2 + z 2 ^ 2) ^ (a - 1) -
          k * ((4 * σ ^ 2) ^ (a - k) * (z 1 ^ 2 + z 2 ^ 2) ^ (k - 1))) •
        ((2 : ℝ) • (z 1 • EuclideanSpace.single 1 1 + z 2 • EuclideanSpace.single 2 1)))
      (4 * a ^ 2 * (z 1 ^ 2 + z 2 ^ 2) ^ (a - 1) -
        4 * k ^ 2 * ((4 * σ ^ 2) ^ (a - k) * (z 1 ^ 2 + z 2 ^ 2) ^ (k - 1))) := by
  have h := ((HasGradLap.axisRpow hz a).add (HasGradLap.const (-(9 * b ^ 2 / 4) ^ a) z)).add
    ((HasGradLap.axisRpow hz k).const_mul (-(4 * σ ^ 2) ^ (a - k)))
  refine (h.congr_grad (by module) (by ring)).congr (Eventually.of_forall fun x => ?_)
  simp only [outRadial]; ring

theorem hasGradLap_outTest {a k σ b : ℝ} {z : Space 3} (hz : 0 < z 1 ^ 2 + z 2 ^ 2) :
    HasGradLap (outTest a k σ b) z
      (outRadial a k σ b (z 1 ^ 2 + z 2 ^ 2) •
          ((-(Real.pi / 2) * (Real.cos (Real.pi * z 0 / 4) * Real.sin (Real.pi * z 0 / 4))) •
            EuclideanSpace.single 0 1) +
        Real.cos (Real.pi * z 0 / 4) ^ 2 •
          ((a * (z 1 ^ 2 + z 2 ^ 2) ^ (a - 1) -
              k * ((4 * σ ^ 2) ^ (a - k) * (z 1 ^ 2 + z 2 ^ 2) ^ (k - 1))) •
            ((2 : ℝ) • (z 1 • EuclideanSpace.single 1 1 + z 2 • EuclideanSpace.single 2 1))))
      (outRadial a k σ b (z 1 ^ 2 + z 2 ^ 2) *
          (Real.pi ^ 2 / 8 * (1 - 2 * Real.cos (Real.pi * z 0 / 4) ^ 2)) +
        Real.cos (Real.pi * z 0 / 4) ^ 2 * (4 * a ^ 2 * (z 1 ^ 2 + z 2 ^ 2) ^ (a - 1) -
          4 * k ^ 2 * ((4 * σ ^ 2) ^ (a - k) * (z 1 ^ 2 + z 2 ^ 2) ^ (k - 1)))) := by
  refine ((hasGradLap_outRadial (a := a) (k := k) (σ := σ) (b := b) hz).mul
    (hasGradLap_timeWeight z)).congr_grad rfl ?_
  simp [inner_smul_left, inner_smul_right, inner_add_left, EuclideanSpace.inner_single_left]

/-! ### Real inequalities -/

theorem abs_mul_le_half {p c : ℝ} : p * |c| ≤ (1 + c ^ 2 * p ^ 2) / 2 := by
  nlinarith [sq_nonneg (p * |c| - 1), sq_abs c]

/-- The drift terms of the outward test function. -/
theorem outTest_drift_le {a k X Y G p s co si : ℝ} {E H : Space 3} (hs : 0 < s) (hp : p = s⁻¹)
    (hE : ‖E‖ = 1) (hH : ‖H‖ = 2 * s) (ha : 0 ≤ a) (hk : 0 ≤ k) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hG : 0 ≤ G) (hGX : G ≤ s ^ 2 * X) (hsi : |si| ≤ 1) :
    p * ‖G • ((-(Real.pi / 2) * (co * si)) • E) + co ^ 2 • ((a * X - k * Y) • H)‖ +
        p ^ 2 * (G * co ^ 2) ≤ G + co ^ 2 * ((2 + 2 * a) * X + 2 * k * Y) := by
  have hp0 : 0 < p := by rw [hp]; positivity
  have hps : p * s = 1 := by rw [hp]; field_simp
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have h1 : ‖G • ((-(Real.pi / 2) * (co * si)) • E) + co ^ 2 • ((a * X - k * Y) • H)‖ ≤
      G * (2 * |co|) + co ^ 2 * ((a * X + k * Y) * (2 * s)) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_smul, hE, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hG, mul_one,
        abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2), abs_mul]
      have h2 : |co| * |si| ≤ |co| := mul_le_of_le_one_right (abs_nonneg _) hsi
      gcongr
      linarith
    · rw [norm_smul, norm_smul, hH, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg co)]
      have h2 : |a * X - k * Y| ≤ a * X + k * Y := by
        rw [abs_le]; constructor <;> nlinarith [mul_nonneg ha hX, mul_nonneg hk hY]
      gcongr
  have h2 : p ^ 2 * G ≤ X := by
    calc p ^ 2 * G ≤ p ^ 2 * (s ^ 2 * X) := by gcongr
      _ = (p * s) ^ 2 * X := by ring
      _ = X := by rw [hps]; ring
  have h3 : p * (G * (2 * |co|)) ≤ G + co ^ 2 * (p ^ 2 * G) := by
    have := mul_le_mul_of_nonneg_left (abs_mul_le_half (p := p) (c := co)) hG
    linarith
  have h4 : p * (co ^ 2 * ((a * X + k * Y) * (2 * s))) = co ^ 2 * (2 * a * X + 2 * k * Y) := by
    linear_combination (co ^ 2 * (2 * a * X + 2 * k * Y)) * hps
  have h5 := mul_le_mul_of_nonneg_left h1 hp0.le
  have h6 := mul_le_mul_of_nonneg_left h2 (sq_nonneg co)
  linarith

theorem pi_sq_div_eight : 1 ≤ Real.pi ^ 2 / 8 ∧ Real.pi ^ 2 / 8 ≤ 5 / 4 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  constructor <;> nlinarith

/-- The lower bound for `s ≤ σ`. -/
theorem out_real_near {a k ζ X Y u G w c N : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 32) (hk : 1 ≤ k)
    (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ a ^ 2 / 4) (hX : 0 < X) (hY0 : 0 ≤ Y)
    (hY : 4 * k ^ 2 * Y ≤ a ^ 2 * X) (hu1 : u ≤ a ^ 2 / 4) (hG : 0 ≤ G)
    (hG1 : G ≤ u * X) (hw : 0 ≤ w) (hc : 1 ≤ c) (hc1 : c ≤ 5 / 4)
    (hN : N ≤ G + w * ((2 + 2 * a) * X + 2 * k * Y)) :
    a ^ 2 * (w * X) ≤ G * (c * (1 - 2 * w)) + w * (4 * a ^ 2 * X - 4 * k ^ 2 * Y) - ζ * N := by
  have ha2 : a ^ 2 ≤ 1 := by nlinarith
  have hwX : 0 ≤ w * X := by positivity
  have h1 : 2 * k * Y ≤ X := by
    have : 2 * k * Y ≤ 4 * k ^ 2 * Y := mul_le_mul_of_nonneg_right (by nlinarith) hY0
    nlinarith
  have h2 : N ≤ G + 4 * (w * X) := by
    have : w * ((2 + 2 * a) * X + 2 * k * Y) ≤ w * (4 * X) := by gcongr; nlinarith
    linarith
  have h3 : ζ * N ≤ G + a ^ 2 * (w * X) := by
    calc ζ * N ≤ ζ * (G + 4 * (w * X)) := by gcongr
      _ = ζ * G + ζ * (4 * (w * X)) := by ring
      _ ≤ 1 * G + a ^ 2 / 4 * (4 * (w * X)) := by gcongr; linarith
      _ = _ := by ring
  have h4 : c * G * w ≤ 5 / 4 * (a ^ 2 / 4) * (w * X) := by
    have : G ≤ a ^ 2 / 4 * X := hG1.trans (by gcongr)
    calc c * G * w ≤ 5 / 4 * (a ^ 2 / 4 * X) * w := by gcongr
      _ = _ := by ring
  have h5 : w * (4 * k ^ 2 * Y) ≤ w * (a ^ 2 * X) := by gcongr
  have h6 : G ≤ c * G := by nlinarith
  have h7 : 0 ≤ a ^ 2 * (w * X) := by positivity
  nlinarith

/-- The lower bound on the band. -/
theorem out_real_far {a k ζ X Y u G w c N : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 32) (hk : 1 ≤ k)
    (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ a ^ 2 / 4) (hX : 0 < X) (hY0 : 0 ≤ Y)
    (hY : Y ≤ X) (hu1 : u ≤ 1) (hG : 0 ≤ G)
    (hG1 : G ≤ u * X) (hw : 0 ≤ w) (hw1 : w ≤ 1) (hc : 1 ≤ c) (hc1 : c ≤ 5 / 4)
    (hN : N ≤ G + w * ((2 + 2 * a) * X + 2 * k * Y)) :
    -((4 * k ^ 2 + 2 * k + 7) * X) ≤
      G * (c * (1 - 2 * w)) + w * (4 * a ^ 2 * X - 4 * k ^ 2 * Y) - ζ * N := by
  have hG2 : G ≤ X := hG1.trans (by nlinarith)
  have h2 : N ≤ X + (3 * X + 2 * k * X) := by
    have h3 : (2 + 2 * a) * X + 2 * k * Y ≤ 3 * X + 2 * k * X := by
      have : 2 * k * Y ≤ 2 * k * X := by gcongr
      nlinarith
    have h4 : w * ((2 + 2 * a) * X + 2 * k * Y) ≤ 1 * (3 * X + 2 * k * X) := by gcongr
    linarith
  have hM : 0 ≤ X + (3 * X + 2 * k * X) := by positivity
  have h3 : ζ * N ≤ 1 * (X + (3 * X + 2 * k * X)) :=
    (mul_le_mul_of_nonneg_left h2 hζ0).trans (by gcongr; nlinarith)
  have h4 : w * (4 * k ^ 2 * Y) ≤ 1 * (4 * k ^ 2 * X) := by gcongr
  have h5 : 0 ≤ w * (4 * a ^ 2 * X) := by positivity
  have h6 : c * G * w ≤ 5 / 4 * X * 1 := by gcongr
  have h7 : 0 ≤ c * G := by positivity
  nlinarith

/-! ### The outward test function -/

theorem outRadial_ratio {a k σ u : ℝ} (hσ : 0 < σ) (hu : 0 < u) :
    (4 * σ ^ 2) ^ (a - k) * u ^ (k - 1) = (u / (4 * σ ^ 2)) ^ (k - a) * u ^ (a - 1) := by
  rw [Real.div_rpow hu.le (by positivity), show a - k = -(k - a) by ring,
    Real.rpow_neg (by positivity), show k - 1 = (k - a) + (a - 1) by ring, Real.rpow_add hu]
  ring

theorem outRadial_eq {a k σ b u : ℝ} (hσ : 0 < σ) (hu : 0 < u) :
    outRadial a k σ b u =
      u ^ a * (1 - (u / (4 * σ ^ 2)) ^ (k - a)) - (9 * b ^ 2 / 4) ^ a := by
  have h := outRadial_ratio (a := a) (k := k) hσ hu
  have h1 := rpow_sub_one_mul_base hu a
  have h2 := rpow_sub_one_mul_base hu k
  rw [outRadial, ← h1, ← h2]
  linear_combination -u * h

theorem outRadial_pos {a k σ b u : ℝ} (ha : 0 < a) (hk : a < k) (hσ : 0 < σ) (hu : 0 < u)
    (h : 0 < outRadial a k σ b u) : 9 * b ^ 2 / 4 < u ∧ u < 4 * σ ^ 2 := by
  rw [outRadial_eq hσ hu] at h
  have h1 : 0 ≤ (9 * b ^ 2 / 4) ^ a := by positivity
  have h2 : 0 ≤ (u / (4 * σ ^ 2)) ^ (k - a) := by positivity
  have h3 : 0 < u ^ a := by positivity
  constructor
  · rw [← Real.rpow_lt_rpow_iff (by positivity) hu.le ha]
    nlinarith
  · by_contra h4
    have h5 : 1 ≤ (u / (4 * σ ^ 2)) ^ (k - a) :=
      Real.one_le_rpow ((one_le_div (by positivity)).2 (not_lt.1 h4)) (by linarith)
    nlinarith

theorem outRadial_le {a k σ b u : ℝ} (hu : 0 < u) :
    outRadial a k σ b u ≤ u * u ^ (a - 1) := by
  rw [mul_comm, rpow_sub_one_mul_base hu, outRadial]
  have h1 : 0 ≤ (9 * b ^ 2 / 4) ^ a := by positivity
  have h2 : 0 ≤ (4 * σ ^ 2) ^ (a - k) * u ^ k := by positivity
  linarith

/-- The density of the weak inequality for the outward test function. -/
theorem outTest_lower {a k σ b ζ : ℝ} {z : Space 3} (ha : 0 < a) (ha1 : a ≤ 1 / 32) (hk : 2 ≤ k)
    (hσ : σ = a / 2) (hkn : 4 * k ^ 2 * (1 / 4 : ℝ) ^ (k - a) ≤ a ^ 2) (hζ0 : 0 ≤ ζ)
    (hζ : ζ ≤ a ^ 2 / 4) (hz : 0 < z 1 ^ 2 + z 2 ^ 2) (hpos : 0 < outTest a k σ b z) :
    ∃ G L, HasGradLap (outTest a k σ b) z G L ∧
      (√(z 1 ^ 2 + z 2 ^ 2) ≤ σ →
        a ^ 2 * (Real.cos (Real.pi * z 0 / 4) ^ 2 * (z 1 ^ 2 + z 2 ^ 2) ^ (a - 1)) ≤
        L - ζ * ((√(z 1 ^ 2 + z 2 ^ 2))⁻¹ * ‖G‖ +
          (√(z 1 ^ 2 + z 2 ^ 2))⁻¹ ^ 2 * outTest a k σ b z)) ∧
      -((4 * k ^ 2 + 2 * k + 7) * (z 1 ^ 2 + z 2 ^ 2) ^ (a - 1)) ≤
        L - ζ * ((√(z 1 ^ 2 + z 2 ^ 2))⁻¹ * ‖G‖ +
          (√(z 1 ^ 2 + z 2 ^ 2))⁻¹ ^ 2 * outTest a k σ b z) := by
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  refine ⟨_, _, hasGradLap_outTest hz, ?_⟩
  set u := z 1 ^ 2 + z 2 ^ 2 with hu
  set co := Real.cos (Real.pi * z 0 / 4) with hco
  set si := Real.sin (Real.pi * z 0 / 4) with hsi
  have hG : 0 < outRadial a k σ b u := by
    by_contra h
    have : outTest a k σ b z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (sq_nonneg co)
    linarith
  have hu4 := (outRadial_pos ha (by linarith) hσ0 hz hG).2
  have hs : 0 < √u := Real.sqrt_pos.2 hz
  have hs2 : √u ^ 2 = u := Real.sq_sqrt hz.le
  set X := u ^ (a - 1) with hX
  have hX0 : 0 < X := by positivity
  set Y := (4 * σ ^ 2) ^ (a - k) * u ^ (k - 1) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hYr : Y = (u / (4 * σ ^ 2)) ^ (k - a) * X := outRadial_ratio hσ0 hz
  have hGX : outRadial a k σ b u ≤ u * X := outRadial_le hz
  have hN := outTest_drift_le (co := co) (si := si) (a := a) (k := k) (X := X) (Y := Y) hs rfl
    (E := EuclideanSpace.single 0 1)
    (H := (2 : ℝ) • (z 1 • EuclideanSpace.single 1 1 + z 2 • EuclideanSpace.single 2 1))
    (by simp) (norm_axisGrad z) ha.le (by linarith) hX0.le hY0 hG.le (by rwa [hs2])
    (Real.abs_sin_le_one _)
  have hco1 : co ^ 2 ≤ 1 := Real.cos_sq_le_one _
  constructor
  · intro hsσ
    have hus : u ≤ σ ^ 2 := by rw [← hs2]; gcongr
    refine out_real_near ha ha1 (by linarith) hζ0 hζ hX0 hY0 ?_ (hus.trans (by rw [hσ]; linarith))
      hG.le hGX (sq_nonneg co) pi_sq_div_eight.1 pi_sq_div_eight.2 hN
    rw [hYr]
    have h1 : (u / (4 * σ ^ 2)) ^ (k - a) ≤ (1 / 4 : ℝ) ^ (k - a) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
      rw [div_le_iff₀ (by positivity)]; linarith
    calc 4 * k ^ 2 * ((u / (4 * σ ^ 2)) ^ (k - a) * X)
        ≤ 4 * k ^ 2 * ((1 / 4 : ℝ) ^ (k - a) * X) := by gcongr
      _ = 4 * k ^ 2 * (1 / 4 : ℝ) ^ (k - a) * X := by ring
      _ ≤ _ := by gcongr
  · refine out_real_far ha ha1 (by linarith) hζ0 hζ hX0 hY0 ?_ (hu4.le.trans ?_)
      hG.le hGX (sq_nonneg co) hco1 pi_sq_div_eight.1 pi_sq_div_eight.2 hN
    · rw [hYr]
      refine mul_le_of_le_one_left hX0.le (Real.rpow_le_one (by positivity) ?_ (by linarith))
      rw [div_le_one (by positivity)]; exact hu4.le
    · rw [hσ]; nlinarith

theorem timeWeight_ge {T : ℝ} (hT : |T| ≤ 1) : 1 / 2 ≤ Real.cos (Real.pi * T / 4) ^ 2 := by
  have h1 := abs_le.1 hT
  have hpi := Real.pi_pos
  have h2 : 0 ≤ Real.cos (2 * (Real.pi * T / 4)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  rw [Real.cos_sq]; linarith

theorem timeWeight_eq_zero {T : ℝ} (hT : |T| = 2) : Real.cos (Real.pi * T / 4) ^ 2 = 0 := by
  have h2 : Real.cos (2 * (Real.pi * T / 4)) = -1 := by
    rw [← Real.cos_abs, abs_mul, abs_div, abs_mul, hT, abs_of_pos Real.pi_pos]
    norm_num
    rw [show 2 * (Real.pi * 2 / 4) = Real.pi by ring, Real.cos_pi]
  rw [Real.cos_sq, h2]; norm_num

/-- The open set on which the outward test function is used. -/
def outRegion (b : ℝ) : Set (Space 3) :=
  {z | |z 0| < 2 ∧ b < √(z 1 ^ 2 + z 2 ^ 2) ∧ √(z 1 ^ 2 + z 2 ^ 2) < 3}

theorem isOpen_outRegion (b : ℝ) : IsOpen (outRegion b) := by
  have h0 : Continuous fun z : Space 3 => |z 0| := by fun_prop
  exact (isOpen_lt h0 continuous_const).inter
    ((isOpen_lt continuous_const continuous_axis).inter
      (isOpen_lt continuous_axis continuous_const))

theorem axis_pos {b : ℝ} (hb : 0 < b) {z : Space 3} (hz : b ≤ √(z 1 ^ 2 + z 2 ^ 2)) :
    0 < z 1 ^ 2 + z 2 ^ 2 := Real.sqrt_pos.1 (hb.trans_le hz)

theorem contDiffAt_axis_rpow {z : Space 3} (hz : 0 < z 1 ^ 2 + z 2 ^ 2) (a : ℝ) :
    ContDiffAt ℝ ∞ (fun x : Space 3 => (x 1 ^ 2 + x 2 ^ 2) ^ a) z :=
  ContDiffAt.rpow_const_of_ne (by fun_prop) hz.ne'

theorem contDiffAt_outTest {a k σ b : ℝ} {z : Space 3} (hz : 0 < z 1 ^ 2 + z 2 ^ 2) :
    ContDiffAt ℝ ∞ (outTest a k σ b) z := by
  have h1 := contDiffAt_axis_rpow hz a
  have h2 := contDiffAt_axis_rpow hz k
  have h3 : ContDiffAt ℝ ∞ (fun x : Space 3 => Real.cos (Real.pi * x 0 / 4) ^ 2) z :=
    ContDiff.contDiffAt (by fun_prop)
  exact ((h1.sub contDiffAt_const).sub (contDiffAt_const.mul h2)).mul h3

theorem isCompact_outTest {a k σ b ε : ℝ} (ha : 0 < a) (hk : a < k) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hb : 0 < b) (hε : 0 < ε) : IsCompact {z | z ∈ outRegion b ∧ ε ≤ outTest a k σ b z} := by
  refine isCompact_superlevel (isCompact_band (3 * b / 2) (2 * σ) 2) ?_ ?_ ?_
  · intro z hz
    exact (contDiffAt_outTest (axis_pos (by positivity) hz.2.1)).continuousAt.continuousWithinAt
  · intro z hz hεz
    have hu := axis_pos hb hz.2.1.le
    have hG : 0 < outRadial a k σ b (z 1 ^ 2 + z 2 ^ 2) := by
      by_contra h
      have : outTest a k σ b z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (sq_nonneg _)
      linarith
    have h1 := outRadial_pos ha hk hσ hu hG
    refine ⟨hz.1.le, Real.le_sqrt_of_sq_le (by linarith), Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
    linarith
  · intro z hz hεz
    refine ⟨lt_of_le_of_ne hz.1 fun h => ?_, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    rw [outTest, timeWeight_eq_zero h, mul_zero] at hεz
    linarith

/-- The outward test function is bounded below on `{|T| ≤ 1, 2b < s < 3b}`. -/
theorem outTest_ge {a k σ b : ℝ} {z : Space 3} (ha : 0 < a) (ha1 : a ≤ 1) (hk : a + 1 ≤ k)
    (hσ : 0 < σ) (hb : 0 < b) (hb1 : 3 * b ≤ σ)
    (hb2 : 18 * b ^ 2 ≤ (4 ^ a - (9 / 4) ^ a) * σ ^ 2) (hT : |z 0| ≤ 1)
    (h1 : 2 * b < √(z 1 ^ 2 + z 2 ^ 2)) (h2 : √(z 1 ^ 2 + z 2 ^ 2) < 3 * b) :
    (b ^ 2) ^ a * (4 ^ a - (9 / 4) ^ a) / 4 ≤ outTest a k σ b z := by
  have hu := axis_pos (by positivity) h1.le
  have hs2 := Real.sq_sqrt hu.le
  rw [outTest]
  set u := z 1 ^ 2 + z 2 ^ 2
  have hs0 := Real.sqrt_nonneg u
  have hu1 : 4 * b ^ 2 ≤ u := by nlinarith
  have hu2 : u ≤ 9 * b ^ 2 := by nlinarith
  set κ : ℝ := 4 ^ a - (9 / 4) ^ a with hκ
  have hκ0 : 0 < κ := sub_pos.2 (Real.rpow_lt_rpow (by norm_num) (by norm_num) ha)
  have h4 : (4 : ℝ) ^ a ≤ 4 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) ha1
  have hB : 0 < (b ^ 2) ^ a := by positivity
  have hθ : (u / (4 * σ ^ 2)) ^ (k - a) ≤ κ / 8 := by
    have h5 : u / (4 * σ ^ 2) ≤ κ / 8 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h6 : u / (4 * σ ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc (u / (4 * σ ^ 2)) ^ (k - a) ≤ (u / (4 * σ ^ 2)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) h6 (by linarith)
      _ ≤ _ := by rwa [Real.rpow_one]
  have hκ4 : κ ≤ 4 := by
    have : 0 ≤ ((9 : ℝ) / 4) ^ a := by positivity
    linarith
  have hu3 : (b ^ 2) ^ a * 4 ^ a ≤ u ^ a := by
    rw [← Real.mul_rpow (by positivity) (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) ha.le
  have hM : (9 * b ^ 2 / 4) ^ a = (b ^ 2) ^ a * (9 / 4) ^ a := by
    rw [← Real.mul_rpow (by positivity) (by norm_num)]; congr 1; ring
  have hG : (b ^ 2) ^ a * κ / 2 ≤ outRadial a k σ b u := by
    rw [outRadial_eq hσ hu, hM]
    have h7 : (b ^ 2) ^ a * 4 ^ a * (1 - κ / 8) ≤
        u ^ a * (1 - (u / (4 * σ ^ 2)) ^ (k - a)) := by gcongr; linarith
    have h8 : (b ^ 2) ^ a * 4 ^ a * (κ / 8) ≤ (b ^ 2) ^ a * 4 * (κ / 8) := by gcongr
    have h9 : (b ^ 2) ^ a * κ = (b ^ 2) ^ a * 4 ^ a - (b ^ 2) ^ a * (9 / 4) ^ a := by
      rw [hκ]; ring
    linarith
  have hw := timeWeight_ge hT
  have hG0 : 0 ≤ outRadial a k σ b u := le_trans (by positivity) hG
  calc (b ^ 2) ^ a * κ / 4 = (b ^ 2) ^ a * κ / 2 * (1 / 2) := by ring
    _ ≤ _ := by gcongr

/-- A large exponent for the last radial term. -/
theorem exists_large_exponent {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ k : ℝ, 2 ≤ k ∧ 4 * k ^ 2 * (1 / 4 : ℝ) ^ (k - a) ≤ a ^ 2 := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := (1 / 4 : ℝ))
    (by rw [abs_of_pos] <;> norm_num)
  have h1 := h.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < a ^ 2 / 16))
  obtain ⟨n, hn, hn2⟩ := (h1.and (eventually_ge_atTop 2)).exists
  refine ⟨n, by exact_mod_cast hn2, ?_⟩
  have h2 : (1 / 4 : ℝ) ^ ((n : ℝ) - a) ≤ 4 * (1 / 4) ^ n := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, div_le_iff₀ (by positivity)]
    have h3 : (1 / 4 : ℝ) ≤ (1 / 4) ^ a := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) ha1
    have h4 : (0 : ℝ) < (1 / 4) ^ n := by positivity
    nlinarith
  calc 4 * (n : ℝ) ^ 2 * (1 / 4 : ℝ) ^ ((n : ℝ) - a) ≤ 4 * (n : ℝ) ^ 2 * (4 * (1 / 4) ^ n) := by
        gcongr
    _ = 16 * ((n : ℝ) ^ 2 * (1 / 4) ^ n) := by ring
    _ ≤ a ^ 2 := by linarith

end ReverseSquareKnapp
