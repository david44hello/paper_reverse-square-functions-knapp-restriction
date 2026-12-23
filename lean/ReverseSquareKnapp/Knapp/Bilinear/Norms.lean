-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Basic

/-! # Exponents and norm inequalities for the bilinear bound -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-- A point close to `D` on the segment from `y` to `D`. -/
theorem exists_near_endpoint {y D K : ℝ} (hK : 0 ≤ K) (hyD : y < D) :
    ∃ z, y < z ∧ z < D ∧ K * (D - z) < z - y := by
  have hK2 : 0 < K + 2 := by linarith
  have hu : 0 < (D - y) / (K + 2) := div_pos (by linarith) hK2
  have hmul : (D - y) / (K + 2) * (K + 2) = D - y := div_mul_cancel₀ _ hK2.ne'
  refine ⟨D - (D - y) / (K + 2), ?_, by linarith, ?_⟩ <;> nlinarith

/-- The choice of exponents: the point `(x, 2/q)` lies on the segment from the bilinear endpoint
`((3n-2)/(4n), 1/2)` to the diagonal point `(1/s, 2/s)`, and beyond the scaling line. -/
theorem exists_bilinear_exponents {d : ℕ} (hd : 2 ≤ d) {q : ℝ}
    (hq : 2 * ((d : ℝ) + 1) / d < q) (hq4 : q < 4) :
    ∃ s τ x : ℝ, 2 * ((d : ℝ) + 1) / d < s ∧ 2 < s ∧ 0 < τ ∧ τ < 1 ∧
      1 / (q / 2) = (1 - τ) / 2 + τ / (s / 2) ∧
      x = (1 - τ) * ((3 * ((d : ℝ) + 1) - 2) / (4 * ((d : ℝ) + 1))) + τ * (1 / s) ∧
      1 - ((d : ℝ) + 2) / (d * q) < x ∧ 0 < x ∧ x ≤ 1 := by
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hq2 : 2 < q := by
    refine lt_trans ?_ hq
    rw [lt_div_iff₀ hdpos]; linarith
  have hq0 : 0 < q := by linarith
  set y : ℝ := 2 / q with hy
  set D : ℝ := (d : ℝ) / (d + 1) with hD
  have hyq : y * q = 2 := div_mul_cancel₀ _ hq0.ne'
  have hDd : D * (d + 1) = d := div_mul_cancel₀ _ (by positivity)
  have hy2 : 1 / 2 < y := by rw [hy, div_lt_div_iff₀ two_pos hq0]; linarith
  have hyD : y < D := by
    rw [hy, hD, div_lt_div_iff₀ hq0 (by positivity)]
    rw [div_lt_iff₀ hdpos] at hq
    linarith
  have hD1 : D < 1 := by rw [hD, div_lt_one (by positivity)]; linarith
  obtain ⟨z, hyz, hzD, hz⟩ := exists_near_endpoint (K := 2 * ((d : ℝ) + 1) ^ 2 * (y - 1 / 2))
    (by have : 0 < y - 1 / 2 := by linarith
        positivity) hyD
  have hz0 : 0 < z := by linarith
  have hz2 : 0 < z - 1 / 2 := by linarith
  set τ : ℝ := (y - 1 / 2) / (z - 1 / 2) with hτ
  have hτz : τ * (z - 1 / 2) = y - 1 / 2 := div_mul_cancel₀ _ hz2.ne'
  have hτ0 : 0 < τ := div_pos (by linarith) hz2
  have hτ1 : τ < 1 := by rw [hτ, div_lt_one hz2]; linarith
  have hs1 : 1 / (2 / z) = z / 2 := by rw [one_div_div]
  have hs2 : 2 / z / 2 = 1 / z := by field_simp
  have hx0 : (3 * ((d : ℝ) + 1) - 2) / (4 * ((d : ℝ) + 1)) =
      1 - (d + 2) / (4 * d) + 1 / (2 * d * (d + 1)) := by field_simp; ring
  have hx0pos : 0 < (3 * ((d : ℝ) + 1) - 2) / (4 * ((d : ℝ) + 1)) :=
    div_pos (by linarith) (by positivity)
  have hx01 : (3 * ((d : ℝ) + 1) - 2) / (4 * ((d : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  refine ⟨2 / z, τ, _, ?_, ?_, hτ0, hτ1, ?_, rfl, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hdpos hz0]
    have : z * (d + 1) < d := by
      calc z * (d + 1) < D * (d + 1) := by gcongr
        _ = d := hDd
    linarith
  · rw [lt_div_iff₀ hz0]; linarith
  · rw [hs2, one_div_div, div_div_eq_mul_div, div_one, ← hy]; linarith
  · rw [hs1, hx0]
    have h1 : ((d : ℝ) + 2) / (d * q) = (d + 2) / (2 * d) * y := by rw [hy]; field_simp
    rw [h1]
    have h2 : y = (1 - τ) / 2 + τ * z := by linarith
    have key : (1 - τ) * (1 - ((d : ℝ) + 2) / (4 * d) + 1 / (2 * d * (d + 1))) + τ * (z / 2) -
        (1 - (d + 2) / (2 * d) * y) =
        ((1 - τ) - 2 * (d + 1) ^ 2 * τ * (D - z)) / (2 * d * (d + 1)) := by
      rw [h2, hD]; field_simp; ring
    have hpos : 0 < (1 - τ) - 2 * ((d : ℝ) + 1) ^ 2 * τ * (D - z) := by
      have h3 : ((1 - τ) - 2 * ((d : ℝ) + 1) ^ 2 * τ * (D - z)) * (z - 1 / 2) =
          (z - y) - 2 * (d + 1) ^ 2 * (y - 1 / 2) * (D - z) := by
        linear_combination (-1 - 2 * ((d : ℝ) + 1) ^ 2 * (D - z)) * hτz
      have h4 : 0 < ((1 - τ) - 2 * ((d : ℝ) + 1) ^ 2 * τ * (D - z)) * (z - 1 / 2) := by
        rw [h3]; linarith
      exact (mul_pos_iff_of_pos_right hz2).1 h4
    have := div_pos hpos (by positivity : (0 : ℝ) < 2 * d * (d + 1))
    linarith
  · have h1τ : 0 < 1 - τ := by linarith
    rw [hs1]; positivity
  · rw [hs1]
    have h1τ : 0 ≤ 1 - τ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hx01 h1τ]

/-- Log-convexity of the `L^p` norms. -/
theorem eLpNorm_le_interp {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℂ}
    (hF : AEStronglyMeasurable F μ) {p₀ p₁ p τ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp : 0 < p)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (h : 1 / p = (1 - τ) / p₀ + τ / p₁) :
    eLpNorm F (ENNReal.ofReal p) μ ≤
      eLpNorm F (ENNReal.ofReal p₀) μ ^ (1 - τ) * eLpNorm F (ENNReal.ofReal p₁) μ ^ τ := by
  have e : ∀ p : ℝ, 0 < p → eLpNorm F (ENNReal.ofReal p) μ = (∫⁻ x, ‖F x‖ₑ ^ p ∂μ) ^ (1 / p) := by
    intro p hp
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hF,
      ENNReal.toReal_ofReal hp.le]
  rw [e p hp, e p₀ hp₀, e p₁ hp₁, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  have h1 : 0 < 1 - τ := by linarith
  have hsum : p * ((1 - τ) / p₀) + p * (τ / p₁) = 1 := by
    rw [← mul_add, ← h]; field_simp
  have key := ENNReal.lintegral_mul_norm_pow_le (μ := μ) (f := fun x => ‖F x‖ₑ ^ p₀)
    (g := fun x => ‖F x‖ₑ ^ p₁) (hF.enorm.pow_const _) (hF.enorm.pow_const _)
    (p := p * ((1 - τ) / p₀)) (q := p * (τ / p₁)) (by positivity) (by positivity) hsum
  have hint : ∀ x, (‖F x‖ₑ ^ p₀) ^ (p * ((1 - τ) / p₀)) * (‖F x‖ₑ ^ p₁) ^ (p * (τ / p₁)) =
      ‖F x‖ₑ ^ p := by
    intro x
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  simp only [hint] at key
  calc (∫⁻ x, ‖F x‖ₑ ^ p ∂μ) ^ (1 / p)
      ≤ ((∫⁻ x, ‖F x‖ₑ ^ p₀ ∂μ) ^ (p * ((1 - τ) / p₀)) *
          (∫⁻ x, ‖F x‖ₑ ^ p₁ ∂μ) ^ (p * (τ / p₁))) ^ (1 / p) := by gcongr
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      congr 2 <;> field_simp

/-- Hölder's inequality for a product at equal exponents. -/
theorem eLpNorm_mul_le_half {α : Type*} [MeasurableSpace α] {μ : Measure α} {F G : α → ℂ}
    (hF : AEStronglyMeasurable F μ) (hG : AEStronglyMeasurable G μ) {s : ℝ} (hs : 0 < s) :
    eLpNorm (fun x => F x * G x) (ENNReal.ofReal (s / 2)) μ ≤
      eLpNorm F (ENNReal.ofReal s) μ * eLpNorm G (ENNReal.ofReal s) μ := by
  have : ENNReal.HolderTriple (ENNReal.ofReal s) (ENNReal.ofReal s) (ENNReal.ofReal (s / 2)) := by
    constructor
    rw [← ENNReal.ofReal_inv_of_pos hs, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; field_simp; norm_num
  exact eLpNorm_smul_le_mul_eLpNorm (φ := F) (f := G) hF hG

/-- The `L^p` norm of a function bounded by an indicator. -/
theorem eLpNorm_le_of_indicator {α : Type*} [MeasurableSpace α] {μ : Measure α} {A : Set α}
    (hA : MeasurableSet A) {g : α → ℂ} (hg : Measurable g)
    (hb : ∀ v, ‖g v‖ ≤ A.indicator (fun _ => (1 : ℝ)) v) {p : ℝ} (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) μ ≤ μ A ^ (1 / p) := by
  calc eLpNorm g (ENNReal.ofReal p) μ
      ≤ eLpNorm (A.indicator fun _ => (1 : ℝ)) (ENNReal.ofReal p) μ :=
        eLpNorm_mono_real hg.aestronglyMeasurable hb
    _ = μ A ^ (1 / p) := by
        rw [eLpNorm_indicator_const hA.nullMeasurableSet (by simpa using hp) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hp.le]
        simp

end ReverseSquareKnapp
