-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Proofs.Prelude
public import ReverseSquareKnapp.Defs.SquareFunction

/-! # Hölder's inequality for averages of slices

Weighted averages of translated slices are bounded in `L^r` by Hölder's inequality, Tonelli's
theorem and translation invariance. -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-- Hölder's inequality against a weight. -/
theorem lintegral_weight_mul_rpow_le {U : Type*} [MeasurableSpace U] {ν : Measure U} {r : ℝ}
    (hr : 1 ≤ r) {w F : U → ℝ≥0∞} (hw : Measurable w) (hF : Measurable F) :
    (∫⁻ u, w u * F u ∂ν) ^ r ≤ (∫⁻ u, w u ∂ν) ^ (r - 1) * ∫⁻ u, w u * F u ^ r ∂ν := by
  have hr0 : 0 < r := by linarith
  have hi : 0 ≤ 1 - 1 / r := by rw [sub_nonneg, div_le_one hr0]; exact hr
  have h1 := ENNReal.lintegral_mul_norm_pow_le (μ := ν) (f := w) (g := fun u => w u * F u ^ r)
    hw.aemeasurable (hw.mul (hF.pow_const r)).aemeasurable hi (by positivity : 0 ≤ 1 / r)
    (by ring)
  have h2 : ∀ u, w u ^ (1 - 1 / r) * (w u * F u ^ r) ^ (1 / r) = w u * F u := by
    intro u
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hr0.ne', ENNReal.rpow_one, ← mul_assoc,
      ← ENNReal.rpow_add_of_nonneg _ _ hi (by positivity), sub_add_cancel, ENNReal.rpow_one]
  simp_rw [h2] at h1
  calc (∫⁻ u, w u * F u ∂ν) ^ r
      ≤ ((∫⁻ u, w u ∂ν) ^ (1 - 1 / r) * (∫⁻ u, w u * F u ^ r ∂ν) ^ (1 / r)) ^ r :=
        ENNReal.rpow_le_rpow h1 hr0.le
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
        congr 2
        field_simp

/-- Minkowski's inequality for weighted averages, in the form used here. -/
theorem lintegral_lintegral_weight_rpow_le {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    {μ : Measure X} [SFinite μ] {ν : Measure U} [SFinite ν] {r : ℝ} (hr : 1 ≤ r) {w : U → ℝ≥0∞}
    (hw : Measurable w) {F : X × U → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, (∫⁻ u, w u * F (x, u) ∂ν) ^ r ∂μ
      ≤ (∫⁻ u, w u ∂ν) ^ (r - 1) * ∫⁻ u, w u * ∫⁻ x, F (x, u) ^ r ∂μ ∂ν := by
  calc ∫⁻ x, (∫⁻ u, w u * F (x, u) ∂ν) ^ r ∂μ
      ≤ ∫⁻ x, (∫⁻ u, w u ∂ν) ^ (r - 1) * ∫⁻ u, w u * F (x, u) ^ r ∂ν ∂μ :=
        lintegral_mono fun x => lintegral_weight_mul_rpow_le hr hw (hF.comp measurable_prodMk_left)
    _ = (∫⁻ u, w u ∂ν) ^ (r - 1) * ∫⁻ x, ∫⁻ u, w u * F (x, u) ^ r ∂ν ∂μ := by
        rw [lintegral_const_mul]
        exact Measurable.lintegral_prod_right'
          (f := fun p : X × U => w p.2 * F p ^ r) (by fun_prop)
    _ = _ := by
        rw [lintegral_lintegral_swap (by fun_prop)]
        congr 1
        refine lintegral_congr fun u => ?_
        rw [lintegral_const_mul]
        exact (hF.comp measurable_prodMk_right).pow_const r

/-- The average of the functions `Φ(x, u, t - u)` in `L^r(dx dt)`. -/
theorem lintegral_average_rpow_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {r : ℝ} (hr : 1 ≤ r) {w : ℝ → ℝ≥0∞} (hw : Measurable w) {Φ : X × ℝ × ℝ → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ z : X × ℝ, (∫⁻ u, w u * Φ (z.1, u, z.2 - u)) ^ r ∂(μ.prod volume)
      ≤ (∫⁻ u, w u) ^ (r - 1) * ∫⁻ u, w u * ∫⁻ s, ∫⁻ x, Φ (x, u, s) ^ r ∂μ := by
  have hF : Measurable fun p : (X × ℝ) × ℝ => Φ (p.1.1, p.2, p.1.2 - p.2) := by fun_prop
  refine (lintegral_lintegral_weight_rpow_le (μ := μ.prod volume) hr hw hF).trans (le_of_eq ?_)
  congr 1
  refine lintegral_congr fun u => ?_
  congr 1
  rw [lintegral_prod_symm' (fun z : X × ℝ => Φ (z.1, u, z.2 - u) ^ r) (by fun_prop)]
  exact lintegral_sub_right_eq_self (fun s => ∫⁻ x, Φ (x, u, s) ^ r ∂μ) u

/-- Averages of functions with slices controlled one time difference at a time. -/
theorem lintegral_average_le_of_slices {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {r : ℝ} (hr : 1 ≤ r) {w l : ℝ → ℝ≥0∞} (hw : Measurable w) (hl : Measurable l)
    (hl0 : ∀ u, l u ≠ 0) (hlt : ∀ u, l u ≠ ⊤) {Φ : X × ℝ × ℝ → ℝ≥0∞} (hΦ : Measurable Φ)
    {N : ℝ≥0∞} (hN : ∀ u, ∫⁻ s, ∫⁻ x, Φ (x, u, s) ^ r ∂μ ≤ l u ^ r * N) :
    ∫⁻ z : X × ℝ, (∫⁻ u, w u * Φ (z.1, u, z.2 - u)) ^ r ∂(μ.prod volume)
      ≤ (∫⁻ u, w u * l u) ^ r * N := by
  have hr0 : 0 < r := by linarith
  have h1 : ∀ z : X × ℝ, ∫⁻ u, w u * Φ (z.1, u, z.2 - u)
      = ∫⁻ u, (w u * l u) * ((l u)⁻¹ * Φ (z.1, u, z.2 - u)) := by
    intro z
    refine lintegral_congr fun u => ?_
    rw [mul_assoc, ← mul_assoc (l u), ENNReal.mul_inv_cancel (hl0 u) (hlt u), one_mul]
  simp_rw [h1]
  refine (lintegral_average_rpow_le (Φ := fun p => (l p.2.1)⁻¹ * Φ p) hr (hw.mul hl)
    (by fun_prop)).trans ?_
  have h2 : ∀ u, ∫⁻ s, ∫⁻ x, ((l u)⁻¹ * Φ (x, u, s)) ^ r ∂μ ≤ N := by
    intro u
    have h3 : ∀ s, ∫⁻ x, ((l u)⁻¹ * Φ (x, u, s)) ^ r ∂μ
        = ((l u)⁻¹) ^ r * ∫⁻ x, Φ (x, u, s) ^ r ∂μ := by
      intro s
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
      rw [lintegral_const_mul _ (by fun_prop)]
    simp_rw [h3]
    rw [lintegral_const_mul _ (Measurable.lintegral_prod_right'
      (f := fun p : ℝ × X => Φ (p.2, u, p.1) ^ r) (by fun_prop))]
    calc ((l u)⁻¹) ^ r * ∫⁻ s, ∫⁻ x, Φ (x, u, s) ^ r ∂μ
        ≤ ((l u)⁻¹) ^ r * (l u ^ r * N) := by gcongr; exact hN u
      _ = N := by
        rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
          ENNReal.inv_mul_cancel (hl0 u) (hlt u), ENNReal.one_rpow, one_mul]
  calc (∫⁻ u, w u * l u) ^ (r - 1) * ∫⁻ u, (w u * l u) * ∫⁻ s, ∫⁻ x, ((l u)⁻¹ * Φ (x, u, s)) ^ r ∂μ
      ≤ (∫⁻ u, w u * l u) ^ (r - 1) * ∫⁻ u, (w u * l u) * N := by
        gcongr with u; exact h2 u
    _ = _ := by
        rw [lintegral_mul_const _ (show Measurable fun u => w u * l u from hw.mul hl), ← mul_assoc]
        congr 1
        conv_lhs => rw [← ENNReal.rpow_one (∫⁻ u, w u * l u), ← ENNReal.rpow_mul]
        rw [one_mul, ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]

/-- Averages over time differences in `[-1, 1]` of functions controlled one time slice at a
time. -/
theorem lintegral_average_le_of_Icc {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {r : ℝ} (hr : 1 ≤ r) {M B : ℝ≥0∞} {Φ : X × ℝ × ℝ → ℝ≥0∞} (hΦ : Measurable Φ)
    {N : ℝ → ℝ≥0∞} (hN : ∀ s, ∫⁻ z : X × ℝ, Φ (z.1, z.2, s) ^ r
      ∂(μ.prod (volume.restrict (Icc (-1) 1))) ≤ B ^ r * N s) (hNm : Measurable N) :
    ∫⁻ z : X × ℝ, (∫⁻ u, (Icc (-1 : ℝ) 1).indicator (fun _ => M) u * Φ (z.1, u, z.2 - u)) ^ r
      ∂(μ.prod volume) ≤ (2 * M * B) ^ r * ∫⁻ s, N s := by
  have hr0 : 0 < r := by linarith
  have hw : Measurable ((Icc (-1 : ℝ) 1).indicator fun _ => M) :=
    measurable_const.indicator measurableSet_Icc
  refine (lintegral_average_rpow_le hr hw hΦ).trans ?_
  have h1 : ∫⁻ u, (Icc (-1 : ℝ) 1).indicator (fun _ => M) u = 2 * M := by
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, mul_comm]
    norm_num
  have hin : Measurable fun p : ℝ × ℝ => ∫⁻ x, Φ (x, p.1, p.2) ^ r ∂μ :=
    Measurable.lintegral_prod_right' (f := fun p : (ℝ × ℝ) × X => Φ (p.2, p.1.1, p.1.2) ^ r)
      (by fun_prop)
  have h2 : ∫⁻ u, (Icc (-1 : ℝ) 1).indicator (fun _ => M) u * ∫⁻ s, ∫⁻ x, Φ (x, u, s) ^ r ∂μ
      = M * ∫⁻ s, ∫⁻ z : X × ℝ, Φ (z.1, z.2, s) ^ r ∂(μ.prod (volume.restrict (Icc (-1) 1))) := by
    have h3 : ∀ u, (Icc (-1 : ℝ) 1).indicator (fun _ => M) u * ∫⁻ s, ∫⁻ x, Φ (x, u, s) ^ r ∂μ
        = (Icc (-1 : ℝ) 1).indicator (fun u => M * ∫⁻ s, ∫⁻ x, Φ (x, u, s) ^ r ∂μ) u := by
      intro u
      by_cases hu : u ∈ Icc (-1 : ℝ) 1 <;> simp [hu]
    simp_rw [h3]
    rw [lintegral_indicator measurableSet_Icc, lintegral_const_mul _
      (Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => ∫⁻ x, Φ (x, p.1, p.2) ^ r ∂μ) hin),
      lintegral_lintegral_swap hin.aemeasurable]
    congr 1
    refine lintegral_congr fun s => ?_
    rw [lintegral_prod_symm' (fun z : X × ℝ => Φ (z.1, z.2, s) ^ r) (by fun_prop)]
  rw [h1, h2]
  calc (2 * M) ^ (r - 1) * (M * ∫⁻ s, ∫⁻ z : X × ℝ, Φ (z.1, z.2, s) ^ r
        ∂(μ.prod (volume.restrict (Icc (-1) 1))))
      ≤ (2 * M) ^ (r - 1) * ((2 * M) * ∫⁻ s, B ^ r * N s) := by
        gcongr with s
        · exact le_mul_of_one_le_left zero_le (by norm_num)
        · exact hN s
    _ = _ := by
        rw [lintegral_const_mul _ hNm, ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← mul_assoc,
          ← mul_assoc]
        congr 2
        conv_lhs => rw [← ENNReal.rpow_one (2 * M), ← ENNReal.rpow_mul]
        rw [one_mul, ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]

end ReverseSquareKnapp
