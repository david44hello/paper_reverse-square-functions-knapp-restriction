-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.Plates.Volume

/-! # The logarithmic maximal bound for plates -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap

/-- The plate of radius one and thickness `δ` about the hyperplane orthogonal to `θ`. -/
def plate {n : ℕ} (θ : Space n) (δ : ℝ) : Set (Space n) :=
  {x | ‖x‖ ≤ 1 ∧ |⟪x, θ⟫| ≤ δ}

/-- The average of `F` over the plate centered at `x`. -/
noncomputable def plateAverage {n : ℕ} (θ : Space n) (δ : ℝ) (F : Space n → ℝ≥0∞) (x : Space n) :
    ℝ≥0∞ :=
  (volume (plate θ δ))⁻¹ * ∫⁻ y in plate θ δ, F (x - y)

namespace Plates

/-! ### The normalized indicator of a plate -/

lemma measurableSet_plate {n : ℕ} (θ : Space n) (δ : ℝ) : MeasurableSet (plate θ δ) :=
  (measurableSet_le (f := fun x : Space n => ‖x‖) (by fun_prop) measurable_const).inter
    (measurableSet_le (f := fun x : Space n => |⟪x, θ⟫|)
      (by fun_prop : Continuous fun x : Space n => |⟪x, θ⟫|).measurable measurable_const)

/-- The normalized indicator function of a plate. -/
noncomputable def kernel {n : ℕ} (θ : Space n) (δ : ℝ) (z : Space n) : ℝ≥0∞ :=
  (volume (plate θ δ))⁻¹ * (plate θ δ).indicator 1 z

@[fun_prop]
lemma measurable_kernel {n : ℕ} (θ : Space n) (δ : ℝ) : Measurable (kernel θ δ) :=
  (measurable_one.indicator (measurableSet_plate θ δ)).const_mul _

lemma neg_mem_plate {n : ℕ} (θ : Space n) (δ : ℝ) (z : Space n) :
    -z ∈ plate θ δ ↔ z ∈ plate θ δ := by
  simp [plate, inner_neg_left]

lemma kernel_neg {n : ℕ} (θ : Space n) (δ : ℝ) (z : Space n) :
    kernel θ δ (-z) = kernel θ δ z := by
  classical
  simp only [kernel, indicator_apply, neg_mem_plate, Pi.one_apply]

lemma kernel_sub_comm {n : ℕ} (θ : Space n) (δ : ℝ) (x y : Space n) :
    kernel θ δ (x - y) = kernel θ δ (y - x) := by
  rw [← kernel_neg, neg_sub]

lemma plateAverage_eq {n : ℕ} (θ : Space n) (δ : ℝ) {F : Space n → ℝ≥0∞} (hF : Measurable F)
    (x : Space n) : plateAverage θ δ F x = ∫⁻ y, kernel θ δ (x - y) * F y := by
  rw [← lintegral_sub_left_eq_self (fun y => kernel θ δ (x - y) * F y) x, plateAverage,
    ← lintegral_indicator (measurableSet_plate θ δ), ← lintegral_const_mul]
  · refine lintegral_congr fun y => ?_
    rw [sub_sub_cancel, kernel, mul_assoc]
    congr 1
    by_cases hy : y ∈ plate θ δ <;> simp [hy]
  · exact (by fun_prop : Measurable fun y => F (x - y)).indicator (measurableSet_plate θ δ)

@[fun_prop]
lemma measurable_plateAverage {n : ℕ} (θ : Space n) (δ : ℝ) {F : Space n → ℝ≥0∞}
    (hF : Measurable F) : Measurable (plateAverage θ δ F) := by
  have h : plateAverage θ δ F = fun x => ∫⁻ y, kernel θ δ (x - y) * F y :=
    funext fun x => plateAverage_eq θ δ hF x
  rw [h]
  exact Measurable.lintegral_prod_right' (f := fun z : Space n × Space n =>
    kernel θ δ (z.1 - z.2) * F z.2) (by fun_prop)

lemma volume_plate_pos {n : ℕ} (hn : 2 ≤ n) (θ : Space n) (hθ : ‖θ‖ = 1) (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : volume (plate θ δ) ≠ 0 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact ((ENNReal.ofReal_pos.2 (by positivity)).trans_le
    (le_volume_plate hn θ hθ δ hδ hδ1)).ne'

lemma volume_plate_lt_top {n : ℕ} (hn : 2 ≤ n) (θ : Space n) (hθ : ‖θ‖ = 1) (δ : ℝ) :
    volume (plate θ δ) ≠ ⊤ :=
  ((volume_plate_le hn θ hθ δ).trans_lt ENNReal.ofReal_lt_top).ne

/-- Jensen's inequality for the average over a plate. -/
lemma plateAverage_rpow_le {n : ℕ} (hn : 2 ≤ n) (θ : Space n) (hθ : ‖θ‖ = 1) (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {F : Space n → ℝ≥0∞} (hF : Measurable F) (r : ℝ) (hr : 1 ≤ r) (x : Space n) :
    plateAverage θ δ F x ^ r ≤ plateAverage θ δ (fun y => F y ^ r) x := by
  have hr0 : 0 < r := by linarith
  let μ : Measure (Space n) := (volume (plate θ δ))⁻¹ • volume.restrict (plate θ δ)
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (volume_plate_pos hn θ hθ δ hδ hδ1)
      (volume_plate_lt_top hn θ hθ δ)⟩
  have hm : AEStronglyMeasurable (fun y => F (x - y)) μ :=
    (by fun_prop : Measurable fun y => F (x - y)).aestronglyMeasurable
  have h := eLpNorm'_le_eLpNorm'_of_exponent_le zero_lt_one hr μ hm
  simp only [eLpNorm', enorm_eq_self, ENNReal.rpow_one, div_one, one_div] at h
  have h2 := ENNReal.rpow_le_rpow h hr0.le
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hr0.ne', ENNReal.rpow_one] at h2
  simpa only [μ, lintegral_smul_measure, smul_eq_mul, plateAverage] using h2

/-- Tonelli's theorem in the form of an adjoint relation. -/
lemma lintegral_adjoint {n : ℕ} {K : Space n → Space n → ℝ≥0∞}
    (hK : Measurable fun z : Space n × Space n => K z.1 z.2) {F B : Space n → ℝ≥0∞}
    (hF : Measurable F) (hB : Measurable B) :
    ∫⁻ y, (∫⁻ x, K y x * F x) * B y = ∫⁻ x, F x * ∫⁻ y, K y x * B y := by
  have h1 : ∀ y, (∫⁻ x, K y x * F x) * B y = ∫⁻ x, K y x * F x * B y := fun y => by
    rw [lintegral_mul_const]
    have := hK.comp (measurable_const (a := y) |>.prodMk measurable_id)
    exact Measurable.mul this hF
  have h2 : ∀ x, F x * ∫⁻ y, K y x * B y = ∫⁻ y, K y x * F x * B y := fun x => by
    rw [← lintegral_const_mul]
    · exact lintegral_congr fun y => by ring
    · have := hK.comp (measurable_id.prodMk (measurable_const (a := x)))
      exact Measurable.mul this hB
  simp_rw [h1, h2]
  refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  exact (hK.mul (hF.comp measurable_snd)).mul (hB.comp measurable_fst)

lemma lintegral_plateAverage_mul {n : ℕ} (θ : Space n) (δ : ℝ) {F B : Space n → ℝ≥0∞}
    (hF : Measurable F) (hB : Measurable B) :
    ∫⁻ y, plateAverage θ δ F y * B y = ∫⁻ x, F x * plateAverage θ δ B x := by
  simp_rw [plateAverage_eq θ δ hF, plateAverage_eq θ δ hB]
  rw [lintegral_adjoint (K := fun y x => kernel θ δ (y - x)) (by fun_prop) hF hB]
  refine lintegral_congr fun x => ?_
  congr 1
  exact lintegral_congr fun y => by rw [kernel_sub_comm]

lemma lintegral_plateAverage {n : ℕ} (hn : 2 ≤ n) (θ : Space n) (hθ : ‖θ‖ = 1) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {F : Space n → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, plateAverage θ δ F x = ∫⁻ x, F x := by
  have h := lintegral_plateAverage_mul θ δ hF (measurable_const (a := (1 : ℝ≥0∞)))
  simp only [mul_one] at h
  rw [h]
  refine lintegral_congr fun x => ?_
  have h1 : plateAverage θ δ (fun _ => (1 : ℝ≥0∞)) x = 1 := by
    rw [plateAverage, setLIntegral_one]
    exact ENNReal.inv_mul_cancel (volume_plate_pos hn θ hθ δ hδ hδ1)
      (volume_plate_lt_top hn θ hθ δ)
  rw [h1, mul_one]

/-- The pairing of two averages, as a double integral against the convolution of the two
normalized indicators. -/
lemma lintegral_plateAverage_mul_plateAverage {n : ℕ} (θ ν : Space n) (δ : ℝ)
    {F H : Space n → ℝ≥0∞} (hF : Measurable F) (hH : Measurable H) :
    ∫⁻ y, plateAverage θ δ F y * plateAverage ν δ H y
      = ∫⁻ x, F x * ∫⁻ x', H x' * ∫⁻ y, kernel ν δ (y - x') * kernel θ δ (y - x) := by
  simp_rw [plateAverage_eq θ δ hF]
  rw [lintegral_adjoint (K := fun y x => kernel θ δ (y - x)) (by fun_prop) hF
    (measurable_plateAverage ν δ hH)]
  refine lintegral_congr fun x => ?_
  congr 1
  simp_rw [plateAverage_eq ν δ hH, mul_comm (kernel θ δ _)]
  exact lintegral_adjoint (K := fun y x' => kernel ν δ (y - x')) (by fun_prop) hH (by fun_prop)

/-! ### The convolution of two normalized indicators -/

lemma norm_sub_proj_le {n : ℕ} (θ ν : Space n) (hθ : ‖θ‖ = 1) (hν : ‖ν‖ = 1) :
    ‖θ - ⟪θ, ν⟫ • ν‖ ≤ 1 := by
  have h : ‖θ - ⟪θ, ν⟫ • ν‖ ^ 2 = 1 - ⟪θ, ν⟫ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, inner_smul_right, hθ, hν, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by rw [h]; nlinarith [sq_nonneg ⟪θ, ν⟫])

lemma abs_inner_le_one {n : ℕ} (θ ν : Space n) (hθ : ‖θ‖ = 1) (hν : ‖ν‖ = 1) :
    |⟪θ, ν⟫| ≤ 1 := by
  simpa [hθ, hν] using abs_real_inner_le_norm θ ν

/-- The support of the convolution. -/
lemma mem_plate_of_overlap {n : ℕ} (θ ν : Space n) (hθ : ‖θ‖ = 1) (hν : ‖ν‖ = 1) (δ s : ℝ)
    (hδs : δ ≤ s) (has : ‖θ - ⟪θ, ν⟫ • ν‖ ≤ s) (x x' y : Space n) (h1 : y - x ∈ plate θ δ)
    (h2 : y - x' ∈ plate ν δ) : (4 : ℝ)⁻¹ • (x - x') ∈ plate θ s := by
  have hz : x - x' = (y - x') - (y - x) := by abel
  have hq : |⟪y - x', θ⟫| ≤ δ + s := by
    have hdec : ⟪y - x', θ⟫
        = ⟪y - x', θ - ⟪θ, ν⟫ • ν⟫ + ⟪θ, ν⟫ * ⟪y - x', ν⟫ := by
      rw [inner_sub_right, inner_smul_right]; ring
    rw [hdec]
    refine (abs_add_le _ _).trans ?_
    have h3 : |⟪y - x', θ - ⟪θ, ν⟫ • ν⟫| ≤ 1 * s :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul h2.1 has (norm_nonneg _) zero_le_one)
    have h4 : |⟪θ, ν⟫ * ⟪y - x', ν⟫| ≤ 1 * δ := by
      rw [abs_mul]
      exact mul_le_mul (abs_inner_le_one θ ν hθ hν) h2.2 (abs_nonneg _) zero_le_one
    linarith
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h1.2
  constructor
  · rw [norm_smul, hz, Real.norm_of_nonneg (by norm_num)]
    have := norm_sub_le (y - x') (y - x)
    linarith [h1.1, h2.1]
  · rw [inner_smul_left, hz, inner_sub_left, abs_mul]
    have h5 := abs_sub ⟪y - x', θ⟫ ⟪y - x, θ⟫
    have h6 := h1.2
    simp only [conj_trivial]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)]
    linarith

/-- The overlap of two translated plates in terms of the scale `s`. -/
lemma volume_overlap_le_scale {n : ℕ} (hn : 2 ≤ n) (θ ν : Space n) (hθ : ‖θ‖ = 1) (hν : ‖ν‖ = 1)
    (δ s : ℝ) (hδ : 0 < δ) (hδs : δ ≤ s) (hs : s ≤ 2 * max ‖θ - ⟪θ, ν⟫ • ν‖ δ) (x x' : Space n) :
    volume {y : Space n | y - x ∈ plate θ δ ∧ y - x' ∈ plate ν δ}
      ≤ ENNReal.ofReal (2 ^ (n + 2) * (δ ^ 2 / s)) := by
  have hs0 : 0 < s := hδ.trans_le hδs
  rcases le_or_gt ‖θ - ⟪θ, ν⟫ • ν‖ δ with ha | ha
  · rw [max_eq_right ha] at hs
    calc volume {y : Space n | y - x ∈ plate θ δ ∧ y - x' ∈ plate ν δ}
        ≤ volume ((fun y => y - x) ⁻¹' plate θ δ) := measure_mono fun y hy => hy.1
      _ = volume (plate θ δ) :=
          (measurePreserving_sub_right volume x).measure_preimage
            (measurableSet_plate θ δ).nullMeasurableSet
      _ ≤ ENNReal.ofReal (2 ^ n * δ) := volume_plate_le hn θ hθ δ
      _ ≤ ENNReal.ofReal (2 ^ (n + 2) * (δ ^ 2 / s)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [pow_add, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← mul_div_assoc, le_div_iff₀ hs0]
          nlinarith
  · rw [max_eq_left ha.le] at hs
    have ha0 := hδ.trans ha
    calc volume {y : Space n | y - x ∈ plate θ δ ∧ y - x' ∈ plate ν δ}
        ≤ volume {y : Space n | (‖y - x‖ ≤ 1 ∧ |⟪y - x, θ⟫| ≤ δ) ∧ |⟪y - x', ν⟫| ≤ δ} :=
          measure_mono fun y hy => ⟨hy.1, hy.2.2⟩
      _ ≤ ENNReal.ofReal (2 ^ (n + 1) * (δ ^ 2 / ‖θ - ⟪θ, ν⟫ • ν‖)) :=
          volume_overlap_le hn θ ν hν δ _ hδ ha0 rfl (abs_inner_le_one θ ν hθ hν) x x'
      _ ≤ ENNReal.ofReal (2 ^ (n + 2) * (δ ^ 2 / s)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [pow_succ _ (n + 1), mul_assoc _ (2 : ℝ)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← mul_div_assoc, div_le_div_iff₀ ha0 hs0]
          nlinarith [sq_nonneg δ]

lemma lintegral_kernel_mul_kernel {n : ℕ} (θ ν : Space n) (δ : ℝ) (x x' : Space n) :
    ∫⁻ y, kernel ν δ (y - x') * kernel θ δ (y - x)
      = (volume (plate ν δ))⁻¹ * (volume (plate θ δ))⁻¹ *
        volume {y : Space n | y - x ∈ plate θ δ ∧ y - x' ∈ plate ν δ} := by
  have hm : MeasurableSet {y : Space n | y - x ∈ plate θ δ ∧ y - x' ∈ plate ν δ} :=
    ((measurable_sub_const x) (measurableSet_plate θ δ)).inter
      ((measurable_sub_const x') (measurableSet_plate ν δ))
  rw [← lintegral_indicator_one hm, ← lintegral_const_mul _ (measurable_one.indicator hm)]
  refine lintegral_congr fun y => ?_
  simp only [kernel]
  by_cases h1 : y - x ∈ plate θ δ <;> by_cases h2 : y - x' ∈ plate ν δ <;> simp [h1, h2]

/-- The constant of the kernel estimate. -/
noncomputable def kernelConst (n : ℕ) : ℝ := 2 ^ (2 * n + 2) / ((2 / n) ^ n) ^ 2

lemma kernelConst_pos {n : ℕ} (hn : 2 ≤ n) : 0 < kernelConst n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold kernelConst; positivity

lemma inv_volume_plate_le {n : ℕ} (hn : 2 ≤ n) (θ : Space n) (hθ : ‖θ‖ = 1) (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : (volume (plate θ δ))⁻¹ ≤ ENNReal.ofReal (((2 / n) ^ n * δ)⁻¹) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [ENNReal.ofReal_inv_of_pos (by positivity)]
  exact ENNReal.inv_le_inv.2 (le_volume_plate hn θ hθ δ hδ hδ1)

lemma le_inv_volume_plate {n : ℕ} (hn : 2 ≤ n) (θ : Space n) (hθ : ‖θ‖ = 1) (δ : ℝ) (hδ : 0 < δ) :
    ENNReal.ofReal ((2 ^ n * δ)⁻¹) ≤ (volume (plate θ δ))⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos (by positivity)]
  exact ENNReal.inv_le_inv.2 (volume_plate_le hn θ hθ δ)

/-- The convolution of two normalized indicators at thickness `δ` is at most a constant times the
sum of the normalized indicators of the plates about the first direction at the dyadic scales. -/
lemma lintegral_kernel_mul_kernel_le {n : ℕ} (hn : 2 ≤ n) (θ ν : Space n) (hθ : ‖θ‖ = 1)
    (hν : ‖ν‖ = 1) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (N : ℕ) (hN : 1 ≤ 2 ^ N * δ)
    (x x' : Space n) :
    ∫⁻ y, kernel ν δ (y - x') * kernel θ δ (y - x)
      ≤ ENNReal.ofReal (kernelConst n) * ∑ k ∈ Finset.range (N + 1),
          kernel θ (min 1 (2 ^ k * δ)) ((4 : ℝ)⁻¹ • (x - x')) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [lintegral_kernel_mul_kernel]
  rcases Set.eq_empty_or_nonempty {y : Space n | y - x ∈ plate θ δ ∧ y - x' ∈ plate ν δ}
    with he | ⟨y₀, hy₀⟩
  · rw [he, measure_empty, mul_zero]; exact zero_le
  obtain ⟨k, hkN, hak, hks⟩ := exists_scale δ ‖θ - ⟪θ, ν⟫ • ν‖ hδ hδ1
    (norm_sub_proj_le θ ν hθ hν) N hN
  have hsum : kernel θ (min 1 (2 ^ k * δ)) ((4 : ℝ)⁻¹ • (x - x'))
      ≤ ∑ k ∈ Finset.range (N + 1), kernel θ (min 1 (2 ^ k * δ)) ((4 : ℝ)⁻¹ • (x - x')) :=
    Finset.single_le_sum (f := fun k => kernel θ (min 1 (2 ^ k * δ)) ((4 : ℝ)⁻¹ • (x - x')))
      (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))
  refine le_trans ?_ (mul_le_mul_right hsum _)
  have hδs : δ ≤ min 1 (2 ^ k * δ) :=
    le_min hδ1 (le_mul_of_one_le_left hδ.le (one_le_pow₀ (by norm_num)))
  generalize min 1 (2 ^ k * δ) = s at hak hks hδs
  have hs0 : 0 < s := hδ.trans_le hδs
  have hmem := mem_plate_of_overlap θ ν hθ hν δ s hδs hak x x' y₀ hy₀.1 hy₀.2
  have hker : kernel θ s ((4 : ℝ)⁻¹ • (x - x')) = (volume (plate θ s))⁻¹ := by
    rw [kernel, indicator_of_mem hmem, Pi.one_apply, mul_one]
  rw [hker]
  calc (volume (plate ν δ))⁻¹ * (volume (plate θ δ))⁻¹ *
        volume {y : Space n | y - x ∈ plate θ δ ∧ y - x' ∈ plate ν δ}
      ≤ ENNReal.ofReal (((2 / n) ^ n * δ)⁻¹) * ENNReal.ofReal (((2 / n) ^ n * δ)⁻¹) *
          ENNReal.ofReal (2 ^ (n + 2) * (δ ^ 2 / s)) :=
        mul_le_mul' (mul_le_mul' (inv_volume_plate_le hn ν hν δ hδ hδ1)
          (inv_volume_plate_le hn θ hθ δ hδ hδ1))
          (volume_overlap_le_scale hn θ ν hθ hν δ s hδ hδs hks x x')
    _ = ENNReal.ofReal (kernelConst n) * ENNReal.ofReal ((2 ^ n * s)⁻¹) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (kernelConst_pos hn).le]
        congr 1
        unfold kernelConst
        generalize ((2 : ℝ) / n) ^ n = c at *
        rw [show 2 * n + 2 = n + (n + 2) by ring, pow_add _ n (n + 2)]
        field_simp
    _ ≤ ENNReal.ofReal (kernelConst n) * (volume (plate θ s))⁻¹ :=
        mul_le_mul_right (le_inv_volume_plate hn θ hθ s hs0) _

/-! ### Dilations and the Cauchy-Schwarz inequality -/

lemma lintegral_comp_quarter {n : ℕ} {f : Space n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f ((4 : ℝ)⁻¹ • x) = 4 ^ n * ∫⁻ x, f x := by
  have h := lintegral_map (μ := (volume : Measure (Space n))) hf
    (measurable_const_smul (4 : ℝ)⁻¹)
  rw [Measure.map_addHaar_smul _ (by norm_num : (4 : ℝ)⁻¹ ≠ 0), lintegral_smul_measure,
    finrank_euclideanSpace, Fintype.card_fin] at h
  rw [← h, smul_eq_mul]
  congr 1
  rw [inv_pow, inv_inv, abs_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  norm_num

lemma lintegral_comp_four {n : ℕ} {f : Space n → ℝ≥0∞} (hf : Measurable f) :
    4 ^ n * ∫⁻ x, f ((4 : ℝ) • x) = ∫⁻ x, f x := by
  rw [← lintegral_comp_quarter (f := fun x => f ((4 : ℝ) • x)) (by fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [smul_inv_smul₀ (by norm_num)]

lemma lintegral_mul_dilated_kernel {n : ℕ} (θ : Space n) (s : ℝ) {G : Space n → ℝ≥0∞}
    (hG : Measurable G) (x : Space n) :
    ∫⁻ x', G x' * kernel θ s ((4 : ℝ)⁻¹ • (x - x'))
      = 4 ^ n * plateAverage θ s (fun u => G ((4 : ℝ) • u)) ((4 : ℝ)⁻¹ • x) := by
  rw [plateAverage_eq θ s (by fun_prop), ← lintegral_comp_quarter (by fun_prop)]
  refine lintegral_congr fun x' => ?_
  rw [smul_inv_smul₀ (by norm_num), smul_sub, mul_comm]

lemma cauchy_schwarz {n : ℕ} {f g : Space n → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, f x * g x ≤ (∫⁻ x, f x ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ^ 2) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable
  simpa only [ENNReal.rpow_two, Pi.mul_apply] using h

lemma sq_mul_rpow_half (B I : ℝ≥0∞) : (B ^ 2 * I) ^ (1 / 2 : ℝ) = B * I ^ (1 / 2 : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

lemma rpow_half_mul_self (I : ℝ≥0∞) : I ^ (1 / 2 : ℝ) * I ^ (1 / 2 : ℝ) = I := by
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num

lemma lintegral_sum_mul {n : ℕ} {ι : Type*} (s : Finset ι) (f g : ι → Space n → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x, ∑ i ∈ s, f i x * g i x = ∑ i ∈ s, ∫⁻ x, f i x * g i x :=
  lintegral_finsetSum _ fun i _ => (hf i).mul (hg i)

/-! ### The maximal average over a finite family of directions -/

/-- The maximal average over the plates of thickness `δ` about a finite family of directions. -/
noncomputable def maxAverage {n m : ℕ} (θ : Fin m → Space n) (δ : ℝ) (F : Space n → ℝ≥0∞)
    (x : Space n) : ℝ≥0∞ :=
  ⨆ j, plateAverage (θ j) δ F x

@[fun_prop]
lemma measurable_maxAverage {n m : ℕ} (θ : Fin m → Space n) (δ : ℝ) {F : Space n → ℝ≥0∞}
    (hF : Measurable F) : Measurable (maxAverage θ δ F) :=
  Measurable.iSup fun j => measurable_plateAverage (θ j) δ hF

/-- The dilated maximal average paired with `G`. -/
lemma lintegral_mul_dilated_maxAverage_le {n m : ℕ} (θ : Fin m → Space n) (s : ℝ) (B : ℝ≥0∞)
    (hB : ∀ G : Space n → ℝ≥0∞, Measurable G →
      ∫⁻ x, maxAverage θ s G x ^ 2 ≤ B ^ 2 * ∫⁻ x, G x ^ 2)
    {G : Space n → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x * maxAverage θ s (fun u => G ((4 : ℝ) • u)) ((4 : ℝ)⁻¹ • x)
      ≤ B * ∫⁻ x, G x ^ 2 := by
  have hG4 : Measurable fun u : Space n => G ((4 : ℝ) • u) := by fun_prop
  have h1 : ∫⁻ x, maxAverage θ s (fun u => G ((4 : ℝ) • u)) ((4 : ℝ)⁻¹ • x) ^ 2
      ≤ B ^ 2 * ∫⁻ x, G x ^ 2 := by
    rw [lintegral_comp_quarter (f := fun x => maxAverage θ s (fun u => G ((4 : ℝ) • u)) x ^ 2)
      ((measurable_maxAverage θ s hG4).pow_const 2),
      ← lintegral_comp_four (f := fun x => G x ^ 2) (hG.pow_const 2), mul_left_comm]
    exact mul_le_mul_right (hB _ hG4) _
  refine (cauchy_schwarz hG ((measurable_maxAverage θ s hG4).comp
    (measurable_const_smul (4 : ℝ)⁻¹))).trans ?_
  calc (∫⁻ x, G x ^ 2) ^ (1 / 2 : ℝ) *
        (∫⁻ x, maxAverage θ s (fun u => G ((4 : ℝ) • u)) ((4 : ℝ)⁻¹ • x) ^ 2) ^ (1 / 2 : ℝ)
      ≤ (∫⁻ x, G x ^ 2) ^ (1 / 2 : ℝ) * (B ^ 2 * ∫⁻ x, G x ^ 2) ^ (1 / 2 : ℝ) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow h1 (by norm_num)) _
    _ = B * ∫⁻ x, G x ^ 2 := by
        rw [sq_mul_rpow_half, mul_left_comm, rpow_half_mul_self]

/-- One pairing of two averages, bounded by the dilated averages about the first direction. -/
lemma lintegral_pair_le {n : ℕ} (hn : 2 ≤ n) (θ ν : Space n) (hθ : ‖θ‖ = 1)
    (hν : ‖ν‖ = 1) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (N : ℕ) (hN : 1 ≤ 2 ^ N * δ)
    {F H : Space n → ℝ≥0∞} (hF : Measurable F) (hH : Measurable H) :
    ∫⁻ y, plateAverage θ δ F y * plateAverage ν δ H y
      ≤ ∫⁻ x, F x * ∫⁻ x', H x' * (ENNReal.ofReal (kernelConst n) *
          ∑ k ∈ Finset.range (N + 1),
            kernel θ (min 1 (2 ^ k * δ)) ((4 : ℝ)⁻¹ • (x - x'))) := by
  rw [lintegral_plateAverage_mul_plateAverage θ ν δ hF hH]
  gcongr with x x'
  exact lintegral_kernel_mul_kernel_le hn θ ν hθ hν δ hδ hδ1 N hN x x'

/-- The dual form of the maximal estimate, with the improved constant. -/
lemma dual_bound {n m : ℕ} (hn : 2 ≤ n) (θ : Fin m → Space n) (hθ : ∀ j, ‖θ j‖ = 1) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (N : ℕ) (hN : 1 ≤ 2 ^ N * δ) (B : ℝ≥0∞)
    (hB : ∀ k : ℕ, ∀ G : Space n → ℝ≥0∞, Measurable G →
      ∫⁻ x, maxAverage θ (min 1 (2 ^ k * δ)) G x ^ 2 ≤ B ^ 2 * ∫⁻ x, G x ^ 2)
    (G : Fin m → Space n → ℝ≥0∞) (hG : ∀ j, Measurable (G j)) :
    ∫⁻ y, (∑ j, plateAverage (θ j) δ (G j) y) ^ 2
      ≤ ENNReal.ofReal (kernelConst n) * ((N + 1 : ℕ) * (4 ^ n * B)) *
          ∫⁻ x, (∑ j, G j x) ^ 2 := by
  set c : ℝ≥0∞ := ENNReal.ofReal (kernelConst n) with hc
  set S : Space n → ℝ≥0∞ := fun x => ∑ j, G j x with hS
  have hSm : Measurable S := Finset.measurable_fun_sum _ fun j _ => hG j
  let sc : ℕ → ℝ := fun k => min 1 (2 ^ k * δ)
  let Q : Fin m → Space n → Space n → ℝ≥0∞ := fun i x x' =>
    c * ∑ k ∈ Finset.range (N + 1), kernel (θ i) (sc k) ((4 : ℝ)⁻¹ • (x - x'))
  have hQm : ∀ i, Measurable fun z : Space n × Space n => Q i z.1 z.2 := fun i => by
    simp only [Q]; fun_prop
  have hQx : ∀ i x, Measurable (Q i x) := fun i x => by simp only [Q]; fun_prop
  have hinner : ∀ i x, ∫⁻ x', S x' * Q i x x'
      ≤ c * ∑ k ∈ Finset.range (N + 1),
          4 ^ n * maxAverage θ (sc k) (fun u => S ((4 : ℝ) • u)) ((4 : ℝ)⁻¹ • x) := by
    intro i x
    calc ∫⁻ x', S x' * Q i x x'
        = ∫⁻ x', c * ∑ k ∈ Finset.range (N + 1),
            S x' * kernel (θ i) (sc k) ((4 : ℝ)⁻¹ • (x - x')) := by
          refine lintegral_congr fun x' => ?_
          simp only [Q]
          rw [mul_left_comm, Finset.mul_sum]
      _ = c * ∑ k ∈ Finset.range (N + 1),
            ∫⁻ x', S x' * kernel (θ i) (sc k) ((4 : ℝ)⁻¹ • (x - x')) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_finsetSum _ fun k _ => by fun_prop]
      _ ≤ _ := by
          gcongr with k _
          rw [lintegral_mul_dilated_kernel (θ i) (sc k) hSm x]
          gcongr
          exact le_iSup (fun j => plateAverage (θ j) (sc k) (fun u => S ((4 : ℝ) • u))
            ((4 : ℝ)⁻¹ • x)) i
  have hS4 : Measurable fun u : Space n => S ((4 : ℝ) • u) := by fun_prop
  have hMm : ∀ k, Measurable fun x : Space n =>
      maxAverage θ (sc k) (fun u => S ((4 : ℝ) • u)) ((4 : ℝ)⁻¹ • x) := fun k =>
    (measurable_maxAverage θ (sc k) hS4).comp (measurable_const_smul (4 : ℝ)⁻¹)
  calc ∫⁻ y, (∑ j, plateAverage (θ j) δ (G j) y) ^ 2
      = ∑ i, ∑ j, ∫⁻ y, plateAverage (θ i) δ (G i) y * plateAverage (θ j) δ (G j) y := by
        simp_rw [sq, Finset.sum_mul_sum]
        rw [lintegral_finsetSum _ fun i _ => by
          exact Finset.measurable_fun_sum _ fun j _ =>
            (measurable_plateAverage _ _ (hG i)).mul (measurable_plateAverage _ _ (hG j))]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact lintegral_sum_mul _ (fun _ => plateAverage (θ i) δ (G i))
          (fun j => plateAverage (θ j) δ (G j)) (fun _ => measurable_plateAverage _ _ (hG i))
          fun j => measurable_plateAverage _ _ (hG j)
    _ ≤ ∑ i, ∑ j, ∫⁻ x, G i x * ∫⁻ x', G j x' * Q i x x' := by
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          lintegral_pair_le hn (θ i) (θ j) (hθ i) (hθ j) δ hδ hδ1 N hN (hG i) (hG j)
    _ = ∑ i, ∫⁻ x, G i x * ∫⁻ x', S x' * Q i x x' := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hin : ∀ j, Measurable fun x => ∫⁻ x', G j x' * Q i x x' := fun j =>
          Measurable.lintegral_prod_right' (f := fun z : Space n × Space n =>
            G j z.2 * Q i z.1 z.2) (((hG j).comp measurable_snd).mul (hQm i))
        rw [← lintegral_sum_mul _ (fun _ => G i) (fun j x => ∫⁻ x', G j x' * Q i x x')
          (fun _ => hG i) hin]
        refine lintegral_congr fun x => ?_
        rw [← Finset.mul_sum, ← lintegral_sum_mul _ G (fun _ => Q i x) hG fun _ => hQx i x]
        congr 1
        refine lintegral_congr fun x' => ?_
        simp only [hS]
        rw [Finset.sum_mul]
    _ ≤ ∑ i, ∫⁻ x, G i x * (c * ∑ k ∈ Finset.range (N + 1),
          4 ^ n * maxAverage θ (sc k) (fun u => S ((4 : ℝ) • u)) ((4 : ℝ)⁻¹ • x)) := by
        gcongr with i _ x
        exact hinner i x
    _ = ∫⁻ x, c * ∑ k ∈ Finset.range (N + 1),
          4 ^ n * (S x * maxAverage θ (sc k) (fun u => S ((4 : ℝ) • u)) ((4 : ℝ)⁻¹ • x)) := by
        rw [← lintegral_sum_mul _ G (fun _ x => c * ∑ k ∈ Finset.range (N + 1),
          4 ^ n * maxAverage θ (sc k) (fun u => S ((4 : ℝ) • u)) ((4 : ℝ)⁻¹ • x)) hG
          fun _ => (Finset.measurable_fun_sum _ fun k _ => (hMm k).const_mul _).const_mul _]
        refine lintegral_congr fun x => ?_
        rw [← Finset.sum_mul, mul_left_comm, Finset.mul_sum]
        simp only [hS, mul_left_comm]
    _ = c * ∑ k ∈ Finset.range (N + 1),
          4 ^ n * ∫⁻ x, S x * maxAverage θ (sc k) (fun u => S ((4 : ℝ) • u))
            ((4 : ℝ)⁻¹ • x) := by
        have hP : ∀ k, Measurable fun x : Space n =>
            S x * maxAverage θ (sc k) (fun u => S ((4 : ℝ) • u)) ((4 : ℝ)⁻¹ • x) := fun k =>
          hSm.mul (hMm k)
        rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun k _ => (hP k).const_mul _),
          lintegral_finsetSum _ fun k _ => (hP k).const_mul _]
        congr 1
        exact Finset.sum_congr rfl fun k _ => lintegral_const_mul _ (hP k)
    _ ≤ c * ∑ _k ∈ Finset.range (N + 1), 4 ^ n * (B * ∫⁻ x, S x ^ 2) := by
        gcongr with k _
        exact lintegral_mul_dilated_maxAverage_le θ (sc k) B (hB k) hSm
    _ = c * ((N + 1 : ℕ) * (4 ^ n * B)) * ∫⁻ x, S x ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-! ### The maximal estimate from its dual form -/

/-- A maximizing index can be chosen measurably. -/
lemma exists_measurable_index {n m : ℕ} (hm : 0 < m) (f : Fin m → Space n → ℝ≥0∞)
    (hf : ∀ j, Measurable (f j)) :
    ∃ ix : Space n → Fin m, (∀ j, MeasurableSet {x | ix x = j}) ∧
      ∀ x, f (ix x) x = ⨆ j, f j x := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hex : ∀ x, ∃ k : ℕ, ∃ h : k < m, f ⟨k, h⟩ x = ⨆ j, f j x := fun x => by
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => f j x)
    exact ⟨j.1, j.2, hj⟩
  have hmeas : Measurable fun x => Nat.find (hex x) := by
    refine measurable_find hex fun k => ?_
    by_cases h : k < m
    · simp only [h, exists_true_left]
      exact measurableSet_eq_fun (hf _) (Measurable.iSup hf)
    · simp [h]
  refine ⟨fun x => ⟨Nat.find (hex x), (Nat.find_spec (hex x)).1⟩, fun j => ?_,
    fun x => (Nat.find_spec (hex x)).2⟩
  have : {x | (⟨Nat.find (hex x), (Nat.find_spec (hex x)).1⟩ : Fin m) = j}
      = (fun x => Nat.find (hex x)) ⁻¹' {j.1} := by
    ext x; simp [Fin.ext_iff]
  rw [this]
  exact hmeas (measurableSet_singleton _)

/-- The trivial bound, by the number of directions. -/
lemma crude_bound {n m : ℕ} (hn : 2 ≤ n) (θ : Fin m → Space n) (hθ : ∀ j, ‖θ j‖ = 1) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {F : Space n → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, maxAverage θ δ F x ^ 2 ≤ m * ∫⁻ x, F x ^ 2 := by
  have h1 : ∀ x, maxAverage θ δ F x ^ 2 ≤ ∑ j, plateAverage (θ j) δ (fun y => F y ^ 2) x := by
    intro x
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp [maxAverage]
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => plateAverage (θ j) δ F x)
    rw [maxAverage, ← hj]
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j => plateAverage (θ j) δ (fun y => F y ^ 2) x) (fun _ _ => zero_le)
      (Finset.mem_univ j))
    simpa only [ENNReal.rpow_two] using
      plateAverage_rpow_le hn (θ j) (hθ j) δ hδ hδ1 hF 2 one_le_two x
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_finsetSum _ fun j _ => measurable_plateAverage _ _ (hF.pow_const 2)]
  simp_rw [fun j => lintegral_plateAverage hn (θ j) (hθ j) δ hδ hδ1 (hF.pow_const 2)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- From the constant `B` at all scales between `δ` and one to the constant `(D B)^{1/2}`. -/
lemma improve {n m : ℕ} (hn : 2 ≤ n) (θ : Fin m → Space n) (hθ : ∀ j, ‖θ j‖ = 1) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (N : ℕ) (hN : 1 ≤ 2 ^ N * δ) (B : ℝ≥0∞) (hB0 : B ≠ 0)
    (hB : ∀ k : ℕ, ∀ G : Space n → ℝ≥0∞, Measurable G →
      ∫⁻ x, maxAverage θ (min 1 (2 ^ k * δ)) G x ^ 2 ≤ B ^ 2 * ∫⁻ x, G x ^ 2)
    {F : Space n → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, maxAverage θ δ F x ^ 2
      ≤ ENNReal.ofReal (kernelConst n) * ((N + 1 : ℕ) * (4 ^ n * B)) * ∫⁻ x, F x ^ 2 := by
  set D : ℝ≥0∞ := ENNReal.ofReal (kernelConst n) * ((N + 1 : ℕ) * (4 ^ n * B)) with hD
  have hD0 : D ≠ 0 := by
    have h1 : ENNReal.ofReal (kernelConst n) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (kernelConst_pos hn)).ne'
    refine mul_ne_zero h1 (mul_ne_zero ?_ (mul_ne_zero ?_ hB0))
    · exact_mod_cast Nat.succ_ne_zero N
    · exact pow_ne_zero _ (by norm_num)
  set M := maxAverage θ δ F with hM
  have hMm : Measurable M := measurable_maxAverage θ δ hF
  set I := ∫⁻ x, F x ^ 2 with hI
  set J := ∫⁻ x, M x ^ 2 with hJ
  rcases eq_or_ne I ⊤ with hItop | hItop
  · rw [hItop, ENNReal.mul_top hD0]; exact le_top
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have : J = 0 := by simp [hJ, hM, maxAverage]
    rw [this]; exact zero_le
  have hJtop : J ≠ ⊤ :=
    ((crude_bound hn θ hθ δ hδ hδ1 hF).trans_lt
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) (lt_top_iff_ne_top.2 hItop))).ne
  rcases eq_or_ne J 0 with hJ0 | hJ0
  · rw [hJ0]; exact zero_le
  classical
  obtain ⟨ix, hixm, hix⟩ := exists_measurable_index hm (fun j => plateAverage (θ j) δ F)
    fun j => measurable_plateAverage (θ j) δ hF
  let G : Fin m → Space n → ℝ≥0∞ := fun j x => if ix x = j then M x else 0
  have hGm : ∀ j, Measurable (G j) := fun j => Measurable.ite (hixm j) hMm measurable_const
  have hGs : ∀ x, ∑ j, G j x = M x := fun x => by simp [G]
  have hdual := dual_bound hn θ hθ δ hδ hδ1 N hN B hB G hGm
  simp only [hGs] at hdual
  have hT : Measurable fun x => ∑ j, plateAverage (θ j) δ (G j) x :=
    Finset.measurable_fun_sum _ fun j _ => measurable_plateAverage _ _ (hGm j)
  have h1 : J ≤ I ^ (1 / 2 : ℝ) * (D * J) ^ (1 / 2 : ℝ) := by
    calc J = ∫⁻ x, ∑ j, plateAverage (θ j) δ F x * G j x := by
          refine lintegral_congr fun x => ?_
          have h2 : ∑ j, plateAverage (θ j) δ F x * G j x
              = plateAverage (θ (ix x)) δ F x * M x := by
            simp [G]
          rw [h2, hix x, sq]
          rfl
      _ = ∑ j, ∫⁻ x, F x * plateAverage (θ j) δ (G j) x := by
          rw [lintegral_sum_mul _ (fun j => plateAverage (θ j) δ F) G
            (fun j => measurable_plateAverage _ _ hF) hGm]
          exact Finset.sum_congr rfl fun j _ => lintegral_plateAverage_mul _ _ hF (hGm j)
      _ = ∫⁻ x, F x * ∑ j, plateAverage (θ j) δ (G j) x := by
          rw [← lintegral_sum_mul _ (fun _ => F) (fun j => plateAverage (θ j) δ (G j))
            (fun _ => hF) fun j => measurable_plateAverage _ _ (hGm j)]
          exact lintegral_congr fun x => by rw [Finset.mul_sum]
      _ ≤ _ := (cauchy_schwarz hF hT).trans
          (mul_le_mul_right (ENNReal.rpow_le_rpow hdual (by norm_num)) _)
  have h2 : J * J ≤ D * I * J := by
    calc J * J ≤ (I ^ (1 / 2 : ℝ) * (D * J) ^ (1 / 2 : ℝ)) *
          (I ^ (1 / 2 : ℝ) * (D * J) ^ (1 / 2 : ℝ)) := mul_le_mul' h1 h1
      _ = (I ^ (1 / 2 : ℝ) * I ^ (1 / 2 : ℝ)) *
          ((D * J) ^ (1 / 2 : ℝ) * (D * J) ^ (1 / 2 : ℝ)) := by
          ring
      _ = D * I * J := by rw [rpow_half_mul_self, rpow_half_mul_self]; ring
  exact (ENNReal.mul_le_mul_iff_left hJ0 hJtop).1 h2

/-- A nonempty set of positive numbers stable under `B ↦ (D B)^{1/2}` has a member below `2 D`. -/
lemma exists_le_two_mul (S : Set ℝ) (hne : S.Nonempty) (hpos : ∀ B ∈ S, 0 < B) (D : ℝ)
    (hD : 0 < D) (hS : ∀ B ∈ S, √(D * B) ∈ S) : ∃ B ∈ S, B ≤ 2 * D := by
  have hbdd : BddBelow S := ⟨0, fun B hB => (hpos B hB).le⟩
  have hb0 : 0 ≤ sInf S := le_csInf hne fun B hB => (hpos B hB).le
  have h1 : ∀ B ∈ S, sInf S ^ 2 / D ≤ B := fun B hB => by
    have h2 : sInf S ≤ √(D * B) := csInf_le hbdd (hS B hB)
    have h3 := (Real.le_sqrt hb0 (mul_pos hD (hpos B hB)).le).1 h2
    rw [div_le_iff₀ hD]; linarith
  have h4 : sInf S ^ 2 / D ≤ sInf S := le_csInf hne h1
  rw [div_le_iff₀ hD] at h4
  have h5 : sInf S < 2 * D := by
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith
  obtain ⟨B, hB, hlt⟩ := exists_lt_of_csInf_lt hne h5
  exact ⟨B, hB, hlt.le⟩

/-- The constant of the square integrable estimate. -/
noncomputable def sqConst (n N : ℕ) : ℝ := kernelConst n * ((N + 1 : ℕ) * 4 ^ n)

lemma sqConst_pos {n : ℕ} (hn : 2 ≤ n) (N : ℕ) : 0 < sqConst n N := by
  have := kernelConst_pos hn
  unfold sqConst; positivity

/-- The logarithmic maximal estimate for square integrable functions. -/
lemma sq_bound {n m : ℕ} (hn : 2 ≤ n) (θ : Fin m → Space n) (hθ : ∀ j, ‖θ j‖ = 1) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (N : ℕ) (hN : 1 ≤ 2 ^ N * δ) {F : Space n → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x, maxAverage θ δ F x ^ 2 ≤ ENNReal.ofReal (2 * sqConst n N) ^ 2 * ∫⁻ x, F x ^ 2 := by
  let S : Set ℝ := {B | 0 < B ∧ ∀ t : ℝ, δ ≤ t → t ≤ 1 → ∀ G : Space n → ℝ≥0∞, Measurable G →
    ∫⁻ x, maxAverage θ t G x ^ 2 ≤ ENNReal.ofReal B ^ 2 * ∫⁻ x, G x ^ 2}
  have hne : S.Nonempty := by
    refine ⟨m + 1, by positivity, fun t ht ht1 G hG => ?_⟩
    refine (crude_bound hn θ hθ t (hδ.trans_le ht) ht1 hG).trans (mul_le_mul_left ?_ _)
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hstep : ∀ B ∈ S, √(sqConst n N * B) ∈ S := by
    rintro B ⟨hB0, hB⟩
    have hDB := mul_pos (sqConst_pos hn N) hB0
    refine ⟨Real.sqrt_pos.2 hDB, fun t ht ht1 G hG => ?_⟩
    have ht0 := hδ.trans_le ht
    have hNt : 1 ≤ 2 ^ N * t := hN.trans (by gcongr)
    have h := improve hn θ hθ t ht0 ht1 N hNt (ENNReal.ofReal B)
      (ENNReal.ofReal_pos.2 hB0).ne'
      (fun k G hG => hB _ (ht.trans (le_min ht1
        (le_mul_of_one_le_left ht0.le (one_le_pow₀ (by norm_num))))) (min_le_left _ _) G hG) hG
    refine h.trans (le_of_eq ?_)
    congr 1
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hDB.le, sqConst,
      ENNReal.ofReal_mul (mul_nonneg (kernelConst_pos hn).le (by positivity)),
      ENNReal.ofReal_mul (kernelConst_pos hn).le, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
    norm_num
    ring
  obtain ⟨B, hBS, hB2⟩ := exists_le_two_mul S hne (fun B hB => hB.1) _ (sqConst_pos hn N) hstep
  refine (hBS.2 δ le_rfl hδ1 F hF).trans ?_
  gcongr

/-- The exponent `n` from the exponent two, by Jensen's inequality. -/
lemma rpow_bound {n m : ℕ} (hn : 2 ≤ n) (θ : Fin m → Space n) (hθ : ∀ j, ‖θ j‖ = 1) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (N : ℕ) (hN : 1 ≤ 2 ^ N * δ) {F : Space n → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x, maxAverage θ δ F x ^ (n : ℝ)
      ≤ ENNReal.ofReal (2 * sqConst n N) ^ 2 * ∫⁻ x, F x ^ (n : ℝ) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : ∀ a : ℝ≥0∞, a ^ (n : ℝ) = (a ^ ((n : ℝ) / 2)) ^ 2 := fun a => by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; congr 1; ring
  have h := sq_bound hn θ hθ δ hδ hδ1 N hN (F := fun y => F y ^ ((n : ℝ) / 2))
    (hF.pow_const _)
  simp_rw [hsq]
  refine le_trans (lintegral_mono fun x => ?_) h
  refine pow_le_pow_left' ?_ 2
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp only [maxAverage, iSup_of_empty, bot_eq_zero]
    rw [ENNReal.zero_rpow_of_pos (by linarith)]
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => plateAverage (θ j) δ F x)
  rw [maxAverage, ← hj]
  exact (plateAverage_rpow_le hn (θ j) (hθ j) δ hδ hδ1 hF _ (by linarith) x).trans
    (le_iSup (fun j => plateAverage (θ j) δ (fun y => F y ^ ((n : ℝ) / 2)) x) j)

/-- The number of dyadic scales. -/
lemma exists_scales (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ N : ℕ, 1 ≤ 2 ^ N * δ ∧ ((N + 1 : ℕ) : ℝ) ≤ 3 * Real.log (2 / δ) := by
  have hl2 := Real.log_two_gt_d9
  have hlog0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hq0 : 0 ≤ Real.log (1 / δ) / Real.log 2 := by positivity
  refine ⟨⌈Real.log (1 / δ) / Real.log 2⌉₊, ?_, ?_⟩
  · have h1 := Nat.le_ceil (Real.log (1 / δ) / Real.log 2)
    set N := ⌈Real.log (1 / δ) / Real.log 2⌉₊
    rw [div_le_iff₀ (by linarith), ← Real.log_pow] at h1
    have h2 := (Real.log_le_log_iff (by positivity) (by positivity)).1 h1
    rwa [div_le_iff₀ hδ] at h2
  · have h1 := (Nat.ceil_lt_add_one hq0).le
    set N := ⌈Real.log (1 / δ) / Real.log 2⌉₊
    have h3 : Real.log (2 / δ) = Real.log 2 + Real.log (1 / δ) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
    have h4 : Real.log (1 / δ) / Real.log 2 ≤ 3 / 2 * Real.log (1 / δ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    push_cast
    rw [h3]
    linarith

end Plates

theorem plate_maximal {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : ℝ≥0, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ (m : ℕ) (θ : Fin m → Space n), (∀ j, ‖θ j‖ = 1) →
      ∀ F : Space n → ℝ≥0∞, Measurable F →
        ∫⁻ x, (⨆ j, plateAverage (θ j) δ F x) ^ (n : ℝ)
          ≤ (C * ENNReal.ofReal (Real.log (2 / δ))) ^ (n : ℝ) * ∫⁻ x, F x ^ (n : ℝ) := by
  have hK := Plates.kernelConst_pos hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set A : ℝ := 6 * (Plates.kernelConst n * 4 ^ n) + 2 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A.toNNReal, fun δ hδ hδ1 m θ hθ F hF => ?_⟩
  obtain ⟨N, hN, hNlog⟩ := Plates.exists_scales δ hδ hδ1
  refine (Plates.rpow_bound hn θ hθ δ hδ hδ1 N hN hF).trans (mul_le_mul_left ?_ _)
  have hL : Real.log 2 ≤ Real.log (2 / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ]; linarith)
  have hl2 := Real.log_two_gt_d9
  set L := Real.log (2 / δ) with hLdef
  have hle : 2 * Plates.sqConst n N ≤ A * L := by
    have h1 : Plates.sqConst n N = Plates.kernelConst n * 4 ^ n * ((N + 1 : ℕ) : ℝ) := by
      unfold Plates.sqConst; ring
    have h2 : Plates.kernelConst n * 4 ^ n * ((N + 1 : ℕ) : ℝ)
        ≤ Plates.kernelConst n * 4 ^ n * (3 * L) := by gcongr
    rw [h1, hA]
    nlinarith
  have hone : 1 ≤ A * L := by
    have : 2 ≤ A := by rw [hA]; linarith [show 0 ≤ 6 * (Plates.kernelConst n * 4 ^ n) by positivity]
    nlinarith
  have hcoe : ((A.toNNReal : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal L = ENNReal.ofReal (A * L) := by
    rw [ENNReal.ofReal_mul hA0]; rfl
  rw [hcoe]
  calc ENNReal.ofReal (2 * Plates.sqConst n N) ^ 2 ≤ ENNReal.ofReal (A * L) ^ 2 := by gcongr
    _ = ENNReal.ofReal (A * L) ^ (2 : ℝ) := (ENNReal.rpow_two _).symm
    _ ≤ ENNReal.ofReal (A * L) ^ (n : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 hone) hnR

end ReverseSquareKnapp
