-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.ConeUpper.Exponents

/-! # The extension from the cone as a Fourier transform in the radial variable -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-- The function `r^{n-2} E_S(g(r, ·))(r x)`, whose Fourier transform in `r` is the extension from
the cone. -/
noncomputable def radialPart {n : ℕ} (S : Set (Space n)) (g : ℝ × Space n → ℂ) (r : ℝ)
    (x : Space n) : ℂ :=
  ((r ^ (n - 2) : ℝ) : ℂ) * extension S (fun ξ => g (r, ξ)) (r • x)

variable {n : ℕ} {S : Set (Space n)} {g : ℝ × Space n → ℂ}

theorem measurable_extensionKernel (hg : Measurable g) :
    Measurable fun p : (ℝ × Space n) × Space n =>
      cexp (I * (⟪p.1.1 • p.1.2, p.2⟫ : ℝ)) * g (p.1.1, p.2) := by
  have h1 : Measurable fun p : (ℝ × Space n) × Space n => (⟪p.1.1 • p.1.2, p.2⟫ : ℝ) := by
    fun_prop
  have h2 : Measurable fun p : (ℝ × Space n) × Space n => g (p.1.1, p.2) := by
    fun_prop
  fun_prop

theorem stronglyMeasurable_radialPart [IsFiniteMeasure (areaMeasure S)] (hg : Measurable g) :
    StronglyMeasurable (Function.uncurry (radialPart S g)) := by
  have h1 : StronglyMeasurable fun p : ℝ × Space n =>
      ∫ ξ, cexp (I * (⟪p.1 • p.2, ξ⟫ : ℝ)) * g (p.1, ξ) ∂(areaMeasure S) :=
    (measurable_extensionKernel hg).stronglyMeasurable.integral_prod_right'
  have h2 : Measurable fun p : ℝ × Space n => ((p.1 ^ (n - 2) : ℝ) : ℂ) := by fun_prop
  exact h2.stronglyMeasurable.mul h1

theorem norm_cexp_I_mul_coneUpper (s : ℝ) : ‖cexp (I * (s : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem norm_extension_le [IsFiniteMeasure (areaMeasure S)] {f : Space n → ℂ} {B : ℝ}
    (hB : ∀ ξ, ‖f ξ‖ ≤ B) (x : Space n) :
    ‖extension S f x‖ ≤ B * (areaMeasure S).real univ := by
  refine norm_integral_le_of_norm_le_const (ae_of_all _ fun ξ => ?_)
  rw [norm_mul, norm_cexp_I_mul_coneUpper, one_mul]
  exact hB ξ

theorem mem_coneShell_iff {R : ℕ} {y : ℝ × Space n} :
    y ∈ coneShell R ↔ y.1 ∈ Ioo ((R : ℝ) + 1)⁻¹ ((R : ℝ) + 1) := Iff.rfl

theorem radialPart_eq_zero {R : ℕ} (hR : ∀ y, g y ≠ 0 → y ∈ coneShell R) {r : ℝ}
    (hr : r ∉ Ioo ((R : ℝ) + 1)⁻¹ ((R : ℝ) + 1)) (x : Space n) : radialPart S g r x = 0 := by
  have h : ∀ ξ, g (r, ξ) = 0 := fun ξ => by
    by_contra h0
    exact hr (hR _ h0)
  simp [radialPart, extension, h]

theorem norm_radialPart_le [IsFiniteMeasure (areaMeasure S)] {B : ℝ} (hB : ∀ y, ‖g y‖ ≤ B) {R : ℕ}
    (hR : ∀ y, g y ≠ 0 → y ∈ coneShell R) (r : ℝ) (x : Space n) :
    ‖radialPart S g r x‖ ≤ ((R : ℝ) + 1) ^ (n - 2) * (B * (areaMeasure S).real univ) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  by_cases hr : r ∈ Ioo ((R : ℝ) + 1)⁻¹ ((R : ℝ) + 1)
  · have hr0 : 0 < r := lt_trans (by positivity) hr.1
    rw [radialPart, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
    · exact hr.2.le
    · exact norm_extension_le (fun ξ => hB _) _
  · rw [radialPart_eq_zero hR hr, norm_zero]
    positivity

theorem memLp_radialPart [IsFiniteMeasure (areaMeasure S)] (hg : Measurable g) {B : ℝ}
    (hB : ∀ y, ‖g y‖ ≤ B) {R : ℕ} (hR : ∀ y, g y ≠ 0 → y ∈ coneShell R) (x : Space n) (p : ℝ≥0∞) :
    MemLp (fun r => radialPart S g r x) p volume := by
  have hm : StronglyMeasurable fun r => radialPart S g r x :=
    (stronglyMeasurable_radialPart hg).comp_measurable measurable_prodMk_right
  have h1 : (fun r => radialPart S g r x) =
      (Ioo ((R : ℝ) + 1)⁻¹ ((R : ℝ) + 1)).indicator fun r => radialPart S g r x := by
    ext r
    by_cases hr : r ∈ Ioo ((R : ℝ) + 1)⁻¹ ((R : ℝ) + 1)
    · rw [indicator_of_mem hr]
    · rw [indicator_of_notMem hr, radialPart_eq_zero hR hr]
  rw [h1, memLp_indicator_iff_restrict (measurableSet_Ioo (a := ((R : ℝ) + 1)⁻¹)).nullMeasurableSet]
  exact MemLp.of_bound hm.aestronglyMeasurable _ (ae_of_all _ fun r => norm_radialPart_le hB hR r x)

theorem coneMeasure_coneShell_lt_top [IsFiniteMeasure (areaMeasure S)] (R : ℕ) :
    coneMeasure S (coneShell R) < ⊤ := by
  have h1 : (coneShell R : Set (ℝ × Space n)) =
      Ioo ((R : ℝ) + 1)⁻¹ ((R : ℝ) + 1) ×ˢ (univ : Set (Space n)) := by
    ext y
    simp [mem_coneShell_iff]
  rw [h1, coneMeasure, Measure.prod_prod, withDensity_apply _ measurableSet_Ioo]
  refine ENNReal.mul_lt_top ?_ (measure_lt_top _ _)
  have h2 : ∫⁻ r in Ioo ((R : ℝ) + 1)⁻¹ ((R : ℝ) + 1), ENNReal.ofReal (r ^ (n - 2))
        ∂(volume.restrict (Ioi 0)) ≤
      ∫⁻ _ in Ioo ((R : ℝ) + 1)⁻¹ ((R : ℝ) + 1), ENNReal.ofReal (((R : ℝ) + 1) ^ (n - 2))
        ∂(volume.restrict (Ioi 0)) := by
    refine setLIntegral_mono measurable_const fun r hr => ?_
    have hr0 : 0 < r := lt_trans (by positivity) hr.1
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr0.le hr.2.le _)
  refine h2.trans_lt ?_
  rw [setLIntegral_const]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  exact (Measure.restrict_apply_le _ _).trans_lt (by simp [Real.volume_Ioo])

theorem integrable_coneKernel [IsFiniteMeasure (areaMeasure S)] (hg : Measurable g) {B : ℝ}
    (hB : ∀ y, ‖g y‖ ≤ B) {R : ℕ} (hR : ∀ y, g y ≠ 0 → y ∈ coneShell R) (z : Space n × ℝ) :
    Integrable (fun y : ℝ × Space n => cexp (I * (y.1 * (⟪z.1, y.2⟫ + z.2) : ℝ)) * g y)
      (coneMeasure S) := by
  have hm : Measurable fun y : ℝ × Space n =>
      cexp (I * (y.1 * (⟪z.1, y.2⟫ + z.2) : ℝ)) * g y := by
    have h1 : Measurable fun y : ℝ × Space n => (y.1 * (⟪z.1, y.2⟫ + z.2) : ℝ) := by fun_prop
    fun_prop
  have hs : MeasurableSet (coneShell R : Set (ℝ × Space n)) :=
    measurableSet_Ioo.preimage measurable_fst
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := coneShell R) ?_ fun y hy => ?_
  · refine IntegrableOn.of_bound (coneMeasure_coneShell_lt_top R) hm.aestronglyMeasurable B
      (ae_of_all _ fun y => ?_)
    rw [norm_mul, norm_cexp_I_mul_coneUpper, one_mul]
    exact hB y
  · have : g y = 0 := by
      by_contra h0
      exact hy (hR y h0)
    rw [this, mul_zero]

/-- The extension from the cone is a Fourier transform in the radial variable. -/
theorem coneExtension_eq_integral [IsFiniteMeasure (areaMeasure S)] (hg : Measurable g) {B : ℝ}
    (hB : ∀ y, ‖g y‖ ≤ B) {R : ℕ} (hR : ∀ y, g y ≠ 0 → y ∈ coneShell R) (x : Space n) (t : ℝ) :
    coneExtension S g (x, t) =
      ∫ r in Ioi (0 : ℝ), cexp (I * (⟪t, r⟫ : ℝ)) * radialPart S g r x := by
  have hint := integrable_coneKernel (S := S) hg hB hR (x, t)
  rw [coneMeasure] at hint
  rw [coneExtension, coneMeasure, integral_prod _ hint]
  have hd : Measurable fun r : ℝ => Real.toNNReal (r ^ (n - 2)) := by fun_prop
  change ∫ r, _ ∂((volume.restrict (Ioi (0 : ℝ))).withDensity
    fun r => (Real.toNNReal (r ^ (n - 2)) : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul hd]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : (0 : ℝ) < r := hr
  simp only [radialPart, extension]
  rw [NNReal.smul_def, Real.coe_toNNReal _ (by positivity), Complex.real_smul, mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [real_inner_smul_left]
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

theorem stronglyMeasurable_coneExtension [IsFiniteMeasure (areaMeasure S)] (hg : Measurable g) :
    StronglyMeasurable (coneExtension S g) := by
  have h1 : Measurable fun p : (Space n × ℝ) × (ℝ × Space n) =>
      (p.2.1 * (⟪p.1.1, p.2.2⟫ + p.1.2) : ℝ) := by fun_prop
  have h2 : Measurable fun p : (Space n × ℝ) × (ℝ × Space n) =>
      cexp (I * (p.2.1 * (⟪p.1.1, p.2.2⟫ + p.1.2) : ℝ)) * g p.2 := by fun_prop
  have : SFinite (coneMeasure S) := by
    unfold coneMeasure
    infer_instance
  exact h2.stronglyMeasurable.integral_prod_right'

/-! ### The norm in the space variable -/

theorem lintegral_comp_smul_space (f : Space n → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, f (r • x) = ENNReal.ofReal (r ^ n)⁻¹ * ∫⁻ x, f x := by
  have h1 := lintegral_map_equiv (μ := (volume : Measure (Space n))) f
    (MeasurableEquiv.smul₀ r hr.ne')
  rw [MeasurableEquiv.coe_smul₀] at h1
  rw [← h1, Measure.map_addHaar_smul _ hr.ne', lintegral_smul_measure, finrank_euclideanSpace,
    Fintype.card_fin, abs_of_pos (by positivity), smul_eq_mul]

theorem lintegral_radialPart {q : ℝ} (hq : 0 < q) {r : ℝ} (hr : 0 < r) :
    (∫⁻ x, ‖radialPart S g r x‖ₑ ^ q) ^ (1 / q) =
      ENNReal.ofReal (r ^ ((n - 2 : ℕ) - n * (1 / q) : ℝ)) *
        (∫⁻ x, ‖extension S (fun ξ => g (r, ξ)) x‖ₑ ^ q) ^ (1 / q) := by
  have h1 : ∀ x, ‖radialPart S g r x‖ₑ ^ q = ENNReal.ofReal (r ^ (n - 2)) ^ q *
      ‖extension S (fun ξ => g (r, ξ)) (r • x)‖ₑ ^ q := fun x => by
    rw [radialPart, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    congr 2
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top),
    lintegral_comp_smul_space (fun x => ‖extension S (fun ξ => g (r, ξ)) x‖ₑ ^ q) hr, ← mul_assoc,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  congr 1
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  congr 1
  rw [← Real.rpow_natCast r (n - 2), ← Real.rpow_natCast r n, ← Real.rpow_neg hr.le,
    ← Real.rpow_mul hr.le, ← Real.rpow_add hr, ← Real.rpow_mul hr.le]
  congr 1
  field_simp
  ring

end ReverseSquareKnapp
