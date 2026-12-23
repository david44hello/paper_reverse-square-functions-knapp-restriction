-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.ConeUpper.Radial
public import ReverseSquareKnapp.Knapp.ConeUpper.Minkowski

/-! # Bounds for one dyadic shell of the cone -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

variable {n : ℕ} {S : Set (Space n)} {g : ℝ × Space n → ℂ}

/-- The `L^P` norm in the radial variable over a dyadic shell, at a fixed point in space. -/
noncomputable def shellNorm (S : Set (Space n)) (g : ℝ × Space n → ℂ) (P : ℝ) (k : ℤ)
    (x : Space n) : ℝ≥0∞ :=
  (∫⁻ r in dyadicShell k, ‖radialPart S g r x‖ₑ ^ P) ^ (1 / P)

/-- The density in the radial variable of the `a`-th power of `|g|` on the cone. -/
noncomputable def radialDensity (S : Set (Space n)) (g : ℝ × Space n → ℂ) (a r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (r ^ (n - 2)) * ∫⁻ ξ, ‖g (r, ξ)‖ₑ ^ a ∂(areaMeasure S)

theorem measurable_radialDensity [IsFiniteMeasure (areaMeasure S)] (hg : Measurable g) (a : ℝ) :
    Measurable (radialDensity S g a) := by
  have h1 : Measurable fun r : ℝ => ∫⁻ ξ, ‖g (r, ξ)‖ₑ ^ a ∂(areaMeasure S) :=
    (hg.enorm.pow_const a).lintegral_prod_right'
  have h2 : Measurable fun r : ℝ => ENNReal.ofReal (r ^ (n - 2)) := by fun_prop
  exact h2.mul h1

theorem measurable_shellNorm [IsFiniteMeasure (areaMeasure S)] (hg : Measurable g) (P : ℝ)
    (k : ℤ) : Measurable (shellNorm S g P k) := by
  have h1 : Measurable fun x : Space n =>
      ∫⁻ r in dyadicShell k, ‖radialPart S g r x‖ₑ ^ P :=
    ((stronglyMeasurable_radialPart hg).measurable.enorm.pow_const P).lintegral_prod_left'
  exact h1.pow_const _

/-- The powers of `|g|` on the shells add up to its integral on the cone. -/
theorem tsum_lintegral_radialDensity [IsFiniteMeasure (areaMeasure S)] (hg : Measurable g)
    (a : ℝ) :
    ∑' k : ℤ, ∫⁻ r in dyadicShell k, radialDensity S g a r
      = ∫⁻ y, ‖g y‖ₑ ^ a ∂(coneMeasure S) := by
  have h1 : Measurable fun r : ℝ => ENNReal.ofReal (r ^ (n - 2)) := by fun_prop
  have h2 : Measurable fun r : ℝ => ∫⁻ ξ, ‖g (r, ξ)‖ₑ ^ a ∂(areaMeasure S) :=
    (hg.enorm.pow_const a).lintegral_prod_right'
  rw [← lintegral_iUnion measurableSet_dyadicShell pairwise_disjoint_dyadicShell,
    iUnion_dyadicShell, coneMeasure, lintegral_prod _ (hg.enorm.pow_const a).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ h1 h2]
  rfl

/-- The patch bound for the radial part. -/
theorem lintegral_radialPart_le [IsFiniteMeasure (areaMeasure S)] (hg : Measurable g) {B : ℝ}
    (hB : ∀ y, ‖g y‖ ≤ B) {q a : ℝ} (hq : 0 < q) (ha : 0 < a) {K : ℝ≥0}
    (hK : ∀ f : Space n → ℂ, MemLp f (ENNReal.ofReal a) (areaMeasure S) →
      eLpNorm (extension S f) (ENNReal.ofReal q) volume
        ≤ K * eLpNorm f (ENNReal.ofReal a) (areaMeasure S)) {r : ℝ} (hr : 0 < r) :
    (∫⁻ x, ‖radialPart S g r x‖ₑ ^ q) ^ (1 / q) ≤
      ENNReal.ofReal (r ^ ((n - 2 : ℕ) - n * (1 / q) : ℝ)) *
        (K * (∫⁻ ξ, ‖g (r, ξ)‖ₑ ^ a ∂(areaMeasure S)) ^ (1 / a)) := by
  rw [lintegral_radialPart hq hr]
  gcongr
  have hgr : Measurable fun ξ => g (r, ξ) := hg.comp measurable_prodMk_left
  have hext : StronglyMeasurable (extension S fun ξ => g (r, ξ)) := by
    have h1 : Measurable fun p : Space n × Space n =>
        cexp (I * (⟪p.1, p.2⟫ : ℝ)) * g (r, p.2) := by
      have h2 : Measurable fun p : Space n × Space n => (⟪p.1, p.2⟫ : ℝ) := by fun_prop
      fun_prop
    exact h1.stronglyMeasurable.integral_prod_right'
  have h3 := hK _ (MemLp.of_bound hgr.aestronglyMeasurable B (ae_of_all _ fun ξ => hB (r, ξ)))
  rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top
      hext.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using ha) ENNReal.ofReal_ne_top
      hgr.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal ha.le] at h3

/-- The patch bound on a shell, with the dyadic power separated from the density. -/
theorem lintegral_radialPart_le_shell [IsFiniteMeasure (areaMeasure S)] (hn : 2 ≤ n)
    (hg : Measurable g) {B : ℝ} (hB : ∀ y, ‖g y‖ ≤ B) {q a : ℝ} (hqa : IsKnappPair n q a)
    {K : ℝ≥0} (hK : ∀ f : Space n → ℂ, MemLp f (ENNReal.ofReal a) (areaMeasure S) →
      eLpNorm (extension S f) (ENNReal.ofReal q) volume
        ≤ K * eLpNorm f (ENNReal.ofReal a) (areaMeasure S)) {k : ℤ} {r : ℝ}
    (hr : r ∈ dyadicShell k) :
    (∫⁻ x, ‖radialPart S g r x‖ₑ ^ q) ^ (1 / q) ≤
      K * ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * (1 - 1 / q - 1 / a)))) *
        radialDensity S g a r ^ (1 / a) := by
  have hr0 : 0 < r := dyadicShell_subset k hr
  have ha := hqa.pos hn
  have hq : 0 < q := by linarith [hqa.two_lt_coneUpper hn]
  have hβ : 0 < 1 - 1 / q - 1 / a := by linarith [hqa.inv_a_lt hn]
  refine (lintegral_radialPart_le hg hB hq ha hK hr0).trans ?_
  have h1 : r ^ ((n - 2 : ℕ) - n * (1 / q) : ℝ) =
      r ^ (-(1 - 1 / q - 1 / a)) * (r ^ (n - 2)) ^ (1 / a) := by
    rw [← Real.rpow_natCast r (n - 2), ← Real.rpow_mul hr0.le, ← Real.rpow_add hr0]
    congr 1
    have := hqa.power_eq hn
    push_cast [Nat.cast_sub hn] at this ⊢
    linarith
  have h2 : r ^ (-(1 - 1 / q - 1 / a)) ≤ (2 : ℝ) ^ (-((k : ℝ) * (1 - 1 / q - 1 / a))) := by
    rw [neg_mul_eq_mul_neg, Real.rpow_mul zero_le_two, Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hr.1 (by linarith)
  rw [h1, ENNReal.ofReal_mul (by positivity), radialDensity,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  calc _ = K * ENNReal.ofReal (r ^ (-(1 - 1 / q - 1 / a))) *
        (ENNReal.ofReal ((r ^ (n - 2)) ^ (1 / a)) *
          (∫⁻ ξ, ‖g (r, ξ)‖ₑ ^ a ∂(areaMeasure S)) ^ (1 / a)) := by ring
    _ ≤ _ := by gcongr

/-- Hölder's inequality on a dyadic shell. -/
theorem lintegral_shell_rpow_le {P a : ℝ} (hP : 0 < P) (hPa : P ≤ a) {w : ℝ → ℝ≥0∞}
    (hw : Measurable w) (k : ℤ) :
    (∫⁻ r in dyadicShell k, (w r ^ (1 / a)) ^ P) ^ (1 / P) ≤
      (∫⁻ r in dyadicShell k, w r) ^ (1 / a) *
        ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (1 / P - 1 / a))) := by
  have ha : 0 < a := hP.trans_le hPa
  have h1 := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (μ := volume.restrict (dyadicShell k))
    (f := fun r => w r ^ (1 / a)) hP hPa (hw.pow_const _).aestronglyMeasurable
  simp only [eLpNorm', enorm_eq_self, Measure.restrict_apply_univ, volume_dyadicShell] at h1
  have h2 : ∀ r, (w r ^ (1 / a)) ^ a = w r := fun r => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel ha.ne', ENNReal.rpow_one]
  simp_rw [h2] at h1
  rwa [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul zero_le_two] at h1

/-- The bound for one shell, before the integration in space. -/
theorem lintegral_shell_le [IsFiniteMeasure (areaMeasure S)] (hn : 2 ≤ n)
    (hg : Measurable g) {B : ℝ} (hB : ∀ y, ‖g y‖ ≤ B) {q a : ℝ} (hqa : IsKnappPair n q a)
    {K : ℝ≥0} (hK : ∀ f : Space n → ℂ, MemLp f (ENNReal.ofReal a) (areaMeasure S) →
      eLpNorm (extension S f) (ENNReal.ofReal q) volume
        ≤ K * eLpNorm f (ENNReal.ofReal a) (areaMeasure S)) {P : ℝ} (hP : 0 < P) (hPa : P ≤ a)
    (k : ℤ) :
    (∫⁻ r in dyadicShell k, ((∫⁻ x, ‖radialPart S g r x‖ₑ ^ q) ^ (1 / q)) ^ P) ^ (1 / P) ≤
      K * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (1 / P - (1 - 1 / q)))) *
        (∫⁻ r in dyadicShell k, radialDensity S g a r) ^ (1 / a) := by
  set A : ℝ≥0∞ := K * ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * (1 - 1 / q - 1 / a)))) with hA
  have hAtop : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  calc _ ≤ (∫⁻ r in dyadicShell k, (A * radialDensity S g a r ^ (1 / a)) ^ P) ^ (1 / P) := by
        gcongr ?_ ^ (1 / P)
        refine setLIntegral_mono (by
          have := measurable_radialDensity (S := S) hg a
          fun_prop) fun r hr => ?_
        exact ENNReal.rpow_le_rpow (lintegral_radialPart_le_shell hn hg hB hqa hK hr) hP.le
    _ = A * (∫⁻ r in dyadicShell k, (radialDensity S g a r ^ (1 / a)) ^ P) ^ (1 / P) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hP.le]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hP.le hAtop),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hP.ne', ENNReal.rpow_one]
    _ ≤ A * ((∫⁻ r in dyadicShell k, radialDensity S g a r) ^ (1 / a) *
          ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (1 / P - 1 / a)))) := by
        gcongr
        exact lintegral_shell_rpow_le hP hPa (measurable_radialDensity hg a) k
    _ = K * (ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * (1 - 1 / q - 1 / a)))) *
          ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (1 / P - 1 / a)))) *
          (∫⁻ r in dyadicShell k, radialDensity S g a r) ^ (1 / a) := by
        rw [hA]
        ring
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add zero_lt_two]
        congr 4
        ring

/-- The bound for one shell after the integration in space, by Minkowski's inequality. -/
theorem lintegral_shellNorm_le [IsFiniteMeasure (areaMeasure S)] (hn : 2 ≤ n)
    (hg : Measurable g) {B : ℝ} (hB : ∀ y, ‖g y‖ ≤ B) {q a : ℝ} (hqa : IsKnappPair n q a)
    {K : ℝ≥0} (hK : ∀ f : Space n → ℂ, MemLp f (ENNReal.ofReal a) (areaMeasure S) →
      eLpNorm (extension S f) (ENNReal.ofReal q) volume
        ≤ K * eLpNorm f (ENNReal.ofReal a) (areaMeasure S)) {P : ℝ} (hP : 0 < P) (hPa : P ≤ a)
    (k : ℤ) :
    ∫⁻ x, shellNorm S g P k x ^ q ≤
      (K * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (1 / P - (1 - 1 / q)))) *
        (∫⁻ r in dyadicShell k, radialDensity S g a r) ^ (1 / a)) ^ q := by
  have hq : 0 < q := by linarith [hqa.two_lt_coneUpper hn]
  have hPq : P ≤ q := hPa.trans (hqa.lt_coneUpper hn).le
  have hmink := lintegral_lintegral_rpow_le (μ := volume.restrict (dyadicShell k))
    (ν := (volume : Measure (Space n))) (p := q / P) (by rwa [le_div_iff₀ hP, one_mul])
    (f := fun r x => ‖radialPart S g r x‖ₑ ^ P)
    ((stronglyMeasurable_radialPart hg).measurable.enorm.pow_const P)
  calc ∫⁻ x, shellNorm S g P k x ^ q
      = ∫⁻ x, (∫⁻ r in dyadicShell k, ‖radialPart S g r x‖ₑ ^ P) ^ (q / P) := by
        refine lintegral_congr fun x => ?_
        rw [shellNorm, ← ENNReal.rpow_mul]
        congr 1
        ring
    _ ≤ _ := hmink
    _ = ((∫⁻ r in dyadicShell k, ((∫⁻ x, ‖radialPart S g r x‖ₑ ^ q) ^ (1 / q)) ^ P) ^
          (1 / P)) ^ q := by
        have h1 : ∀ r x, (‖radialPart S g r x‖ₑ ^ P) ^ (q / P) = ‖radialPart S g r x‖ₑ ^ q :=
          fun r x => by rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hP.ne']
        have h2 : ∀ y : ℝ≥0∞, y ^ (1 / (q / P)) = (y ^ (1 / q)) ^ P := fun y => by
          rw [← ENNReal.rpow_mul]
          congr 1
          field_simp
        simp_rw [h1, h2]
        rw [← ENNReal.rpow_mul]
        congr 1
        ring
    _ ≤ _ := ENNReal.rpow_le_rpow (lintegral_shell_le hn hg hB hqa hK hP hPa k) hq.le

end ReverseSquareKnapp
