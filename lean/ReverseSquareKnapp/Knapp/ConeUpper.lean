-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Interpolation
public import ReverseSquareKnapp.Knapp.LorentzBasic
public import ReverseSquareKnapp.Knapp.HausdorffYoung
public import ReverseSquareKnapp.Knapp.ConeUpper.Shell

/-! # The entire cone: strong and Lorentz bounds from the patch -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory

/-- The contribution of a dyadic shell to the extension from the cone. -/
noncomputable def shellExtension {n : ℕ} (S : Set (Space n)) (g : ℝ × Space n → ℂ) (k : ℤ)
    (x : Space n) (t : ℝ) : ℂ :=
  ∫ r, cexp (I * (⟪t, r⟫ : ℝ)) * (dyadicShell k).indicator (fun r => radialPart S g r x) r

/-- The coefficient of a shell in the dyadic interpolation, at the exponent `Q`. -/
noncomputable def shellCoeff {n : ℕ} (S : Set (Space n)) (g : ℝ × Space n → ℂ) (D : ℝ≥0)
    (q Q : ℝ) (k : ℤ) (x : Space n) : ℝ≥0∞ :=
  D * ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * (1 / q - 1 / Q)))) * shellNorm S g (Q / (Q - 1)) k x

section Shells

variable {n : ℕ} {S : Set (Space n)} {g : ℝ × Space n → ℂ} [IsFiniteMeasure (areaMeasure S)]

theorem stronglyMeasurable_shellExtension (hg : Measurable g) (k : ℤ) (x : Space n) :
    StronglyMeasurable (shellExtension S g k x) := by
  have h1 : Measurable fun r => radialPart S g r x :=
    (stronglyMeasurable_radialPart hg).measurable.comp measurable_prodMk_right
  have h2 : Measurable ((dyadicShell k).indicator fun r => radialPart S g r x) :=
    h1.indicator (measurableSet_dyadicShell k)
  have h3 : Measurable fun p : ℝ × ℝ => (⟪p.1, p.2⟫ : ℝ) := by fun_prop
  have h4 : Measurable fun p : ℝ × ℝ => cexp (I * (⟪p.1, p.2⟫ : ℝ)) *
      (dyadicShell k).indicator (fun r => radialPart S g r x) p.2 := by fun_prop
  exact h4.stronglyMeasurable.integral_prod_right'

/-- The extension from the cone is bounded pointwise by the sum over the shells. -/
theorem enorm_coneExtension_le_tsum (hg : Measurable g) {B : ℝ} (hB : ∀ y, ‖g y‖ ≤ B) {R : ℕ}
    (hR : ∀ y, g y ≠ 0 → y ∈ coneShell R) (x : Space n) (t : ℝ) :
    ‖coneExtension S g (x, t)‖ₑ ≤ ∑' k, ‖shellExtension S g k x t‖ₑ := by
  have h1 : Integrable fun r => radialPart S g r x :=
    memLp_one_iff_integrable.1 (memLp_radialPart hg hB hR x 1)
  have h2 : Integrable fun r => cexp (I * (⟪t, r⟫ : ℝ)) * radialPart S g r x := by
    have h3 : Measurable fun r : ℝ => (⟪t, r⟫ : ℝ) := by fun_prop
    have h4 : Measurable fun r : ℝ => cexp (I * (⟪t, r⟫ : ℝ)) := by fun_prop
    refine h1.bdd_mul (c := 1) h4.aestronglyMeasurable (ae_of_all _ fun r => ?_)
    rw [norm_cexp_I_mul_coneUpper]
  have h5 : ∀ k, shellExtension S g k x t =
      ∫ r in dyadicShell k, cexp (I * (⟪t, r⟫ : ℝ)) * radialPart S g r x := fun k => by
    rw [shellExtension, ← integral_indicator (measurableSet_dyadicShell k)]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    by_cases hr : r ∈ dyadicShell k
    · simp only [indicator_of_mem hr]
    · simp only [indicator_of_notMem hr, mul_zero]
  rw [coneExtension_eq_integral hg hB hR, ← iUnion_dyadicShell,
    integral_iUnion measurableSet_dyadicShell pairwise_disjoint_dyadicShell h2.integrableOn]
  simp_rw [h5]
  exact enorm_tsum_le_tsum_enorm

/-- The Hausdorff-Young inequality on one shell. -/
theorem eLpNorm_shellExtension_le (hg : Measurable g) {B : ℝ} (hB : ∀ y, ‖g y‖ ≤ B) {R : ℕ}
    (hR : ∀ y, g y ≠ 0 → y ∈ coneShell R) {q Q : ℝ} (hQ : 2 < Q) {D : ℝ≥0}
    (hD : ∀ f : ℝ → ℂ, Integrable f → MemLp f 2 →
      eLpNorm (fun x : ℝ => ∫ ξ, cexp (I * (⟪x, ξ⟫ : ℝ)) * f ξ) (ENNReal.ofReal Q) volume
        ≤ D * eLpNorm f (ENNReal.ofReal (Q / (Q - 1))) volume) (k : ℤ) (x : Space n) :
    eLpNorm (shellExtension S g k x) (ENNReal.ofReal Q) volume ≤
      shellCoeff S g D q Q k x * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * 1 * (1 / q - 1 / Q))) := by
  have hP : 0 < Q / (Q - 1) := div_pos (by linarith) (by linarith)
  have hs := measurableSet_dyadicShell k
  have hm : StronglyMeasurable fun r => radialPart S g r x :=
    (stronglyMeasurable_radialPart hg).comp_measurable measurable_prodMk_right
  have h1 := hD ((dyadicShell k).indicator fun r => radialPart S g r x)
    (memLp_one_iff_integrable.1 ((memLp_radialPart hg hB hR x 1).indicator hs.nullMeasurableSet))
    ((memLp_radialPart hg hB hR x 2).indicator hs.nullMeasurableSet)
  have h2 : eLpNorm ((dyadicShell k).indicator fun r => radialPart S g r x)
      (ENNReal.ofReal (Q / (Q - 1))) volume = shellNorm S g (Q / (Q - 1)) k x := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hP) ENNReal.ofReal_ne_top
        hm.aestronglyMeasurable, ENNReal.toReal_ofReal hP.le, shellNorm]
  rw [h2] at h1
  refine h1.trans (le_of_eq ?_)
  have h3 : ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * (1 / q - 1 / Q)))) *
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * 1 * (1 / q - 1 / Q))) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add zero_lt_two, mul_one,
      neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  calc (D : ℝ≥0∞) * shellNorm S g (Q / (Q - 1)) k x
      = D * shellNorm S g (Q / (Q - 1)) k x *
        (ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * (1 / q - 1 / Q)))) *
          ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * 1 * (1 / q - 1 / Q)))) := by rw [h3, mul_one]
    _ = _ := by
        rw [shellCoeff]
        ring

theorem measurable_shellCoeff (hg : Measurable g) (D : ℝ≥0) (q Q : ℝ) (k : ℤ) :
    Measurable (shellCoeff S g D q Q k) :=
  (measurable_shellNorm hg _ k).const_mul _

/-- The coefficients of a shell are bounded in `L^q` by the norm of the data on the shell. -/
theorem lintegral_shellCoeff_le (hn : 2 ≤ n)
    (hg : Measurable g) {B : ℝ} (hB : ∀ y, ‖g y‖ ≤ B) {q a : ℝ} (hqa : IsKnappPair n q a)
    {K : ℝ≥0} (hK : ∀ f : Space n → ℂ, MemLp f (ENNReal.ofReal a) (areaMeasure S) →
      eLpNorm (extension S f) (ENNReal.ofReal q) volume
        ≤ K * eLpNorm f (ENNReal.ofReal a) (areaMeasure S)) {Q : ℝ} (hQ : 2 < Q)
    (hQa : 1 / a < 1 - 1 / Q) (D : ℝ≥0) (k : ℤ) :
    ∫⁻ x, shellCoeff S g D q Q k x ^ q ≤
      ((D : ℝ≥0∞) * K) ^ q *
        ((∫⁻ r in dyadicShell k, radialDensity S g a r) ^ (1 / a)) ^ q := by
  have hq : 0 < q := by linarith [hqa.two_lt_coneUpper hn]
  have ha := hqa.pos hn
  have hP : 0 < Q / (Q - 1) := div_pos (by linarith) (by linarith)
  have hPinv : 1 / (Q / (Q - 1)) = 1 - 1 / Q := by
    have : Q - 1 ≠ 0 := by linarith
    field_simp
  have hPa : Q / (Q - 1) ≤ a := by
    refine ((one_div_lt_one_div ha hP).1 ?_).le
    rwa [hPinv]
  have h1 := lintegral_shellNorm_le hn hg hB hqa hK hP hPa k
  rw [hPinv] at h1
  set A : ℝ≥0∞ := D * ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * (1 / q - 1 / Q)))) with hA
  have hAtop : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have h3 : ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * (1 / q - 1 / Q)))) *
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (1 - 1 / Q - (1 - 1 / q)))) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add zero_lt_two,
      show -((k : ℝ) * (1 / q - 1 / Q)) + (k : ℝ) * (1 - 1 / Q - (1 - 1 / q)) = 0 by ring,
      Real.rpow_zero, ENNReal.ofReal_one]
  calc ∫⁻ x, shellCoeff S g D q Q k x ^ q
      = A ^ q * ∫⁻ x, shellNorm S g (Q / (Q - 1)) k x ^ q := by
        rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le hAtop)]
        refine lintegral_congr fun x => ?_
        rw [shellCoeff, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    _ ≤ A ^ q * (K * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (1 - 1 / Q - (1 - 1 / q)))) *
          (∫⁻ r in dyadicShell k, radialDensity S g a r) ^ (1 / a)) ^ q := mul_le_mul' le_rfl h1
    _ = ((D : ℝ≥0∞) * K * (ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) * (1 / q - 1 / Q)))) *
          ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (1 - 1 / Q - (1 - 1 / q))))) *
          (∫⁻ r in dyadicShell k, radialDensity S g a r) ^ (1 / a)) ^ q := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le, hA]
        congr 1
        ring
    _ = _ := by rw [h3, mul_one, ENNReal.mul_rpow_of_nonneg _ _ hq.le]

end Shells

/-- Strong bound for the extension integral of integrable functions on the cone. -/
theorem cone_apriori_of_patch {n : ℕ} (hn : 2 ≤ n) {S : Set (Space n)}
    (hfin : areaMeasure S univ < ⊤) {q a : ℝ} (hqa : IsKnappPair n q a)
    (h : ∃ C : ℝ≥0, ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal a) (areaMeasure S) →
      eLpNorm (extension S g) (ENNReal.ofReal q) volume
        ≤ C * eLpNorm g (ENNReal.ofReal a) (areaMeasure S)) :
    ∃ C : ℝ≥0, ∀ g : ℝ × Space n → ℂ, Measurable g → (∃ B : ℝ, ∀ y, ‖g y‖ ≤ B) →
      (∃ R : ℕ, ∀ y, g y ≠ 0 → y ∈ coneShell R) →
      eLpNorm (coneExtension S g) (ENNReal.ofReal q) volume
        ≤ C * eLpNorm g (ENNReal.ofReal a) (coneMeasure S) := by
  have : IsFiniteMeasure (areaMeasure S) := ⟨hfin⟩
  obtain ⟨K, hK⟩ := h
  have hq2 := hqa.two_lt_coneUpper hn
  have hq0 : 0 < q := by linarith
  have ha := hqa.pos hn
  obtain ⟨Q₀, hQ₀2, hQ₀q, hQ₀a⟩ := hqa.exists_lower hn
  have hQ₁2 : 2 < q + 1 := by linarith
  have hQ₁a : 1 / a < 1 - 1 / (q + 1) := by
    have h1 : 1 / (q + 1) < 1 / q := one_div_lt_one_div_of_lt hq0 (by linarith)
    linarith [hqa.inv_a_lt hn]
  obtain ⟨D₀, hD₀⟩ := hausdorff_young ℝ hQ₀2
  obtain ⟨D₁, hD₁⟩ := hausdorff_young ℝ hQ₁2
  have hu : 1 ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨C₀, hC₀⟩ := eLorentzNorm_le_of_pieces (ν := (volume : Measure ℝ)) (γ := 1)
    (by linarith) hQ₀q (lt_add_one q) one_ne_zero hu
  set M : ℝ≥0∞ := (C₀ : ℝ≥0∞) ^ q * (((D₀ : ℝ≥0∞) * K) ^ q + ((D₁ : ℝ≥0∞) * K) ^ q) with hM
  have hMtop : M ≠ ⊤ := by
    have h1 : ∀ c : ℝ≥0, (c : ℝ≥0∞) ^ q ≠ ⊤ := fun c =>
      ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.coe_ne_top
    refine ENNReal.mul_ne_top (h1 C₀) (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
    · exact_mod_cast h1 (D₀ * K)
    · exact_mod_cast h1 (D₁ * K)
  have hMq : M ^ (1 / q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hMtop
  refine ⟨(M ^ (1 / q)).toNNReal, fun g hg ⟨B, hB⟩ ⟨R, hR⟩ => ?_⟩
  rw [ENNReal.coe_toNNReal hMq]
  have hmeas := stronglyMeasurable_coneExtension (S := S) hg
  -- the bound in the time variable
  have hfiber : ∀ x, ∫⁻ t, ‖coneExtension S g (x, t)‖ₑ ^ q ≤ (C₀ : ℝ≥0∞) ^ q *
      ∑' k, (shellCoeff S g D₀ q Q₀ k x ^ q + shellCoeff S g D₁ q (q + 1) k x ^ q) := by
    intro x
    have hmx : AEStronglyMeasurable (fun t => coneExtension S g (x, t)) volume :=
      (hmeas.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    have h1 := hC₀ (fun k => shellExtension S g k x)
      (fun k => shellCoeff S g D₀ q Q₀ k x ⊔ shellCoeff S g D₁ q (q + 1) k x)
      (fun t => coneExtension S g (x, t))
      (fun k => (stronglyMeasurable_shellExtension hg k x).aestronglyMeasurable)
      (fun k => (eLpNorm_shellExtension_le hg hB hR hQ₀2 hD₀ k x).trans
        (by gcongr; exact le_sup_left))
      (fun k => (eLpNorm_shellExtension_le hg hB hR hQ₁2 hD₁ k x).trans
        (by gcongr; exact le_sup_right))
      (ae_of_all _ fun t => enorm_coneExtension_le_tsum hg hB hR x t)
    rw [eLorentzNorm_self hmx (by linarith), seqNorm, ite_eq_right ENNReal.ofReal_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top hmx,
      ENNReal.toReal_ofReal hq0.le] at h1
    have h2 := ENNReal.rpow_le_rpow h1 hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one, ENNReal.rpow_one] at h2
    refine h2.trans ?_
    gcongr with k
    rcases le_total (shellCoeff S g D₀ q Q₀ k x) (shellCoeff S g D₁ q (q + 1) k x) with h3 | h3
    · rw [sup_eq_right.2 h3]
      exact le_add_self
    · rw [sup_eq_left.2 h3]
      exact le_self_add
  -- integration in space
  have hmain : ∫⁻ z, ‖coneExtension S g z‖ₑ ^ q ≤
      M * (∫⁻ y, ‖g y‖ₑ ^ a ∂(coneMeasure S)) ^ (q / a) := by
    have hmc₀ := fun k => measurable_shellCoeff (S := S) hg D₀ q Q₀ k
    have hmc₁ := fun k => measurable_shellCoeff (S := S) hg D₁ q (q + 1) k
    set b : ℤ → ℝ≥0∞ := fun k => (∫⁻ r in dyadicShell k, radialDensity S g a r) ^ (1 / a) with hb
    calc ∫⁻ z, ‖coneExtension S g z‖ₑ ^ q
        = ∫⁻ x, ∫⁻ t, ‖coneExtension S g (x, t)‖ₑ ^ q := by
          rw [Measure.volume_eq_prod,
            lintegral_prod _ (hmeas.measurable.enorm.pow_const q).aemeasurable]
      _ ≤ ∫⁻ x, (C₀ : ℝ≥0∞) ^ q *
            ∑' k, (shellCoeff S g D₀ q Q₀ k x ^ q + shellCoeff S g D₁ q (q + 1) k x ^ q) :=
          lintegral_mono hfiber
      _ = (C₀ : ℝ≥0∞) ^ q * ∑' k, ((∫⁻ x, shellCoeff S g D₀ q Q₀ k x ^ q) +
            ∫⁻ x, shellCoeff S g D₁ q (q + 1) k x ^ q) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.coe_ne_top)]
          congr 1
          refine (lintegral_tsum fun k =>
            (((hmc₀ k).pow_const q).add ((hmc₁ k).pow_const q)).aemeasurable).trans ?_
          exact tsum_congr fun k => lintegral_add_left ((hmc₀ k).pow_const q) _
      _ ≤ (C₀ : ℝ≥0∞) ^ q * ∑' k, (((D₀ : ℝ≥0∞) * K) ^ q * b k ^ q +
            ((D₁ : ℝ≥0∞) * K) ^ q * b k ^ q) := by
          gcongr with k
          · exact lintegral_shellCoeff_le hn hg hB hqa hK hQ₀2 hQ₀a D₀ k
          · exact lintegral_shellCoeff_le hn hg hB hqa hK hQ₁2 hQ₁a D₁ k
      _ = M * ∑' k, b k ^ q := by
          simp_rw [← add_mul]
          rw [ENNReal.tsum_mul_left, hM, mul_assoc]
      _ ≤ M * (∑' k, b k ^ a) ^ (q / a) := by
          gcongr
          exact tsum_rpow_le_rpow_tsum b ha (hqa.lt_coneUpper hn).le
      _ = M * (∫⁻ y, ‖g y‖ₑ ^ a ∂(coneMeasure S)) ^ (q / a) := by
          rw [← tsum_lintegral_radialDensity hg a]
          congr 3
          ext k
          rw [hb]
          simp only
          rw [← ENNReal.rpow_mul, one_div_mul_cancel ha.ne', ENNReal.rpow_one]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
      hmeas.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using ha) ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal ha.le]
  refine (ENNReal.rpow_le_rpow hmain (by positivity : 0 ≤ 1 / q)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
  congr 2
  field_simp

end ReverseSquareKnapp
