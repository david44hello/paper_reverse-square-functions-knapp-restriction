-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Knapp.Basic

/-! # Plancherel's identity for the Fourier integral, and almost orthogonal convolutions -/

@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace MeasureTheory FourierTransform
  SchwartzMap Convolution

theorem continuous_fourier_of_integrable {d : ℕ} {f : Space d → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

/-- On `L¹ ∩ L²` the Fourier transform of `L²` is given by the Fourier integral. -/
theorem fourier_toLp_ae_eq {d : ℕ} {f : Space d → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ((𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure (Space d))) : Space d → ℂ) =ᵐ[volume] 𝓕 f := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact (continuous_fourier_of_integrable h1).locallyIntegrable
  intro g hg hgc
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  set G : 𝓢(Space d, ℂ) := hg₁.toSchwartzMap hg₂ with hG
  have hGg : ∀ x, G x = (g x : ℂ) := fun x => rfl
  calc ∫ x, g x • (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure (Space d))) x
      = ∫ x, G x • (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure (Space d))) x := by
        simp [hGg]
    _ = Lp.toTemperedDistribution (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure (Space d))) G := by
        rw [Lp.toTemperedDistribution_apply]
    _ = Lp.toTemperedDistribution (h2.toLp f) (𝓕 G) := by
        rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply]
    _ = ∫ x, (𝓕 G) x • (h2.toLp f) x := by
        rw [Lp.toTemperedDistribution_apply]
    _ = ∫ x, (𝓕 G) x • f x := by
        apply integral_congr_ae
        filter_upwards [h2.coeFn_toLp] with x hx
        rw [hx]
    _ = ∫ x, G x • 𝓕 f x := by
        rw [SchwartzMap.fourier_coe]
        simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Space d))
          Real.continuous_fourierChar continuous_inner G.integrable h1
    _ = ∫ x, g x • 𝓕 f x := by simp [hGg]

/-- Plancherel's identity for the Fourier integral. -/
theorem eLpNorm_fourier_eq {d : ℕ} {f : Space d → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  rw [← eLpNorm_congr_ae (fourier_toLp_ae_eq h1 h2), ← eLpNorm_congr_ae h2.coeFn_toLp,
    ← Lp.enorm_def, ← Lp.enorm_def]
  have h := Lp.norm_fourier_eq (h2.toLp f)
  rw [← ofReal_norm, ← ofReal_norm, h]

theorem lintegral_enorm_sq_fourier_eq {d : ℕ} {f : Space d → ℂ} (h1 : Integrable f)
    (h2 : MemLp f 2) : ∫⁻ x, ‖𝓕 f x‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have h := eLpNorm_fourier_eq h1 h2
  have h' : eLpNorm (𝓕 f) 2 volume ^ 2 = eLpNorm f 2 volume ^ 2 := by rw [h]
  have key : ∀ u : Space d → ℂ, AEStronglyMeasurable u volume →
      eLpNorm u 2 volume ^ 2 = ∫⁻ x, ‖u x‖ₑ ^ 2 := by
    intro u hu
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hu,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rwa [key _ (continuous_fourier_of_integrable h1).aestronglyMeasurable, key _ h1.1] at h'

/-- A finite sum with at most `K` nonzero terms. -/
theorem enorm_sum_sq_le {ι : Type*} [Fintype ι] (a : ι → ℂ) (K : ℕ)
    (hK : Nat.card {i | a i ≠ 0} ≤ K) :
    ‖∑ i, a i‖ₑ ^ 2 ≤ K * ∑ i, ‖a i‖ₑ ^ 2 := by
  classical
  have hsum : ∑ i, a i = ∑ i ∈ Finset.univ.filter (fun i => a i ≠ 0), a i :=
    (Finset.sum_filter_ne_zero _).symm
  have hcard : (Finset.univ.filter (fun i => a i ≠ 0)).card ≤ K := by
    have : Nat.card {i | a i ≠ 0} = (Finset.univ.filter (fun i => a i ≠ 0)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    omega
  have hreal : ‖∑ i, a i‖ ^ 2 ≤ K * ∑ i, ‖a i‖ ^ 2 := by
    rw [hsum]
    calc ‖∑ i ∈ Finset.univ.filter (fun i => a i ≠ 0), a i‖ ^ 2
        ≤ (∑ i ∈ Finset.univ.filter (fun i => a i ≠ 0), ‖a i‖) ^ 2 := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ (Finset.univ.filter (fun i => a i ≠ 0)).card *
            ∑ i ∈ Finset.univ.filter (fun i => a i ≠ 0), ‖a i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ K * ∑ i, ‖a i‖ ^ 2 := by
          gcongr
          exact Finset.filter_subset _ _
  have h := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)] at h
  simpa [ENNReal.ofReal_pow, ofReal_norm] using h

/-- Convolutions with kernels whose Fourier transforms overlap at most `K` times are almost
orthogonal. -/
theorem lintegral_sum_convolution_sq_le {d : ℕ} {ι : Type*} [Fintype ι] (k F : ι → Space d → ℂ)
    (M : ℝ≥0) (K : ℕ) (hk : ∀ i, Integrable (k i)) (hM : ∀ i, ∫⁻ x, ‖k i x‖ₑ ≤ M)
    (hK : ∀ ζ, Nat.card {i | 𝓕 (k i) ζ ≠ 0} ≤ K) (hF : ∀ i, Integrable (F i))
    (hb : ∀ i, ∃ B : ℝ, ∀ x, ‖F i x‖ ≤ B) :
    ∫⁻ x, ‖∑ i, ∫ y, k i y * F i (x - y)‖ₑ ^ 2 ≤ K * M ^ 2 * ∑ i, ∫⁻ x, ‖F i x‖ₑ ^ 2 := by
  classical
  have h2 : ∀ u : Space d → ℂ, Integrable u → (∃ B : ℝ, ∀ x, ‖u x‖ ≤ B) → MemLp u 2 := by
    rintro u hu ⟨B, hB⟩
    rw [memLp_two_iff_integrable_sq_norm hu.1]
    refine (hu.norm.const_mul B).mono' (hu.1.norm.pow 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity), sq]
    exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
  set c : ι → Space d → ℂ := fun i => k i ⋆[ContinuousLinearMap.mul ℂ ℂ] F i with hc
  have hci : ∀ i, Integrable (c i) := fun i => (hk i).integrable_convolution _ (hF i)
  have hcb : ∀ i, ∃ B : ℝ, ∀ x, ‖c i x‖ ≤ B := by
    intro i
    obtain ⟨B, hB⟩ := hb i
    refine ⟨∫ y, ‖k i y‖ * B, fun x => ?_⟩
    apply norm_integral_le_of_norm_le ((hk i).norm.mul_const B)
    filter_upwards with y
    simp only [ContinuousLinearMap.mul_apply', norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  have hcF : ∀ i ζ, 𝓕 (c i) ζ = 𝓕 (k i) ζ * 𝓕 (F i) ζ := fun i ζ =>
    Real.fourier_mul_convolution_eq (hk i) (hF i) ζ
  have hS1 : Integrable (fun x => ∑ i, c i x) := integrable_finsetSum _ fun i _ => hci i
  have hS2 : MemLp (fun x => ∑ i, c i x) 2 :=
    memLp_finsetSum _ fun i _ => h2 _ (hci i) (hcb i)
  have hSF : ∀ ζ, 𝓕 (fun x => ∑ i, c i x) ζ = ∑ i, 𝓕 (k i) ζ * 𝓕 (F i) ζ := by
    intro ζ
    simp_rw [← hcF, Real.fourier_eq, Finset.smul_sum]
    rw [integral_finsetSum]
    intro i _
    exact (Real.fourierIntegral_convergent_iff ζ).2 (hci i)
  have hkM : ∀ i ζ, ‖𝓕 (k i) ζ‖ₑ ≤ M := by
    intro i ζ
    rw [Real.fourier_eq]
    refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono fun x => ?_).trans (hM i))
    simp [Circle.smul_def, enorm_mul]
  calc ∫⁻ x, ‖∑ i, ∫ y, k i y * F i (x - y)‖ₑ ^ 2
      = ∫⁻ x, ‖∑ i, c i x‖ₑ ^ 2 := rfl
    _ = ∫⁻ ζ, ‖𝓕 (fun x => ∑ i, c i x) ζ‖ₑ ^ 2 := (lintegral_enorm_sq_fourier_eq hS1 hS2).symm
    _ ≤ ∫⁻ ζ, K * M ^ 2 * ∑ i, ‖𝓕 (F i) ζ‖ₑ ^ 2 := by
        apply lintegral_mono
        intro ζ
        simp only [hSF]
        refine (enorm_sum_sq_le _ K ?_).trans ?_
        · refine (Nat.card_mono (Set.toFinite _) ?_).trans (hK ζ)
          intro i hi
          exact left_ne_zero_of_mul hi
        · rw [mul_assoc, Finset.mul_sum (s := Finset.univ) (a := (M : ℝ≥0∞) ^ 2)]
          gcongr with i
          rw [enorm_mul, mul_pow]
          gcongr
          exact hkM i ζ
    _ = K * M ^ 2 * ∑ i, ∫⁻ x, ‖F i x‖ₑ ^ 2 := by
        have hm : ∀ i, Measurable fun ζ => ‖𝓕 (F i) ζ‖ₑ ^ 2 := fun i =>
          ((continuous_fourier_of_integrable (hF i)).measurable.enorm).pow_const 2
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hm i),
          lintegral_finsetSum _ fun i _ => hm i]
        congr 1
        exact Finset.sum_congr rfl fun i _ =>
          lintegral_enorm_sq_fourier_eq (hF i) (h2 _ (hF i) (hb i))

end ReverseSquareKnapp
