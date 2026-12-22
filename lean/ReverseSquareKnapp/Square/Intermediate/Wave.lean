-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.Basic

/-! # Free waves are additive on data with Fourier support in the domain of the phase -/

@[expose] public section

namespace ReverseSquareKnapp.Intermediate

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap

lemma fourierSupportedIn_mono {n : ℕ} {f : Space n → ℂ} {P Q : Set (Space n)}
    (h : FourierSupportedIn f P) (hPQ : P ⊆ Q) : FourierSupportedIn f Q :=
  fun ξ hξ => hPQ (h ξ hξ)

lemma fourier_eq_zero_of_notMem {n : ℕ} {f : Space n → ℂ} {P : Set (Space n)}
    (h : FourierSupportedIn f P) {ζ : Space n} (hζ : (2 * Real.pi) • ζ ∉ P) : 𝓕 f ζ = 0 := by
  by_contra hne
  refine hζ (h _ ?_)
  rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

lemma integrable_freeWave {n : ℕ} {φ : Space n → ℝ} {Ω : Set (Space n)}
    (hφ : IsHomogeneousPhase φ Ω) (t : ℝ) {f : 𝓢(Space n, ℂ)} (hf : FourierSupportedIn f Ω) :
    Integrable (fun ζ : Space n =>
      cexp (-(I * (t * φ ((2 * Real.pi) • ζ) : ℝ))) * 𝓕 (f : Space n → ℂ) ζ) := by
  have hF : Integrable (𝓕 (f : Space n → ℂ)) := (𝓕 f).integrable
  have hFc : Continuous (𝓕 (f : Space n → ℂ)) := (𝓕 f).continuous
  set U : Set (Space n) := (fun ζ : Space n => (2 * Real.pi) • ζ) ⁻¹' Ω with hU
  have hUo : IsOpen U := hφ.isOpen.preimage (continuous_const_smul _)
  have hcont : ContinuousOn (fun ζ : Space n =>
      cexp (-(I * (t * φ ((2 * Real.pi) • ζ) : ℝ))) * 𝓕 (f : Space n → ℂ) ζ) U := by
    refine ContinuousOn.mul ?_ hFc.continuousOn
    refine Complex.continuous_exp.comp_continuousOn (ContinuousOn.neg ?_)
    refine continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
    exact continuousOn_const.mul (hφ.smooth.continuousOn.comp
      (continuous_const_smul _).continuousOn fun _ h => h)
  have hmeas : AEStronglyMeasurable (fun ζ : Space n =>
      cexp (-(I * (t * φ ((2 * Real.pi) • ζ) : ℝ))) * 𝓕 (f : Space n → ℂ) ζ) volume := by
    have h1 := (hcont.aestronglyMeasurable (μ := volume) hUo.measurableSet)
    rw [← aestronglyMeasurable_indicator_iff hUo.measurableSet] at h1
    refine h1.congr (ae_of_all _ fun ζ => ?_)
    by_cases hζ : ζ ∈ U
    · simp [hζ]
    · simp [hζ, fourier_eq_zero_of_notMem hf hζ]
  refine hF.mono hmeas (ae_of_all _ fun ζ => ?_)
  rw [norm_mul, ← mul_neg, ← ofReal_neg, mul_comm I, norm_exp_ofReal_mul_I, one_mul]

lemma freeWave_add {n : ℕ} {φ : Space n → ℝ} {Ω : Set (Space n)} (hφ : IsHomogeneousPhase φ Ω)
    (t : ℝ) {f g : 𝓢(Space n, ℂ)} (hf : FourierSupportedIn f Ω) (hg : FourierSupportedIn g Ω)
    (x : Space n) :
    freeWave φ t (f + g : 𝓢(Space n, ℂ)) x = freeWave φ t f x + freeWave φ t g x := by
  have hadd : ∀ ζ, 𝓕 ((f + g : 𝓢(Space n, ℂ)) : Space n → ℂ) ζ =
      𝓕 (f : Space n → ℂ) ζ + 𝓕 (g : Space n → ℂ) ζ := fun ζ => by
    have h : 𝓕 (f + g) = 𝓕 f + 𝓕 g := FourierTransform.fourier_add f g
    exact congrArg (fun F : 𝓢(Space n, ℂ) => F ζ) h
  have hc : ∀ {u : 𝓢(Space n, ℂ)}, FourierSupportedIn u Ω → Integrable (fun ζ : Space n =>
      𝐞 ⟪ζ, x⟫ • (cexp (-(I * (t * φ ((2 * Real.pi) • ζ) : ℝ))) * 𝓕 (u : Space n → ℂ) ζ)) := by
    intro u hu
    have := (Real.fourierIntegral_convergent_iff (-x)).2 (integrable_freeWave hφ t hu)
    simpa using this
  simp only [freeWave, Real.fourierInv_eq, hadd, mul_add, smul_add]
  exact integral_add (hc hf) (hc hg)

end ReverseSquareKnapp.Intermediate
