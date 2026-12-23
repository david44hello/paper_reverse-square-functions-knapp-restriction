-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Square.Intermediate.Marcinkiewicz
public import ReverseSquareKnapp.Square.Intermediate.Symbols
public import ReverseSquareKnapp.Square.Intermediate.Truncation
public import ReverseSquareKnapp.Square.Intermediate.Wave

/-!
# The projected free wave operator

`(g j) ↦ ∑ j, U(t) (k j ⋆ g j)` on all finite Schwartz families, its bounds at the exponents `2` and
`2n/(n-1)`, and its interpolation at one scale.
-/

@[expose] public section

namespace ReverseSquareKnapp.Intermediate

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap

/-- The space-time measure of the free wave estimates. -/
noncomputable abbrev slabMeasure (n : ℕ) : Measure (Space n × ℝ) :=
  (volume : Measure (Space n)).prod (volume.restrict (Icc (-1) 1))

/-- The sum of the free waves of a family. -/
noncomputable def waveSum {n m : ℕ} (φ : Space n → ℝ) (g : Fin m → 𝓢(Space n, ℂ))
    (z : Space n × ℝ) : ℂ :=
  ∑ j, freeWave φ z.2 (g j) z.1

/-! ### Norms and integrals -/

lemma eLpNorm_squareFunction {n m : ℕ} (f : Fin m → 𝓢(Space n, ℂ)) {p : ℝ} (hp : 0 < p) :
    eLpNorm (squareFunction fun j => ⇑(f j)) (ENNReal.ofReal p) volume =
      (∫⁻ x, sumSq f x ^ (p / 2)) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top
    (continuous_squareFunction f).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [sumSq_rpow_eq f x hp.le, Real.enorm_eq_ofReal (squareFunction_nonneg f x),
    ENNReal.ofReal_rpow_of_nonneg (squareFunction_nonneg f x) hp.le]

/-- A norm estimate with the square function on the right, as an estimate for integrals. The left
side is measurable because its norm is finite. -/
lemma lintegral_le_of_eLpNorm_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {n m : ℕ}
    {F : X → ℂ} {f : Fin m → 𝓢(Space n, ℂ)} {p : ℝ} (hp : 2 ≤ p) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hF : eLpNorm F (ENNReal.ofReal p) μ ≤
      A * eLpNorm (squareFunction fun j => ⇑(f j)) (ENNReal.ofReal p) volume) :
    AEStronglyMeasurable F μ ∧
      ∫⁻ x, ‖F x‖ₑ ^ p ∂μ ≤ A ^ p * ∫⁻ x, sumSq f x ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  rw [eLpNorm_squareFunction f hp0] at hF
  have hfin : ∫⁻ x, sumSq f x ^ (p / 2) ≠ ⊤ := lintegral_sumSq_rpow_ne_top f (by linarith)
  have hmeas : AEStronglyMeasurable F μ := by
    by_contra hcon
    rw [eLpNorm_of_not_aestronglyMeasurable hcon, top_le_iff] at hF
    exact ENNReal.mul_ne_top hA (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin) hF
  refine ⟨hmeas, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hp0.le] at hF
  have h := ENNReal.rpow_le_rpow hF hp0.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.rpow_one] at h

/-! ### The projections -/

lemma spatialCap_subset_cone {n : ℕ} {φ : Space n → ℝ} {Ω K : Set (Space n)}
    (hφ : IsHomogeneousPhase φ Ω) (hK : K ⊆ Ω) {h c₁ C₁ ϱ : ℝ} {θ : Space n} (hh : 0 < h)
    (hc₁ : 0 < c₁) : spatialCap K h c₁ C₁ ϱ θ ⊆ Ω := by
  intro ξ hξ
  have hpos : 0 < ‖ξ‖ := pos_of_mul_pos_right (hc₁.trans_le hξ.1) hh.le
  have := hφ.cone ‖ξ‖ hpos _ (hK hξ.2.2.1)
  rwa [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at this

lemma fourierSupportedIn_convOp {n : ℕ} {k : 𝓢(Space n, ℂ)} {P : Set (Space n)}
    (hk : ∀ ζ, 𝓕 k ζ ≠ 0 → (2 * Real.pi) • ζ ∈ P) (g : 𝓢(Space n, ℂ)) :
    FourierSupportedIn (convOp k g) P := by
  intro ξ hξ
  have h : 𝓕 (convOp k g) ((2 * Real.pi)⁻¹ • ξ) ≠ 0 := hξ
  rw [fourier_convOp] at h
  have := hk _ (left_ne_zero_of_mul h)
  rwa [smul_smul, mul_inv_cancel₀ (by positivity), one_smul] at this

lemma convOp_eq_self {n : ℕ} {k f : 𝓢(Space n, ℂ)} {P : Set (Space n)}
    (hk : ∀ ζ, (2 * Real.pi) • ζ ∈ P → 𝓕 k ζ = 1) (hf : FourierSupportedIn f P) :
    convOp k f = f := by
  have h : 𝓕 (convOp k f) = 𝓕 f := by
    ext ζ
    rw [fourier_convOp]
    by_cases hζ : (2 * Real.pi) • ζ ∈ P
    · rw [hk ζ hζ, one_mul]
    · have : 𝓕 f ζ = 0 := fourier_eq_zero_of_notMem hf hζ
      rw [this, mul_zero]
  have := congrArg (fun F : 𝓢(Space n, ℂ) => 𝓕⁻ F) h
  simpa using this

/-! ### Interpolation at one scale -/

lemma lintegral_waveSum_le {n m : ℕ} {φ : Space n → ℝ} {Ω : Set (Space n)}
    (hφ : IsHomogeneousPhase φ Ω) {k f : Fin m → 𝓢(Space n, ℂ)}
    (hkΩ : ∀ j g, FourierSupportedIn (convOp (k j) g) Ω) (hkf : ∀ j, convOp (k j) (f j) = f j)
    {p r : ℝ} (hr : 2 < r) (hrp : r < p) {Ka Kb : ℝ≥0∞} (hKa : Ka ≠ ⊤) (hKb : Kb ≠ ⊤)
    (ha : ∀ g : Fin m → 𝓢(Space n, ℂ),
      AEStronglyMeasurable (waveSum φ fun j => convOp (k j) (g j)) (slabMeasure n) ∧
      ∫⁻ z, ‖waveSum φ (fun j => convOp (k j) (g j)) z‖ₑ ^ (2 : ℝ) ∂(slabMeasure n) ≤
        Ka * ∫⁻ x, sumSq g x ^ ((2 : ℝ) / 2))
    (hb : ∀ g : Fin m → 𝓢(Space n, ℂ),
      ∫⁻ z, ‖waveSum φ (fun j => convOp (k j) (g j)) z‖ₑ ^ p ∂(slabMeasure n) ≤
        Kb * ∫⁻ x, sumSq g x ^ (p / 2)) :
    AEStronglyMeasurable (waveSum φ f) (slabMeasure n) ∧
      ∫⁻ z, ‖waveSum φ f z‖ₑ ^ r ∂(slabMeasure n) ≤
        ENNReal.ofReal (interpConst 2 p r) * (Ka + Kb) * ∫⁻ x, sumSq f x ^ (r / 2) := by
  have hr0 : 0 < r := by linarith
  have hp0 : 0 < p := by linarith
  have hfe : (fun j => convOp (k j) (f j)) = f := funext hkf
  have hmeas : AEStronglyMeasurable (waveSum φ f) (slabMeasure n) := by
    have := (ha f).1
    rwa [hfe] at this
  refine ⟨hmeas, ?_⟩
  have hS : ∀ {a : ℝ}, 0 < a → ∀ (x : Space n) (P : Prop) [Decidable P],
      (if P then sumSq f x else 0) ^ (a / 2) =
        if P then ENNReal.ofReal (squareFunction (fun j => ⇑(f j)) x ^ a) else 0 := by
    intro a ha x P _
    split_ifs
    · exact sumSq_rpow_eq f x ha.le
    · exact ENNReal.zero_rpow_of_pos (by positivity)
  have hmain := lintegral_rpow_le_of_truncation (μ := slabMeasure n)
    (ν := (volume : Measure (Space n))) two_pos hr hrp hmeas
    (continuous_squareFunction f).measurable (squareFunction_nonneg f) hKa hKb fun t ht => ?_
  · refine hmain.trans (le_of_eq ?_)
    congr 1
    exact lintegral_congr fun x => (sumSq_rpow_eq f x hr0.le).symm
  · refine ⟨waveSum φ fun j => convOp (k j) (highPart f ht j),
      waveSum φ fun j => convOp (k j) (f j - highPart f ht j), fun z => ?_, (ha _).1, (ha _).1,
      (ha _).2.trans ?_, (hb _).trans ?_⟩
    · simp only [waveSum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← freeWave_add hφ _ (hkΩ j _) (hkΩ j _), ← map_add, add_sub_cancel, hkf j]
    · gcongr with x
      rw [← hS two_pos]
      exact ENNReal.rpow_le_rpow (sumSq_highPart_le f ht x) (by norm_num)
    · gcongr with x
      rw [← hS hp0]
      exact ENNReal.rpow_le_rpow (sumSq_lowPart_le f ht x) (by positivity)

/-- The logarithm of the maximal bound is absorbed by any power loss. -/
lemma log_two_div_le {h δ γ : ℝ} (hh : 0 < h) (hδ : √h ≤ δ) (hγ : 0 < γ) :
    Real.log (2 / δ) ≤ 2 ^ (2 * γ) / (2 * γ) * h ^ (-γ) := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hδ0 : 0 < δ := hs.trans_le hδ
  calc Real.log (2 / δ) ≤ Real.log (2 / √h) := by
        refine Real.log_le_log (by positivity) ?_
        gcongr
    _ ≤ (2 / √h) ^ (2 * γ) / (2 * γ) := Real.log_le_rpow_div (by positivity) (by positivity)
    _ = _ := by
        rw [Real.div_rpow zero_le_two hs.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le,
          Real.rpow_neg hh.le]
        have : 1 / 2 * (2 * γ) = γ := by ring
        rw [this]
        field_simp

end ReverseSquareKnapp.Intermediate
