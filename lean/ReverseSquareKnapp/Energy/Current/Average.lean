-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Current.Modes
public import ReverseSquareKnapp.Energy.Averaging

/-! # The averaged current as a finite sum with constant coefficients -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

namespace CurrentAux

/-- The angle of the phase that a translation and a modulation give to a coefficient. -/
noncomputable def twistAngle (q : Space (d + 1) × Space d) (ξ : Space (d + 1)) : ℝ :=
  ⟪q.2, slope ξ⟫ - ⟪q.1, ξ⟫

/-- The phase that a translation and a modulation give to a coefficient. -/
noncomputable def twistPhase (q : Space (d + 1) × Space d) (ξ : Space (d + 1)) : ℂ :=
  cexp (I * (twistAngle q ξ : ℝ))

lemma norm_twistPhase (q : Space (d + 1) × Space d) (ξ : Space (d + 1)) : ‖twistPhase q ξ‖ = 1 := by
  rw [twistPhase, mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma twist_eq (q : Space (d + 1) × Space d) (a : Space (d + 1) → ℂ) (ξ : Space (d + 1)) :
    twist q a ξ = a ξ * twistPhase q ξ := rfl

lemma modeB_twist (f : Space d → ℝ) (q : Space (d + 1) × Space d) (a : Space (d + 1) → ℂ)
    (x : Slot (d + 2)) (ξ : Space (d + 1)) :
    modeB f (twist q a) x ξ = twist q (modeB f a x) ξ := by
  rw [twist_eq, modeB, modeB, twist_eq]
  ring

/-- The real and the imaginary part of the phase. -/
noncomputable def phasePart (q : Space (d + 1) × Space d) (p : Space (d + 1) × Fin 2) : ℝ :=
  if p.2 = 0 then (twistPhase q p.1).re else (twistPhase q p.1).im

lemma continuous_twistPhase (ξ : Space (d + 1)) :
    Continuous fun q : Space (d + 1) × Space d => twistPhase q ξ := by
  unfold twistPhase twistAngle
  fun_prop

lemma continuous_phasePart (p : Space (d + 1) × Fin 2) :
    Continuous fun q : Space (d + 1) × Space d => phasePart q p := by
  unfold phasePart
  split_ifs
  · exact Complex.continuous_re.comp (continuous_twistPhase p.1)
  · exact Complex.continuous_im.comp (continuous_twistPhase p.1)

lemma abs_phasePart_le (q : Space (d + 1) × Space d) (p : Space (d + 1) × Fin 2) :
    |phasePart q p| ≤ 1 := by
  rw [← norm_twistPhase q p.1, phasePart]
  split_ifs
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

/-- The column of one mode, multiplied by `1` or by `i`. -/
noncomputable def modeCol (f : Space d → ℝ) (L : CSpace d → ℂ) (a : Space (d + 1) → ℂ)
    (p : Space (d + 1) × Fin 2) (x : Slot (d + 2)) (μ : Fin (d + 2)) : ℍ[ℝ] :=
  embK (liftCol f L (slope p.1) x μ) *
    iotaE (unitOf x) (star ((if p.2 = 0 then 1 else I) * modeB f a x p.1))

/-- The indices of the modes with their real and imaginary parts. -/
def modeIdx (Λ : Finset (Space (d + 1))) : Finset (Space (d + 1) × Fin 2) := Λ ×ˢ Finset.univ

lemma waveCol_twist (f : Space d → ℝ) (L : CSpace d → ℂ) (Λ : Finset (Space (d + 1)))
    (q : Space (d + 1) × Space d) (a : Space (d + 1) → ℂ) (x : Slot (d + 2)) (μ : Fin (d + 2)) :
    waveCol f L Λ (twist q a) x μ = ∑ p ∈ modeIdx Λ, phasePart q p • modeCol f L a p x μ := by
  rw [modeIdx, Finset.sum_product, waveCol]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Fin.sum_univ_two, modeB_twist, twist_eq]
  have h : star (modeB f a x ξ * twistPhase q ξ) =
      ((twistPhase q ξ).re : ℂ) * star (1 * modeB f a x ξ) +
        ((twistPhase q ξ).im : ℂ) * star (I * modeB f a x ξ) := by
    apply Complex.ext <;> simp <;> ring
  rw [h, iotaE_add_right, iotaE_smul_right, iotaE_smul_right, mul_add, mul_smul_comm, mul_smul_comm]
  simp [phasePart, modeCol]

/-- The product of two columns. -/
noncomputable def pairMat (f : Space d → ℝ) (L : CSpace d → ℂ) (a : Space (d + 1) → ℂ)
    (p : (Space (d + 1) × Fin 2) × (Space (d + 1) × Fin 2)) (x : Slot (d + 2)) : QMat (d + 2) :=
  vecMulVec (modeCol f L a p.1 x) (star (modeCol f L a p.2 x))

lemma waveMat_twist (f : Space d → ℝ) (L : CSpace d → ℂ) (Λ : Finset (Space (d + 1)))
    (q : Space (d + 1) × Space d) (a : Space (d + 1) → ℂ) (x : Slot (d + 2)) :
    waveMat f L Λ (twist q a) x = ∑ p ∈ modeIdx Λ ×ˢ modeIdx Λ,
      (phasePart q p.1 * phasePart q p.2) • pairMat f L a p x := by
  ext1 μ ν
  rw [Matrix.sum_apply, Finset.sum_product, waveMat, qOuter, vecMulVec_apply, Pi.star_apply,
    waveCol_twist, waveCol_twist, star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
  rw [Matrix.smul_apply, pairMat, vecMulVec_apply, Pi.star_apply, Quaternion.star_smul,
    smul_mul_smul_comm]

/-- The indices of the finite sum: a coefficient function and a pair of modes. -/
abbrev AvgIdx (d M : ℕ) : Type :=
  Fin M × ((Space (d + 1) × Fin 2) × (Space (d + 1) × Fin 2))

/-- The finite set of indices. -/
def avgIdx (M : ℕ) (Λ : Finset (Space (d + 1))) : Finset (AvgIdx d M) :=
  Finset.univ ×ˢ (modeIdx Λ ×ˢ modeIdx Λ)

/-- The coefficients, as functions of the averaging variables. -/
noncomputable def avgCoef {M : ℕ} (i : AvgIdx d M) (q : Space (d + 1) × Space d) : ℝ :=
  phasePart q i.2.1 * phasePart q i.2.2

/-- The matrix fields of the finite sum. -/
noncomputable def avgPair (S : Setup d) (i : AvgIdx d S.M) (x : Slot (d + 2)) : QMat (d + 2) :=
  pairMat S.f S.L (S.c i.1) i.2 x

lemma sum_waveMat_twist (S : Setup d) (q : Space (d + 1) × Space d) (x : Slot (d + 2)) :
    ∑ j, waveMat S.f S.L S.Λ (twist q (S.c j)) x =
      ∑ i ∈ avgIdx S.M S.Λ, avgCoef i q • avgPair S i x := by
  rw [avgIdx, Finset.sum_product]
  exact Finset.sum_congr rfl fun j _ => waveMat_twist _ _ _ _ _ _

lemma isFiniteMeasure_avgMeasure_current (hd : 1 ≤ d) {ρ h : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4)
    (hh : 0 < h) (hh1 : h < 1) : IsFiniteMeasure (avgMeasure d h ρ) := by
  obtain ⟨C, hC⟩ := exists_avgMeasure_le hd hρ hρ'
  exact ⟨(hC h hh hh1).1.trans_lt ENNReal.coe_lt_top⟩

lemma integrable_avgCoef {M : ℕ} (i : AvgIdx d M) (ν : Measure (Space (d + 1) × Space d))
    [IsFiniteMeasure ν] : Integrable (avgCoef i) ν := by
  refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun q => ?_)
  · exact ((continuous_phasePart _).mul (continuous_phasePart _)).aestronglyMeasurable
  · rw [avgCoef, norm_mul]
    have h1 := abs_phasePart_le q i.2.1
    have h2 := abs_phasePart_le q i.2.2
    rw [← Real.norm_eq_abs] at h1 h2
    nlinarith [norm_nonneg (phasePart q i.2.1), norm_nonneg (phasePart q i.2.2)]

/-- The mean of a coefficient. -/
noncomputable def avgWeight (S : Setup d) (i : AvgIdx d S.M) : ℝ :=
  ∫ q, avgCoef i q ∂(avgMeasure d S.h S.ρ)

/-- The averaged expression of a linear functional of the current. -/
lemma integral_sum_avgCoef (S : Setup d) [IsFiniteMeasure (avgMeasure d S.h S.ρ)] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (e : AvgIdx d S.M → E) :
    ∫ q, ∑ i ∈ avgIdx S.M S.Λ, avgCoef i q • e i ∂(avgMeasure d S.h S.ρ) =
      ∑ i ∈ avgIdx S.M S.Λ, avgWeight S i • e i := by
  rw [integral_finsetSum _ fun i _ => (integrable_avgCoef i _).smul_const (e i)]
  exact Finset.sum_congr rfl fun i _ => integral_smul_const _ _

lemma avgMat_eq (S : Setup d) [IsFiniteMeasure (avgMeasure d S.h S.ρ)] (x : Slot (d + 2)) :
    S.avgMat x = ∑ i ∈ avgIdx S.M S.Λ, avgWeight S i • avgPair S i x := by
  ext1 μ ν
  rw [Matrix.sum_apply]
  refine Eq.trans ?_ (integral_sum_avgCoef S fun i => avgPair S i x μ ν)
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  have h := congrFun (congrFun (sum_waveMat_twist S q x) μ) ν
  rw [Matrix.sum_apply, Matrix.sum_apply] at h
  exact h

/-- Linear functionals pass through the average. -/
lemma map_avgMat (S : Setup d) [IsFiniteMeasure (avgMeasure d S.h S.ρ)] (x : Slot (d + 2))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : QMat (d + 2) →ₗ[ℝ] E) :
    T (S.avgMat x) = ∫ q, ∑ j, T (waveMat S.f S.L S.Λ (twist q (S.c j)) x)
      ∂(avgMeasure d S.h S.ρ) := by
  rw [avgMat_eq, map_sum]
  simp only [map_smul]
  rw [← integral_sum_avgCoef S fun i => T (avgPair S i x)]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  have h := congrArg T (sum_waveMat_twist S q x)
  rw [map_sum, map_sum] at h
  simp only [map_smul] at h
  exact h.symm

end CurrentAux

end ReverseSquareKnapp
