-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Bounds
public import ReverseSquareKnapp.Energy.DefectTwo

/-! # The divergences as complex double sums over the modes -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

namespace RelErrorAux

open CurrentAux BoundsAux

/-- The double sum `∑ ∑ K(ξ, ξ') conj(b_ξ) b_ξ'`. -/
noncomputable def pairSum (Λ : Finset (Space (d + 1))) (K : Space (d + 1) → Space (d + 1) → ℝ)
    (b : Space (d + 1) → ℂ) : ℂ :=
  ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, (K ξ ξ' : ℂ) * (star (b ξ) * b ξ')

lemma re_pairSum (Λ : Finset (Space (d + 1))) (K : Space (d + 1) → Space (d + 1) → ℝ)
    (b : Space (d + 1) → ℂ) :
    (pairSum Λ K b).re = ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, K ξ ξ' * (star (b ξ) * b ξ').re := by
  simp only [pairSum, Complex.re_sum, Complex.re_ofReal_mul]

lemma im_pairSum (Λ : Finset (Space (d + 1))) (K : Space (d + 1) → Space (d + 1) → ℝ)
    (b : Space (d + 1) → ℂ) :
    (pairSum Λ K b).im = ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ, K ξ ξ' * (star (b ξ) * b ξ').im := by
  simp only [pairSum, Complex.im_sum, Complex.im_ofReal_mul]

lemma re_unit_zero {e : ℂ} (he : e.re ^ 2 + e.im ^ 2 = 1) (g w : ℂ) :
    (embK g * iotaE e I * iotaE e w * slotUnit 0).re = -(g.re * w.im) := by
  simp [embK, iotaE, slotUnit, qUnit]
  linear_combination (-(g.re * w.im)) * he

lemma re_unit_one (e g w : ℂ) :
    (embK g * iotaE e I * iotaE e w * slotUnit 1).re =
      -(e.re * (g.re * w.re) - e.im * (g.im * w.re)) := by
  simp [embK, iotaE, slotUnit, qUnit]
  ring

lemma re_unit_two (e g w : ℂ) :
    (embK g * iotaE e I * iotaE e w * slotUnit 2).re =
      -(e.im * (g.re * w.re) + e.re * (g.im * w.re)) := by
  simp [embK, iotaE, slotUnit, qUnit]
  ring

lemma unitOf_sq_relError {x : Slot (d + 2)} (hx : tauOf x ≠ 0) :
    (unitOf x).re ^ 2 + (unitOf x).im ^ 2 = 1 := by
  have h := Complex.sq_norm (unitOf x)
  rw [norm_unitOf hx, Complex.normSq_apply] at h
  linarith

section

variable {P : Params} {f : Space d → ℝ} {L : CSpace d → ℂ} {Λ : Finset (Space (d + 1))}

lemma timeDiv_waveMat_eq (hP : P.Valid) (hf : IsChart P f L)
    (hΛ : ∀ ξ ∈ Λ, 0 < height ξ ∧ ‖slope ξ‖ ≤ P.r₀) (a : Space (d + 1) → ℂ) {x : Slot (d + 2)}
    (hx : x ∈ Setup.domain P) (β : Fin 3) :
    timeDiv (waveMat f L Λ a) x β = 1 / 2 * ∑ ξ ∈ Λ, ∑ ξ' ∈ Λ,
      (embK (pairSym f L ξ ξ' (slopeVar x)) * iotaE (unitOf x) I *
        iotaE (unitOf x) (star (modeB f a x ξ) * modeB f a x ξ') * slotUnit β).re := by
  have h1 : ∀ v : Space d, star (embK (liftCol f L v x 0)) = 1 := by
    intro v
    simp [liftCol, embK_one_current]
  rw [timeDiv, colDiv_waveMat hP hf hΛ a hx 0]
  simp only [h1, mul_one]
  rw [smul_mul_assoc, Quaternion.re_smul, smul_eq_mul, Finset.sum_mul, re_sum]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Finset.sum_mul, re_sum]

lemma abs_timeDiv_waveMat_le (hP : P.Valid) (hf : IsChart P f L)
    (hΛ : ∀ ξ ∈ Λ, 0 < height ξ ∧ ‖slope ξ‖ ≤ P.r₀) (a : Space (d + 1) → ℂ) {x : Slot (d + 2)}
    (hx : x ∈ Setup.domain P) (β : Fin 3) :
    |timeDiv (waveMat f L Λ a) x β| ≤
      ‖pairSum Λ (fun ξ ξ' => (pairSym f L ξ ξ' (slopeVar x)).re) (modeB f a x)‖ +
        ‖pairSum Λ (fun ξ ξ' => (pairSym f L ξ ξ' (slopeVar x)).im) (modeB f a x)‖ := by
  set A := pairSum Λ (fun ξ ξ' => (pairSym f L ξ ξ' (slopeVar x)).re) (modeB f a x) with hA
  set B := pairSum Λ (fun ξ ξ' => (pairSym f L ξ ξ' (slopeVar x)).im) (modeB f a x) with hB
  have he := unitOf_sq_relError hx.1
  have he1 : |(unitOf x).re| ≤ 1 := by
    rw [← norm_unitOf hx.1]
    exact Complex.abs_re_le_norm _
  have he2 : |(unitOf x).im| ≤ 1 := by
    rw [← norm_unitOf hx.1]
    exact Complex.abs_im_le_norm _
  have hA1 := Complex.abs_re_le_norm A
  have hA2 := Complex.abs_im_le_norm A
  have hB1 := Complex.abs_re_le_norm B
  have hAB : ∀ p q : ℝ, |p| ≤ 1 → |q| ≤ 1 → |p * A.re| + |q * B.re| ≤ ‖A‖ + ‖B‖ := by
    intro p q hp hq
    rw [abs_mul, abs_mul]
    refine add_le_add ?_ ?_
    · exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans hA1
    · exact (mul_le_of_le_one_left (abs_nonneg _) hq).trans hB1
  rw [timeDiv_waveMat_eq hP hf hΛ a hx β]
  have hhalf : ∀ t : ℝ, |t| ≤ ‖A‖ + ‖B‖ → |1 / 2 * t| ≤ ‖A‖ + ‖B‖ := by
    intro t ht
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_nonneg t]
  refine hhalf _ ?_
  fin_cases β
  · simp only [Fin.zero_eta, re_unit_zero he, Finset.sum_neg_distrib, abs_neg]
    rw [← im_pairSum]
    exact hA2.trans (le_add_of_nonneg_right (norm_nonneg _))
  · simp only [Fin.mk_one, re_unit_one, Finset.sum_neg_distrib, abs_neg, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    rw [← re_pairSum, ← re_pairSum]
    exact (abs_sub _ _).trans (hAB _ _ he1 he2)
  · simp only [Fin.reduceFinMk, re_unit_two, Finset.sum_neg_distrib, abs_neg,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← re_pairSum, ← re_pairSum]
    exact (abs_add_le _ _).trans (hAB _ _ he2 he1)

lemma abs_divDiv_waveMat_le (hP : P.Valid) (hf : IsChart P f L)
    (hΛ : ∀ ξ ∈ Λ, 0 < height ξ ∧ ‖slope ξ‖ ≤ P.r₀) (a : Space (d + 1) → ℂ) {x : Slot (d + 2)}
    (hx : x ∈ Setup.domain P) :
    |divDiv (waveMat f L Λ a) x| ≤
      ‖pairSum Λ (fun ξ ξ' => pairSymTwo f L ‖tauOf x‖ ξ ξ' (slopeVar x)) (modeB f a x)‖ := by
  rw [divDiv_waveMat hP hf hΛ a hx, ← re_pairSum]
  exact Complex.abs_re_le_norm _

end

end RelErrorAux

end ReverseSquareKnapp
