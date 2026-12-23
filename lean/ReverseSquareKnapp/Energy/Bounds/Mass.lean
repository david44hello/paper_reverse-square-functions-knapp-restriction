-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Current
public import ReverseSquareKnapp.Energy.Torus
public import ReverseSquareKnapp.Energy.Bounds.Tail

/-! # Counting of the modes, mass of the coefficients, and points of the body -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

namespace BoundsAux

open CurrentAux

lemma Meets_mono {S : Setup d} {P : Params} {h₀ h₁ : ℝ} (hS : S.Meets P h₀) (h : S.h < h₁) :
    S.Meets P h₁ := { hS with h_lt := h }

lemma norm_tauOf_eq (x : Slot (d + 2)) : axisDist (timePart x) = ‖tauOf x‖ := by
  rw [Complex.norm_def, Complex.normSq_apply, axisDist]
  simp only [timePart, tauOf, auxPart, sq]

/-- The variables of a point of the body. -/
lemma body_facts {S : Setup d} {P : Params} {h₀ : ℝ} (hP : P.Valid) (hS : S.Meets P h₀)
    {x : Slot (d + 2)} (hx : x ∈ regionBody S.times S.wall) :
    S.h ^ (1 - P.ε) < ‖tauOf x‖ ∧ ‖tauOf x‖ < 3 ∧ ‖slopeVar x‖ ≤ P.w₀ ∧ x ∈ Setup.domain P := by
  have h1 : S.b < ‖tauOf x‖ ∧ ‖tauOf x‖ < 3 := by
    rw [← norm_tauOf_eq]
    exact hx.1
  refine ⟨?_, h1.2, ?_, Setup.body_subset hP hS hx⟩
  · have h2 := h1.1
    rwa [Setup.b, hS.ε_eq] at h2
  · have h2 : ‖slopeVar x‖ ^ 2 / S.w₀ ^ 2 + 100 * ‖S.qVar x‖ ^ 2 - 1 ≤ 0 := hx.2
    have h3 : ‖slopeVar x‖ ^ 2 / S.w₀ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖S.qVar x‖]
    rw [hS.w₀_eq, div_le_one (pow_pos hP.w₀_pos 2)] at h3
    exact le_of_sq_le_sq h3 hP.w₀_pos.le

lemma norm_le_height {ξ : Space (d + 1)} (hξ : 0 < height ξ) :
    ‖ξ‖ ≤ height ξ * (1 + ‖slope ξ‖) := by
  have h1 : ‖ξ‖ ^ 2 = height ξ ^ 2 * (1 + ‖slope ξ‖ ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, mul_add,
      Finset.mul_sum, add_comm]
    congr 1
    · simp [height]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have h2 : ξ j.castSucc = height ξ * slope ξ j := by
        simp only [slope, height] at hξ ⊢
        field_simp
      rw [h2, norm_mul, mul_pow]
      simp
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h1, mul_pow]
  gcongr
  nlinarith [norm_nonneg (slope ξ)]

/-- The number of the frequencies. -/
lemma exists_card_le_meets {P : Params} (hP : P.Valid) : ∃ C : ℝ, 0 < C ∧
    ∀ S : Setup d, S.Meets P 1 → (S.Λ.card : ℝ) ≤ C * S.h⁻¹ ^ (d + 1) := by
  obtain ⟨C, hC, H⟩ := exists_card_le (d + 1)
  have hκ₂ : 0 ≤ max P.κ₂ 0 := le_max_right _ _
  refine ⟨C * (1 + P.ℓ * (max P.κ₂ 0 * (1 + P.Cv))) ^ (d + 1), ?_, fun S hS => ?_⟩
  · have := hP.ℓ_pos
    have := hP.Cv_nonneg
    positivity
  have hh := hS.h_pos
  have hh1 : 1 ≤ S.h⁻¹ := (one_le_inv₀ hh).2 hS.h_lt.le
  have h1 := H S.O S.ℓ (S.h⁻¹ * (max P.κ₂ 0 * (1 + P.Cv))) S.Λ (hS.ℓ_eq ▸ hP.ℓ_pos)
    (by have := hP.Cv_nonneg; positivity) fun ξ hξ => ⟨hS.lattice ξ hξ, ?_⟩
  · refine h1.trans ?_
    rw [mul_assoc, ← mul_pow, hS.ℓ_eq]
    have := hP.ℓ_pos
    have := hP.Cv_nonneg
    gcongr
    nlinarith [mul_nonneg hP.ℓ_pos.le (mul_nonneg hκ₂ (add_nonneg zero_le_one hP.Cv_nonneg))]
  · have hpos := height_pos_of_meets hP hS hξ
    refine (norm_le_height hpos).trans ?_
    rw [← mul_assoc]
    have h2 : height ξ ≤ S.h⁻¹ * max P.κ₂ 0 := by
      rw [inv_mul_eq_div, le_div_iff₀ hh, mul_comm]
      exact (hS.height_mem ξ hξ).2.trans (le_max_left _ _)
    have h3 : ‖slope ξ‖ ≤ P.Cv := (hS.slope_le ξ hξ).trans
      (mul_le_of_le_one_right hP.Cv_nonneg (Real.rpow_le_one hh.le hS.h_lt.le hP.ε_pos.le))
    gcongr

/-- The sum of the squares of the `ℓ¹` norms of the coefficients. -/
lemma exists_sum_sq_le {P : Params} (hP : P.Valid) : ∃ C : ℝ, 0 < C ∧
    ∀ S : Setup d, S.Meets P 1 →
      ∑ j, (∑ ξ ∈ S.Λ, ‖S.c j ξ‖) ^ 2 ≤ C * S.h⁻¹ ^ (2 * (d + 1)) := by
  obtain ⟨C, hC, H⟩ := exists_card_le_meets (d := d) hP
  refine ⟨C, hC, fun S hS => ?_⟩
  have hh := hS.h_pos
  calc ∑ j, (∑ ξ ∈ S.Λ, ‖S.c j ξ‖) ^ 2
      ≤ ∑ j, S.Λ.card * ∑ ξ ∈ S.Λ, ‖S.c j ξ‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => sq_sum_le_card_mul_sum_sq
    _ = S.Λ.card * ∑ j, ∑ ξ ∈ S.Λ, ‖S.c j ξ‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (C * S.h⁻¹ ^ (d + 1)) * S.h⁻¹ ^ (d + 1) :=
        mul_le_mul (H S hS) hS.mass (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          sq_nonneg _) (by positivity)
    _ = C * S.h⁻¹ ^ (2 * (d + 1)) := by ring

lemma norm_twist_bounds (q : Space (d + 1) × Space d) (a : Space (d + 1) → ℂ) (ξ : Space (d + 1)) :
    ‖twist q a ξ‖ = ‖a ξ‖ := by
  rw [twist_eq, norm_mul, norm_twistPhase, mul_one]

lemma norm_modeB_bounds (f : Space d → ℝ) (a : Space (d + 1) → ℂ) (x : Slot (d + 2))
    {ξ : Space (d + 1)} (hξ : 0 ≤ height ξ) :
    ‖modeB f a x ξ‖ = gaussWeight f ‖tauOf x‖ (slopeVar x) ξ * ‖a ξ‖ := by
  rw [modeB, norm_mul, norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (gaussWeight_nonneg (norm_nonneg _) _ hξ)]

/-- Integrals over the averaging measure of bounded functions. -/
lemma exists_avg_integral_le {P : Params} (hP : P.Valid) (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ S : Setup d, S.Meets P 1 → ∀ (g : Space (d + 1) × Space d → ℝ) (B : ℝ), (∀ q, 0 ≤ g q) →
      (∀ q, g q ≤ B) → ∫ q, g q ∂(avgMeasure d S.h S.ρ) ≤ C * B := by
  obtain ⟨C, hC⟩ := exists_avgMeasure_le hd hP.ρ_pos hP.ρ_lt
  refine ⟨C + 1, by positivity, fun S hS g B h0 hB => ?_⟩
  have hfin := finite_of_meets hd hP le_rfl hS
  have hB0 : 0 ≤ B := (h0 0).trans (hB 0)
  have h1 : (avgMeasure d S.h S.ρ).real univ ≤ C := by
    have h2 := (hC S.h hS.h_pos hS.h_lt).1
    rw [← hS.ρ_eq] at h2
    exact ENNReal.toReal_le_coe_of_le_coe h2
  calc ∫ q, g q ∂(avgMeasure d S.h S.ρ) ≤ ∫ _, B ∂(avgMeasure d S.h S.ρ) :=
        integral_mono_of_nonneg (Eventually.of_forall h0) (integrable_const _)
          (Eventually.of_forall hB)
    _ = (avgMeasure d S.h S.ρ).real univ * B := by rw [integral_const, smul_eq_mul]
    _ ≤ (C + 1) * B := by
        gcongr
        linarith

lemma sum_sq_weight_le {M : ℕ} {Λ : Finset (Space (d + 1))} {c : Fin M → Space (d + 1) → ℂ}
    {b : Fin M → Space (d + 1) → ℝ} {m D : ℝ} (hb : ∀ j, ∀ ξ ∈ Λ, 0 ≤ b j ξ)
    (h : ∀ j, ∀ ξ ∈ Λ, b j ξ ≤ m * ‖c j ξ‖) (hD : ∑ j, (∑ ξ ∈ Λ, ‖c j ξ‖) ^ 2 ≤ D) :
    ∑ j, (∑ ξ ∈ Λ, b j ξ) ^ 2 ≤ m ^ 2 * D := by
  calc ∑ j, (∑ ξ ∈ Λ, b j ξ) ^ 2 ≤ ∑ j, (m * ∑ ξ ∈ Λ, ‖c j ξ‖) ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine pow_le_pow_left₀ (Finset.sum_nonneg (hb j)) ?_ 2
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (h j)
    _ = m ^ 2 * ∑ j, (∑ ξ ∈ Λ, ‖c j ξ‖) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_pow _ _ 2
    _ ≤ m ^ 2 * D := by gcongr

end BoundsAux

end ReverseSquareKnapp
