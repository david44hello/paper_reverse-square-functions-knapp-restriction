-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Initial.Convolve
public import ReverseSquareKnapp.Energy.Kernel
public import ReverseSquareKnapp.Energy.Torus

/-! # The slowly varying envelope of a bounded function -/
@[expose] public section

namespace ReverseSquareKnapp.InitialStep

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

variable {n : ℕ}

/-- The average of `F + 1` at the scale `s`. -/
noncomputable def envelope (s : ℝ) (F : Space n → ℝ) (X : Space n) : ℝ :=
  ∫ y, bump n s y * (F (X - y) + 1)

theorem envelope_eq (s : ℝ) {F : Space n → ℝ} (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (X : Space n) : envelope s F X =
      ∫ y, bump n s (X - y) ∂(volume.withDensity fun y => ENNReal.ofReal (F y + 1)) := by
  have h1 : Measurable fun y => ENNReal.ofReal (F y + 1) := (hF.add_const 1).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul h1
    (Eventually.of_forall fun y => ENNReal.ofReal_lt_top), envelope,
    ← integral_sub_left_eq_self (fun y => bump n s y * (F (X - y) + 1)) volume X]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h2 : 0 ≤ F y + 1 := by linarith [hF0 y]
  simp only [sub_sub_cancel, ENNReal.toReal_ofReal h2, smul_eq_mul, mul_comm]

theorem envelope_periodic {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} {F : Space n → ℝ}
    (hF : LatticePeriodic O ℓ F) (s : ℝ) : LatticePeriodic O ℓ (envelope s F) := by
  intro X k
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h1 : X + latticeVec O ℓ k - y = X - y + latticeVec O ℓ k := by abel
  simp only [h1, hF (X - y) k]

/-- The bounds of the envelope: it is at least one, it is bounded, it dominates the averages at
smaller scales, and its powers have relative derivative bounds at the scale `s`. -/
theorem exists_envelope (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (s B : ℝ) (F : Space n → ℝ), 0 < s →
    Measurable F → (∀ x, 0 ≤ F x) → (∀ x, F x ≤ B) →
    (∀ X, 1 ≤ envelope s F X) ∧ (∀ X, envelope s F X ≤ B + 1) ∧ Continuous (envelope s F) ∧
    (∀ h, 0 < h → h ≤ s → ∀ X, ∫ y, bump n h y * F (X - y) ≤ (s / h) ^ n * envelope s F X) ∧
    ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ContDiff ℝ 2 (fun X => envelope s F X ^ θ) ∧
      (∀ X, ‖fderiv ℝ (fun X => envelope s F X ^ θ) X‖ ≤ C / s * envelope s F X ^ θ) ∧
      ∀ X, ‖fderiv ℝ (fderiv ℝ (fun X => envelope s F X ^ θ)) X‖ ≤
        2 * (C / s) ^ 2 * envelope s F X ^ θ := by
  obtain ⟨C, hC, H⟩ := exists_bump_bounds n
  refine ⟨C, hC, fun s B F hs hF hF0 hFB => ?_⟩
  obtain ⟨hsm, hpos, hint, hone, -, hslow, -, -, hder, -⟩ := H s hs
  have hmul : ∀ {J : Space n → ℝ}, Integrable J → ∀ (X : Space n) (t : ℝ), 0 ≤ t →
      Integrable fun y => J y * (F (X - y) + t) := fun {J} hJ X t ht => by
    refine hJ.mul_bdd (c := B + t) ?_ (Eventually.of_forall fun y => ?_)
    · exact ((hF.comp (measurable_const.sub measurable_id)).add_const t).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by linarith [hF0 (X - y)])]
      linarith [hFB (X - y)]
  have h1 : ∀ X, 1 ≤ envelope s F X := fun X => by
    rw [← hone]
    refine integral_mono hint (hmul hint X 1 zero_le_one) fun y => ?_
    exact le_mul_of_one_le_right (hpos y).le (by linarith [hF0 (X - y)])
  have h2 : ∀ X, envelope s F X ≤ B + 1 := fun X => by
    calc envelope s F X ≤ ∫ y, bump n s y * (B + 1) := by
          refine integral_mono (hmul hint X 1 zero_le_one) (hint.mul_const _) fun y => ?_
          exact mul_le_mul_of_nonneg_left (by linarith [hFB (X - y)]) (hpos y).le
      _ = B + 1 := by rw [integral_mul_const, hone, one_mul]
  have hs' : 0 < s⁻¹ := inv_pos.2 hs
  have hCs : C ≤ C ^ 2 := by nlinarith
  have hJi : ∀ X, Integrable (fun y => bump n s (X - y))
      (volume.withDensity fun y => ENNReal.ofReal (F y + 1)) := fun X => by
    rw [integrable_withDensity_iff_integrable_smul' (hF.add_const 1).ennreal_ofReal
      (Eventually.of_forall fun y => ENNReal.ofReal_lt_top)]
    have h3 := (hmul hint X 1 zero_le_one).comp_sub_left X
    refine h3.congr (Eventually.of_forall fun y => ?_)
    have h4 : 0 ≤ F y + 1 := by linarith [hF0 y]
    simp only [sub_sub_cancel, ENNReal.toReal_ofReal h4, smul_eq_mul, mul_comm]
  have e : (fun X => ∫ y, bump n s (X - y) ∂(volume.withDensity fun y => ENNReal.ofReal (F y + 1))) =
      envelope s F := funext fun X => (envelope_eq s hF hF0 X).symm
  have hb := conv_bounds (a₁ := C * s⁻¹) (a₂ := (C * s⁻¹) ^ 2) hs (by positivity) (by positivity)
    hJi hpos hslow (by exact_mod_cast contDiff_infty.1 hsm 2)
    (fun x => by
      have := hder 1 (by norm_num) x
      rwa [norm_iteratedFDeriv_one, pow_one] at this)
    (fun x => by
      have h5 := hder 2 le_rfl x
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h5
      refine h5.trans ?_
      rw [mul_pow]
      have := (hpos x).le
      gcongr)
  rw [e] at hb
  obtain ⟨b0, b1, b2⟩ := hb
  simp only [← envelope_eq s hF hF0] at b1 b2
  refine ⟨h1, h2, b0.continuous, fun h hh hhs X => ?_, fun θ hθ hθ1 => ?_⟩
  · obtain ⟨-, hpos', hint', -, -, -, -, hcmp, -⟩ := H h hh
    have h6 := hmul hint' X 0 le_rfl
    simp only [add_zero] at h6
    rw [envelope, ← integral_const_mul]
    refine integral_mono h6 ((hmul hint X 1 zero_le_one).const_mul _) fun y => ?_
    calc bump n h y * F (X - y) ≤ ((s / h) ^ n * bump n s y) * (F (X - y) + 1) :=
          mul_le_mul (hcmp s hhs y) (by linarith) (hF0 _)
            (mul_nonneg (by positivity) (hpos y).le)
      _ = _ := mul_assoc _ _ _
  · have h7 := rpow_bounds (g := envelope s F) (a := C * s⁻¹) (θ := θ) b0 (fun X => zero_lt_one.trans_le (h1 X))
      (by positivity) hθ hθ1 b1 b2
    simpa only [div_eq_mul_inv] using h7

end ReverseSquareKnapp.InitialStep
