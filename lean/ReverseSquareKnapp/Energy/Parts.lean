-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Wall
public import ReverseSquareKnapp.Energy.Stokes
public import ReverseSquareKnapp.Energy.Parts.Limit

/-! # Integration by parts on a fibered region, with the contribution of the wall -/
@[expose] public section

namespace ReverseSquareKnapp

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

/-- The Hessian of `u`, tested against a Hermitian field `A` and a function `η` of the time variables,
equals the double divergence of `η A` tested against `u`, up to the flux of `A` through the wall. The
flux is at most `C₀ V P κ ∫ η` if `|G(r)* A G(r)| ≤ κ` on the wall. -/
theorem exists_parts_constant : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {n : ℕ} {U : Set (Space 3)}
    {O : Space n ≃ₗᵢ[ℝ] Space n} {ℓ : ℝ} {D : Set (Slot (n + 1))} {r u : Slot (n + 1) → ℝ}
    {V P κ : ℝ} {A : Slot (n + 1) → QMat (n + 1)}, IsRegion U O ℓ D r V → 0 ≤ V → 0 ≤ P →
    IsWallFunction U O ℓ D r P u →
    (∀ μ ν, ContDiffOn ℝ ∞ (fun x => A x μ ν) D) → (∀ x ∈ D, (A x).IsHermitian) →
    PeriodicOn O ℓ D A →
    (∀ x ∈ regionBody U r, r x = 0 → |qForm (A x) (gradQ r x)| ≤ κ) → 0 ≤ κ →
    ∀ η : Space 3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → (∀ z, 0 ≤ η z) → tsupport η ⊆ U →
    |(∫ z, η z * ∫ Y in fiberSet O ℓ r z,
          qPair (A (joinSlot z Y)) (hessQ u (joinSlot z Y))) -
        ∫ z, ∫ Y in fiberSet O ℓ r z, u (joinSlot z Y) *
          ((A (joinSlot z Y) 0 0).re * laplacianThree η z +
            2 * ∑ β, timeDiv A (joinSlot z Y) β * fderiv ℝ η z (EuclideanSpace.single β 1) +
            η z * divDiv A (joinSlot z Y))|
      ≤ C₀ * V * P * κ * ∫ z, η z := by
  obtain ⟨χ, c, hc, hχ, hχ0, hχ1, hχb, hd1, hd2, hd0⟩ := exists_wallCutoff
  refine ⟨8 * c, by positivity, ?_⟩
  intro n U O ℓ D r u V P κ A hR hV hP hu hA hherm hAper hκ hκ0 η hη hηc hη0 hηU
  have hD := hR.isOpen
  -- both sides are integrals over one period of the total space
  have hf1 : ContDiffOn ℝ ∞ (fun x => η (timePart x) * qPair (A x) (hessQ u x)) D :=
    (contDiff_comp_timePart_parts hη).contDiffOn.mul (contDiffOn_qPair_parts hA (contDiffOn_hessQ hD hu.smooth))
  have hf2 : ContDiffOn ℝ ∞ (fun x => u x * partsRHS A η x) D :=
    hu.smooth.mul (contDiffOn_partsRHS hD hη hA hherm)
  have hi1 := hR.integrableOn_regionCell hηc hηU hf1
  have hi2 := hR.integrableOn_regionCell hηc hηU hf2
  have e1 := hR.integral_fiberSet_eq hηc hηU hi1 fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have e2 := hR.integral_fiberSet_eq hηc hηU hi2 fun x hx => by
    rw [partsRHS_eq_zero hx, mul_zero]
  simp only [timePart_joinSlot, integral_const_mul] at e1
  simp only [partsRHS, timePart_joinSlot] at e2
  rw [e1, e2]
  change |(∫ x in regionCell (tsupport η) O ℓ r, η (timePart x) * qPair (A x) (hessQ u x)) -
    ∫ x in regionCell (tsupport η) O ℓ r, u x * partsRHS A η x| ≤ _
  rw [← integral_sub hi1 hi2]
  change |∫ x in regionCell (tsupport η) O ℓ r, partsDefect A η u x| ≤ _
  have hlim := (tendsto_truncated_defect hχ hχ1 hχb hR hu.smooth hA hherm hη hηc hηU).abs
  obtain ⟨M, hM, hbd⟩ := exists_wall_bounds hR hu hP hA hκ hηc hηU
  have hstep : ∀ δ > 0, |∫ x in regionCell (tsupport η) O ℓ r, partsDefect A η u x| ≤
      V * (∫ z, η z) * (4 * P * c * (κ + δ) + 2 * c * (2 * P * κ + δ)) := by
    intro δ hδ
    obtain ⟨t, ht, hb⟩ := hbd δ hδ
    have h1 : Tendsto (fun ε : ℝ => V * (∫ z, η z) *
        (4 * P * c * M * ε + 4 * P * c * (κ + δ) + 2 * c * (2 * P * κ + δ))) (𝓝[>] 0)
        (𝓝 (V * (∫ z, η z) *
          (4 * P * c * M * 0 + 4 * P * c * (κ + δ) + 2 * c * (2 * P * κ + δ)))) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact Continuous.tendsto (by fun_prop) 0
    rw [mul_zero, zero_add] at h1
    refine le_of_tendsto_of_tendsto hlim h1 ?_
    have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < t / 2 :=
      (eventually_lt_nhds (by linarith)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h2, self_mem_nhdsWithin] with ε hε1 hε0
    exact abs_truncated_defect_le hc hχ hχ0 hd1 hd2 hd0 hR hV hP hu hA hherm hAper hκ0 hη hηc hη0
      hηU hM hδ hb hε0 (by linarith)
  have h3 : Tendsto (fun δ : ℝ => V * (∫ z, η z) *
      (4 * P * c * (κ + δ) + 2 * c * (2 * P * κ + δ))) (𝓝[>] 0)
      (𝓝 (V * (∫ z, η z) * (4 * P * c * (κ + 0) + 2 * c * (2 * P * κ + 0)))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact Continuous.tendsto (by fun_prop) 0
  have h4 := ge_of_tendsto h3 (by
    filter_upwards [self_mem_nhdsWithin] with δ hδ using hstep δ hδ)
  refine h4.trans (le_of_eq ?_)
  ring

end ReverseSquareKnapp
