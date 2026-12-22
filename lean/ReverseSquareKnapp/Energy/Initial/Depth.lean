-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReverseSquareKnapp.Energy.Initial.BarrierV
public import ReverseSquareKnapp.Energy.Potential

/-! # The depth of a potential in terms of the envelope -/
@[expose] public section

namespace ReverseSquareKnapp.InitialStep

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Quaternion

variable {d : ℕ}

theorem Meets.mono {P : Params} {h₀ h₁ : ℝ} {S : Setup d} (hS : S.Meets P h₀) (h : h₀ ≤ h₁) :
    S.Meets P h₁ :=
  { hS with h_lt := hS.h_lt.trans_le h }

theorem measurableSet_fiberSet {P : Params} (hP : P.Valid) {h₀ : ℝ} {S : Setup d} (hS : S.Meets P h₀)
    {z : Space 3} (hz : z ∈ S.times) : MeasurableSet (fiberSet S.O S.ℓ S.wall z) := by
  have hℓ : 0 < S.ℓ := by rw [hS.ℓ_eq]; exact hP.ℓ_pos
  have hdo : IsOpen (Setup.domain (d := d) P) := Setup.isOpen_domain P
  have hsw := (Setup.smooth_wall_back hS).1
  have hopen : IsOpen {Y : Slot (d + 1) | S.wall (joinSlot z Y) < 0} := by
    have e1 : {Y : Slot (d + 1) | S.wall (joinSlot z Y) < 0} =
        joinSlot z ⁻¹' (Setup.domain P ∩ S.wall ⁻¹' Iio 0) := by
      ext Y
      refine ⟨fun hY => ⟨Setup.body_subset hP hS ⟨by rw [timePart_joinSlot]; exact hz, le_of_lt hY⟩, hY⟩,
        fun hY => hY.2⟩
    rw [e1]
    exact (hsw.continuousOn.isOpen_inter_preimage hdo isOpen_Iio).preimage
      (contDiff_joinSlot z).continuous
  exact ((torusCell_basic S.O hℓ).2.1.preimage continuous_posPart.measurable).inter hopen.measurableSet

/-- The depth is at most `C b² Q²` times the integral of the power `(d+1)/d` of the envelope, if the
density is at most `Q s^{-2d}` times the envelope. -/
theorem depth_le (hd : 1 ≤ d) {P : Params} (hP : P.Valid) {h₀ : ℝ} {S : Setup d} (hS : S.Meets P h₀)
    {u : Slot (d + 2) → ℝ} (hu : S.IsPotential P u) {Dm : Set (Slot (d + 2))}
    {Vv : ℝ} (hreg : IsRegion S.times S.O S.ℓ Dm S.wall Vv) {z : Space 3} (hz : z ∈ S.times)
    (hs : 0 < axisDist z) {E : Space (d + 1) → ℝ} (hE : Continuous E) (hE1 : ∀ X, 1 ≤ E X) {B : ℝ}
    (hEB : ∀ X, E X ≤ B) {C₀ Q : ℝ} (hC₀ : 0 ≤ C₀) (hQ : 0 ≤ Q)
    (hdens : ∀ Y, S.wall (joinSlot z Y) ≤ 0 → S.density (joinSlot z Y) ≤
      Q * (axisDist z)⁻¹ ^ (2 * d) * E (posPart Y))
    (hbar : ∀ Y, S.wall (joinSlot z Y) ≤ 0 →
      2 * C₀ * Q * (S.wall (joinSlot z Y) * E (posPart Y) ^ ((d : ℝ)⁻¹)) ≤ u (joinSlot z Y)) :
    S.depth u z ≤ 4 ^ (d + 1) * (2 * C₀) * S.b ^ 2 * Q ^ 2 *
      ∫ X in torusCell S.O S.ℓ, E X ^ (((d : ℝ) + 1) / d) := by
  have hℓ : 0 < S.ℓ := by rw [hS.ℓ_eq]; exact hP.ℓ_pos
  have hw₀ : 0 < S.w₀ := by rw [hS.w₀_eq]; exact hP.w₀_pos
  have hw₁ : S.w₀ ≤ 1 := by rw [hS.w₀_eq]; exact hP.w₀_le
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hlam : 0 < S.lam := by
    have := hS.h_pos
    rw [Setup.lam]
    positivity
  set s := axisDist z with hsdef
  set q : ℝ := ((d : ℝ) + 1) / d with hq
  have hq0 : 0 ≤ q := by positivity
  have hE0 : ∀ X, 0 < E X := fun X => zero_lt_one.trans_le (hE1 X)
  set G : Space (d + 1) → ℝ := fun X => 2 * C₀ * Q ^ 2 * s⁻¹ ^ (2 * d) * E X ^ q with hG
  have hGc : Continuous G := continuous_const.mul (hE.rpow_const fun _ => Or.inr hq0)
  have hG0 : ∀ X, 0 ≤ G X := fun X => by
    have := Real.rpow_nonneg (hE0 X).le q
    simp only [hG]
    positivity
  have hGB : ∀ X, G X ≤ 2 * C₀ * Q ^ 2 * s⁻¹ ^ (2 * d) * B ^ q := fun X => by
    simp only [hG]
    have := Real.rpow_le_rpow (hE0 X).le (hEB X) hq0
    gcongr
  have hms := measurableSet_fiberSet hP hS hz
  have hbody : ∀ {Y : Slot (d + 1)}, S.wall (joinSlot z Y) ≤ 0 →
      joinSlot z Y ∈ regionBody S.times S.wall := fun {Y} hY =>
    ⟨by rw [timePart_joinSlot]; exact hz, hY⟩
  have hdpos : ∀ {Y : Slot (d + 1)}, S.wall (joinSlot z Y) ≤ 0 → 0 ≤ S.density (joinSlot z Y) := by
    intro Y hY
    have h1 := (hu.posDef _ (hbody hY)).mooreDet_pos
    rw [hu.det_eq _ (hbody hY)] at h1
    exact (pos_of_mul_pos_right h1 hlam.le).le
  have hint : IntegrableOn (fun Y => G (posPart Y)) (fiberSet S.O S.ℓ S.wall z) := by
    refine Measure.integrableOn_of_bounded (M := 2 * C₀ * Q ^ 2 * s⁻¹ ^ (2 * d) * B ^ q)
      ((hreg.volume_fiber z hz).trans_lt ENNReal.ofReal_lt_top).ne
      (hGc.comp continuous_posPart).aestronglyMeasurable (Eventually.of_forall fun Y => ?_)
    rw [Real.norm_of_nonneg (hG0 _)]
    exact hGB _
  have hpt : ∀ Y ∈ fiberSet S.O S.ℓ S.wall z,
      -u (joinSlot z Y) * S.density (joinSlot z Y) ≤ G (posPart Y) := by
    intro Y hY
    have hY0 : S.wall (joinSlot z Y) ≤ 0 := le_of_lt hY.2
    have hEp := Real.rpow_pos_of_pos (hE0 (posPart Y)) ((d : ℝ)⁻¹)
    have h1 : -u (joinSlot z Y) ≤ 2 * C₀ * Q * E (posPart Y) ^ ((d : ℝ)⁻¹) := by
      have h2 := hbar Y hY0
      have h3 := wall_ge (S := S) (joinSlot z Y)
      have h4 : 0 ≤ 2 * C₀ * Q * E (posPart Y) ^ ((d : ℝ)⁻¹) := by positivity
      nlinarith
    calc -u (joinSlot z Y) * S.density (joinSlot z Y)
        ≤ (2 * C₀ * Q * E (posPart Y) ^ ((d : ℝ)⁻¹)) * (Q * s⁻¹ ^ (2 * d) * E (posPart Y)) :=
          mul_le_mul h1 (hdens Y hY0) (hdpos hY0) (by positivity)
      _ = G (posPart Y) := by
          have h5 : E (posPart Y) ^ q = E (posPart Y) ^ ((d : ℝ)⁻¹) * E (posPart Y) := by
            rw [← Real.rpow_add_one (hE0 _).ne']
            congr 1
            rw [hq]
            field_simp
            ring
          simp only [hG, h5]
          ring
  calc S.depth u z ≤ ∫ Y in fiberSet S.O S.ℓ S.wall z, G (posPart Y) := by
        refine integral_mono_of_nonneg ?_ hint ?_
        · refine (ae_restrict_iff' hms).2 (Eventually.of_forall fun Y hY => ?_)
          have hY0 : S.wall (joinSlot z Y) ≤ 0 := le_of_lt hY.2
          exact mul_nonneg (neg_nonneg.2 (hu.nonpos _ (hbody hY0))) (hdpos hY0)
        · exact (ae_restrict_iff' hms).2 (Eventually.of_forall fun Y hY => hpt Y hY)
    _ = s ^ (2 * d) * S.b ^ 2 * ∫ Y in S.refSet, G (posPart Y) := by
        rw [Setup.setIntegral_fiber hP hS hz]
        simp only [posPart_fiberMap, hsdef]
    _ ≤ s ^ (2 * d) * S.b ^ 2 * (4 ^ (d + 1) * ∫ X in torusCell S.O S.ℓ, G X) := by
        have := setIntegral_refSet_le hw₀ hw₁ hℓ hGc hG0 hGB
        gcongr
    _ = _ := by
        simp only [hG]
        rw [integral_const_mul, inv_pow]
        have : s ^ (2 * d) ≠ 0 := by positivity
        field_simp

end ReverseSquareKnapp.InitialStep
